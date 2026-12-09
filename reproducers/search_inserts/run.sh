#!/bin/sh
# Usage: ./run.sh /path/to/FAST_FAIR/concurrent/src
#
# 1. Builds test.cpp against the unmodified btree.h with the reference
#    Makefile's flags (g++ -O0), and with clang++ -O0, and forces the bad
#    interleaving under GDB. Expected: btree_search(30) returns 555.
# 2. Control: the same schedule against a copy of btree.h whose leaf search
#    loads records[i].ptr before records[i - 1].ptr. Expected: 130.
set -e
SRC=${1:?usage: $0 /path/to/FAST_FAIR/concurrent/src}
DIR=$(cd "$(dirname "$0")" && pwd)
OUT=$(mktemp -d)
FLAGS="-O0 -std=c++11 -g -DCONCURRENT"
LIBS="-lrt -lm -lpthread"

g++ $FLAGS -I"$SRC" -o "$OUT/test_gcc" "$DIR/test.cpp" $LIBS 2>/dev/null
clang++ $FLAGS -I"$SRC" -o "$OUT/test_clang" "$DIR/test.cpp" $LIBS 2>/dev/null

mkdir "$OUT/fixed"
cp "$SRC/btree.h" "$OUT/fixed/btree.h"
# Same line count, so the breakpoint line numbers in repro.py still match.
sed -i '779s/.*/              t = records[i].ptr; if (records[i - 1].ptr != t) {  \/\/ own pointer first/' "$OUT/fixed/btree.h"
g++ $FLAGS -I"$OUT/fixed" -o "$OUT/test_fixed" "$DIR/test.cpp" $LIBS 2>/dev/null

for t in test_gcc test_clang test_fixed; do
  echo "=================== $t"
  gdb -q -batch -x "$DIR/repro.py" "$OUT/$t" 2>&1 |
    grep -v -e '^\[' -e '^Breakpoint [0-9]* at' -e '^Using host' -e 'libthread' -e '^$'
done
rm -rf "$OUT"
