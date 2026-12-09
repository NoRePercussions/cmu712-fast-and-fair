# GDB script: forces the interleaving in which FAST's lock-free leaf search
# returns another key's value. Run with
#     gdb -q -batch -x repro.py ./test
#
# The program (test.cpp) builds one leaf holding 10->110, 20->120, 30->130,
# then starts a reader, btree_search(30), and a writer,
# btree_insert(25, 555); btree_insert(5, 556). With scheduler locking on, only
# the selected thread runs, so the script decides exactly which thread
# executes between which instructions:
#
#   W1  writer, Insert(25): has shifted 30 into slot 3 and written key 25 into
#       slot 2; stops just before committing slot 2's pointer (555).
#   R1  reader: reaches slot 3 (key 30) and loads the LEFT pointer,
#       records[2].ptr == 120; stops before loading records[3].ptr.
#   W2  writer: commits 25 (records[2].ptr = 555); Insert(5) shifts 30 to
#       slot 4 and copies records[2].ptr (555) into records[3].ptr; stops
#       before overwriting records[3].key.
#   R   reader: loads records[3].ptr == 555 != 120 (stale), re-reads the key
#       (still 30) and returns 555, the value of key 25.
#
# R1 is an instruction address: the first load of a node pointer that the
# compiler emits for the comparison on btree.h line LINE_CMP. In the -O0
# builds of g++ and clang (the reference Makefile uses -O0) that load is
# records[i - 1].ptr.

import re
import gdb

HEADER = "btree.h"
LINE_CMP = 779      # if (records[i - 1].ptr != (t = records[i].ptr)) {
LINE_KEYCOPY = 523  # records[i + 1].key = records[i].key;   (shift)
LINE_COMMIT = 542   # records[i + 1].ptr = ptr;               (commit)


def run(cmd):
    return gdb.execute(cmd, to_string=True)


def thread_named(name):
    for t in gdb.selected_inferior().threads():
        if t.name == name:
            return t
    raise RuntimeError("no thread named " + name)


def node_state(label):
    # Keys and pointers of the root leaf's first six records.
    root = gdb.parse_and_eval("(page *)bt->root")
    cells = []
    for i in range(6):
        rec = root["records"][i]
        cells.append("%d:(%d,%d)" % (i, int(rec["key"]), int(rec["ptr"].cast(gdb.lookup_type("long")))))
    print("    %-34s %s" % (label, "  ".join(cells)))


def cmp_left_load_addr():
    # Address of the instruction after the first non-stack 8-byte load in
    # the code for LINE_CMP inside page::linear_search.
    text = run("disassemble /s 'page::linear_search(long)'")
    block, inside = [], False
    for line in text.splitlines():
        m = re.match(r"^(\d+)\t", line)
        if m:
            inside = int(m.group(1)) == LINE_CMP
            if not inside and block:
                break
            continue
        if inside and line.strip().startswith("0x"):
            block.append(line)
    for k, line in enumerate(block):
        m = re.search(r"mov\s+(-?0x[0-9a-f]+)?\((%r[a-z0-9]+)[^)]*\),%r", line)
        if m and m.group(2) not in ("%rbp", "%rsp"):
            print("  R1: first node-pointer load for line %d: %s" % (LINE_CMP, line.strip()))
            return int(block[k + 1].split()[0], 16)
    raise RuntimeError("did not find the load for line %d" % LINE_CMP)


def resume(thread, gate=None):
    thread.switch()
    if gate:
        run("set var %s = 1" % gate)
    run("continue")


def where():
    t = gdb.selected_thread()
    f = gdb.selected_frame()
    sal = f.find_sal()
    return "%s stopped in %s (%s:%s)" % (t.name, f.name(), sal.symtab.filename if sal.symtab else "?", sal.line)


run("set pagination off")
run("set confirm off")
run("set print thread-events off")

run("break reader_ready")
run("break writer_ready")
run("run")
run("continue")  # both threads are now parked at their gates (or bps)
print("== both threads ready; scheduler locking on")
run("delete")
run("set scheduler-locking on")

r1 = cmp_left_load_addr()
run("break %s:%d if key == 25" % (HEADER, LINE_COMMIT))
run("break %s:%d if key == 5 && i == 2" % (HEADER, LINE_KEYCOPY))
run("break *0x%x if i == 3" % r1)
run("break reader_done")

reader = thread_named("reader")
writer = thread_named("writer")

node_state("initial leaf:")

resume(writer, "writer_gate")
print("W1 " + where())
node_state("Insert(25) before commit:")

resume(reader, "reader_gate")
print("R1 " + where())
print("    reader is at slot %d (key %d), after the first pointer load of the validity check"
      % (int(gdb.parse_and_eval("i")), int(gdb.parse_and_eval("k"))))

resume(writer)
print("W2 " + where())
node_state("Insert(5) mid-shift:")

resume(reader)
print("R  " + where())
print("    btree_search(30) returned %d" % int(gdb.parse_and_eval("search_result").cast(gdb.lookup_type("long"))))

run("delete")
run("set scheduler-locking off")
out = run("continue")
print(out.strip())
