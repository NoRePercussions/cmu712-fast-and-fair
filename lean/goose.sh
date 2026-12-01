#!/bin/sh
# Translate package fastbug to GooseLang (Lean) and check it.
#
# Needs goose, proofgen and modelcheck on PATH, built from
# github.com/mit-pdos/perennial (branch lean) with Go >= 1.26:
#   go build -o ~/bin/ ./goose/cmd/goose ./goose/cmd/proofgen ./goose/cmd/modelcheck
#
# Usage: ./goose.sh [output-root]     (default: ./translation)
set -e
cd "$(dirname "$0")"
out=${1:-translation}
mkdir -p "$out/Code" "$out/GeneratedProof"
goose -out "$out/Code" ./fastbug
proofgen -out "$out/GeneratedProof" -configdir "$out/Code" ./fastbug
modelcheck ./fastbug
echo "translated ./fastbug into $out; modelcheck found nothing"
