#!/usr/bin/env bash
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"

if [[ "${1:-}" == --help && $# -eq 1 ]]; then
    printf '%s\n' 'Usage: ./setup.sh [--use-current-rocq]' \
        'Fetches the pinned Perennial submodule, builds Goose, and compiles the libraries needed by the FAST proofs.' \
        '--use-current-rocq uses the Rocq and Perennial package dependencies in the active shell.'
    exit 0
fi
if (( $# > 1 )) || [[ -n "${1:-}" && "$1" != --use-current-rocq ]]; then
    printf 'Usage: %s [--use-current-rocq]\n' "$0" >&2
    exit 2
fi

for tool in git go make; do
    if ! command -v "$tool" >/dev/null 2>&1; then
        printf 'Install %s and add it to PATH before running setup.\n' "$tool" >&2
        exit 1
    fi
done

repo="$(git -C "$here" rev-parse --show-toplevel)"
git -C "$repo" submodule update --init --recursive -- rocq/fast-node/perennial
perennial_dir="$here/perennial"
cd "$perennial_dir"

if [[ "${1:-}" != --use-current-rocq ]]; then
    if ! command -v opam >/dev/null 2>&1; then
        printf 'Install opam and run opam init --bare before running setup.\n' >&2
        exit 1
    fi
    if [[ ! -f _opam/.opam-switch/switch-config ]]; then
        opam switch create . ocaml-base-compiler.5.2.1 --no-switch
    fi
    opam repository add rocq-released https://rocq-prover.org/opam/released --switch="$perennial_dir"
    opam pin add -n rocq-runtime 9.2.0 --switch="$perennial_dir"
    opam pin add -n rocq-stdlib 9.1.0 --switch="$perennial_dir"
    opam pin add -n . --switch="$perennial_dir"
    opam install --deps-only ./perennial.opam --switch="$perennial_dir"
    export PATH="$perennial_dir/_opam/bin:$PATH"
fi
if ! command -v rocq >/dev/null 2>&1; then
    printf 'Rocq is unavailable. Activate a shell with Rocq and the Perennial dependencies.\n' >&2
    exit 1
fi

mkdir -p bin
go build -o bin/goose ./goose/cmd/goose

# These targets are the Perennial modules imported by the generated code and
# FAST proofs. Perennial's Makefile builds their transitive dependencies.
make -j "${JOBS:-4}" TIMED=false \
    src/Helpers/Integers.vo \
    src/algebra/na_heap.vo \
    src/goose_lang/locations.vo \
    src/program_logic/crash_adequacy.vo \
    src/program_logic/recovery_adequacy.vo \
    new/code/math.vo new/code/sync.vo new/code/sync/atomic.vo new/code/unsafe.vo \
    new/ghost/mono_list.vo new/golang/defn.vo new/golang/theory.vo \
    new/proof/sync.vo new/proof/sync/atomic.vo new/proof/sync_proof/mutex.vo

printf 'Setup complete. Run %s/check.sh\n' "$here"
