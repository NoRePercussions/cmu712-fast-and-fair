#!/usr/bin/env bash
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"

if [[ "${1:-}" == --help && $# -eq 1 ]]; then
    cat <<'EOF'
Usage: ./check.sh

Translates the three Go sources with Goose, then compiles the generated
Rocq modules and all four FAST proofs. Output lives in a temporary directory.

Run ./setup.sh once to initialize and build the Perennial submodule.
EOF
    exit 0
fi
if (( $# != 0 )); then
    printf 'Usage: %s\n' "$0" >&2
    exit 2
fi

perennial_dir="$here/perennial"
if [[ ! -f "$perennial_dir/new/golang/theory.vo" || ! -f "$perennial_dir/src/goose_lang/locations.vo" ]]; then
    printf 'Perennial is not built. Run %s/setup.sh first.\n' "$here" >&2
    exit 1
fi
if [[ -x "$perennial_dir/_opam/bin/rocq" ]]; then
    export PATH="$perennial_dir/_opam/bin:$PATH"
fi
if ! command -v rocq >/dev/null 2>&1; then
    printf 'Rocq is unavailable. Activate the environment used to build Perennial.\n' >&2
    exit 1
fi
if ! command -v go >/dev/null 2>&1; then
    printf 'Go is unavailable. Goose needs Go on PATH to load the source packages.\n' >&2
    exit 1
fi
goose="$perennial_dir/bin/goose"
if [[ ! -x "$goose" ]]; then
    printf 'Goose is unavailable at %s. Run %s/setup.sh first.\n' "$goose" "$here" >&2
    exit 1
fi

build_dir="$(mktemp -d "${TMPDIR:-/tmp}/fast-node.XXXXXX")"
trap 'rm -rf -- "$build_dir"' EXIT
mkdir "$build_dir/generated" "$build_dir/proofs"
cp "$here/proofs/"*.v "$build_dir/proofs/"

variants=(fast_bugfree fast_bugfree_writeatomic fast_bugfree_concurrent_writeatomic)
for variant in "${variants[@]}"; do
    package_dir="$build_dir/go/$variant"
    mkdir -p "$package_dir"
    cp "$here/go/$variant/$variant.go" "$package_dir/"
    printf 'module %s\n\ngo 1.25.0\n' "$variant" > "$package_dir/go.mod"
    printf 'Translating %s.go\n' "$variant"
    GOWORK=off GOCACHE="${GOCACHE:-$build_dir/go-cache}" \
        "$goose" -dir "$package_dir" -out "$build_dir/generated" .
done
cd "$build_dir"

compile() {
    printf 'Checking %s\n' "$1"
    rocq compile \
        -Q "$perennial_dir/src" Perennial \
        -Q "$perennial_dir/new" New \
        -Q generated Demo \
        -Q proofs '' \
        "$1"
}

for variant in "${variants[@]}"; do
    compile "generated/$variant.v"
done
compile proofs/FastSpec.v
compile proofs/WDFastSpec.v
compile proofs/WriteDurability.v
compile proofs/SearchInsertConcurrency.v
