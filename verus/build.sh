#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")" && pwd)
dependencies="$root/dependencies"
verifier="$dependencies/verus"
toolchain=$(sed -n 's/^channel = "\([^"]*\)"$/\1/p' "$dependencies/rust-toolchain.toml")

export RUSTUP_HOME="$dependencies/rustup"
export CARGO_HOME="$dependencies/cargo"

# Rustup looks for its executable under CARGO_HOME even when it was invoked
# from another installation. Keep a local copy next to the local cache.
if [[ ! -x "$CARGO_HOME/bin/rustup" ]]; then
    rustup_source=$(type -P rustup)
    mkdir -p "$CARGO_HOME/bin"
    cp "$rustup_source" "$CARGO_HOME/bin/rustup"
fi
export PATH="$verifier:$CARGO_HOME/bin:$PATH"

# Resolve the toolchain file with the project-local rustup home.
(
    cd "$dependencies"
    rustup toolchain install --no-self-update
)
rustc_path=$(rustup which --toolchain "$toolchain" rustc)
export PATH="$(dirname "$rustc_path"):$PATH"

if [[ ! -x "$verifier/cargo-verus" ]]; then
    revision=$(sed -n 's/^vstd = .* rev = "\([0-9a-f]*\)" }$/\1/p' "$root/Cargo.toml")
    checkout=$(mktemp -d)
    trap 'rm -rf "$checkout"' EXIT
    git -C "$checkout" init --quiet
    git -C "$checkout" fetch --depth 1 https://github.com/verus-lang/verus "$revision"
    git -C "$checkout" checkout --quiet FETCH_HEAD
    (
        cd "$checkout/source"
        ./tools/get-z3.sh
        source ../tools/activate
        vargo build --release
    )
    mkdir -p "$verifier"
    cp "$checkout/source/target-verus/release/"{verus,rust_verify,verus-root,z3} "$verifier/"
    cp "$checkout/source/target-verus/release/cargo-verus" "$verifier/"
fi

cd "$root"
rustup run "$toolchain" cargo verus build --locked "$@"
