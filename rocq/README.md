# FAST node verification

The Go implementations and Rocq proofs are in `rocq/fast-node/`. Perennial is a Git submodule pinned to the commit used by the proofs. Goose is built from that same checkout.

## Install Go and opam

Install **Go 1.26 or newer** for the pinned Goose source. On macOS, use the package installer for your Mac's architecture and open a new terminal. On Linux, follow the archive installation and add Go's `bin` directory to `PATH`. [Install Go](https://go.dev/doc/install)

Install opam, Git, Make, and a C compiler so opam can build OCaml. Then check that Go and opam are on `PATH`. [Install opam](https://opam.ocaml.org/doc/Install.html)

```sh
go version
opam --version
```

If opam is new on this machine, initialize it once with `opam init --bare`.

## Set up and run

From a fresh clone:

```sh
git clone --recurse-submodules https://github.com/NoRePercussions/cmu712-fast-and-fair.git
cd cmu712-fast-and-fair
./rocq/fast-node/setup.sh
./rocq/fast-node/check.sh
```

For an existing clone, run the last two commands from the repo root. Setup fetches the pinned submodule, creates a local opam switch, and builds Goose and the Perennial libraries used by FAST. The first run downloads dependencies.

`check.sh` translates the three Go files with Goose, compiles the freshly generated modules, and compiles `FastSpec.v`, `WDFastSpec.v`, `WriteDurability.v`, and `SearchInsertConcurrency.v`. The check runs in a temporary directory.

If your shell already provides compatible Rocq and Perennial's opam dependencies, you can reuse that environment with `./rocq/fast-node/setup.sh --use-current-rocq`, then run `check.sh` from the same shell.
