#!/bin/bash
# Build soteria-rust from source inside the soteria-eval container.
set -euxo pipefail
# soteria-tools/* repos are gone; the pinned commits are reachable through these forks
git config --global url."https://github.com/AeneasVerif/charon".insteadOf "https://github.com/soteria-tools/charon"
git config --global url."https://github.com/N1ark/obol".insteadOf "https://github.com/soteria-tools/obol"
source /work/docker/env.sh
cd /work
# z3: latest release
if [ ! -x /work/z3/bin/z3 ]; then
  url=$(curl -s https://api.github.com/repos/Z3Prover/z3/releases/latest | jq -r '.assets[].browser_download_url' | grep -E 'x64-glibc-2\.[0-9]+\.zip$' | head -1)
  curl -sL -o /tmp/z3.zip "$url"; unzip -q /tmp/z3.zip -d /tmp/z3x; mv /tmp/z3x/* /work/z3
fi
z3 --version
# rustup
if [ ! -x /work/cargo/bin/rustup ]; then
  curl -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain none --no-modify-path
fi
# Obol at the pinned commit (soteria-tools/obol is gone; N1ark/obol has the commit)
if [ ! -d /work/obol ]; then
  git init -q /work/obol; cd /work/obol
  git remote add origin https://github.com/N1ark/obol
  git fetch -q --depth=1 origin 514e0fa36ecba85da8e3a764f869634488f4782f
  git checkout -q FETCH_HEAD
fi
cd /work/obol && git log -1 --format=%H
make build
rustup target add x86_64-unknown-linux-gnu
rustup default nightly-2026-08-18
ls /work/obol/bin
# OCaml
cd /work/soteria
if [ ! -d /work/opam-root ]; then
  opam init --root=$OPAMROOT -y --bare --disable-sandboxing
fi
if [ ! -d /work/soteria/_opam ]; then
  opam switch create --root=$OPAMROOT /work/soteria --empty -y
fi
eval $(opam env --root=$OPAMROOT --switch=/work/soteria --set-switch)
opam install -y ocaml-base-compiler.5.5.0 dune.3.23.1
# soteria-c is not needed (its cerberus pin is unrelated); depexts off because cargo comes from rustup
opam install -y ./soteria.opam ./soteria-rust.opam --deps-only --no-depexts
dune build -p soteria,soteria-rust @install 2>&1 | tail -50
ls -la _build/install/default/bin/
