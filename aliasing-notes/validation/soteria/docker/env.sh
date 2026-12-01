export OPAMROOT=/work/opam-root
export RUSTUP_HOME=/work/rustup
export CARGO_HOME=/work/cargo
export PATH=/work/cargo/bin:/work/obol/bin:/work/z3/bin:$PATH
if [ -d /work/soteria/_opam ]; then eval $(opam env --root=$OPAMROOT --switch=/work/soteria --set-switch 2>/dev/null); fi
export CARGO_NET_GIT_FETCH_WITH_CLI=true
export PATH=/work/soteria/_opam/bin:$PATH
