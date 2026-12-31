# builds the diagnostic front end once, as work/diag.wasm of my WSL copy
WD=/var/tmp/bbmerge-pairwasm-diag
source REPOS/bend-bootstrap/.cache/merge/pw-sync.sh
mkdir -p work; python3 REPOS/bend-bootstrap/.cache/merge/pw-diag.py src/front.bend
time UNCHECKED=1 bun tools/compile.ts src/front.bend work/diag.book; ls -la work/diag.book
time bun src/Compiler/tests/host.ts bin/seed.wasm work/diag.book work/diag.wasm; ls -la work/diag.wasm
