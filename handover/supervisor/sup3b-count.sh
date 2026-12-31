set -e
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
cp $M/sup3b-calls.bend src/Compiler/Native/calls.bend; cp $M/sup3b-count.bend src/count.bend
cp $M/sup3b-five.bend src/five.bend; cp $M/sup3b-bit.bend src/bit.bend
bun tools/bend-synth/preflight.ts src/Compiler/Native/calls.bend src/count.bend src/five.bend src/bit.bend || true
for f in Compiler/Native/calls count five bit; do tools/bend-synth/chk.sh src/$f.bend | grep -v '^CHECK ' || true; done
for f in count five bit; do REACH=1 bun tools/compile.ts src/$f.bend .cache/merge/$f.book; done
bun src/Compiler/tests/host.ts bin/seed.wasm .cache/merge/count.book .cache/merge/count.wasm
for f in five bit; do bun src/Compiler/tests/host.ts .cache/merge/count.wasm .cache/merge/$f.book $M/sup3b-count-$f.bin; done
