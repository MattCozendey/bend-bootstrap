# in the copy: compiles PROGRAM.bend (in src) and writes its Flow code
dump() {
  tools/bend-synth/chk.sh src/$1.bend | tail -4
  REACH=1 bun tools/compile.ts src/$1.bend .cache/merge/$1.book
  [ -f .cache/merge/dump.wasm ] || { REACH=1 bun tools/compile.ts src/dump.bend .cache/merge/dump.book; bun src/Compiler/tests/host.ts bin/seed.wasm .cache/merge/dump.book .cache/merge/dump.wasm; }
  bun src/Compiler/tests/host.ts .cache/merge/dump.wasm .cache/merge/$1.book $M/sup3b-$1.bin
}
