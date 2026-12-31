#!/bin/bash
# binaries.sh TREE OUT [seed|spirv|coordinator|front|solver ...] : makes the binaries of bin/ of the tree in the folder OUT, without Lean, and says if they are those of TREE/bin.
# It changes nothing in TREE/bin. Default: all, in the order of the chain. TREE needs bend/ and node_modules (links are enough).
# This is a trial and no verdict: the book of the seed comes from our own front (REACH=1, only the defs that main needs), not from Write.lean of a judged book.
# On main (handover/binaries.txt) both ways give the same bytes.
W=$(realpath "$1"); mkdir -p "$2"; O=$(realpath "$2"); shift 2; ALL=${*:-seed spirv coordinator front solver}
cd "$W" || exit 1; H=src/Compiler/tests/host.ts; export REACH=1 UNCHECKED=1
step() { n=$1; shift; s=$(date +%s.%N); "$@" > "$O/$n.log" 2>&1; c=$?; e=$(date +%s.%N); printf '%-28s exit %s %7.1f s\n' "$n" $c "$(echo "$e - $s" | bc)"; [ $c = 0 ] || { head -5 "$O/$n.log"; exit 1; }; }
book() { step "book $1" bun tools/compile.ts "$2" "$O/$1.book"; }
# both engines have to write the same bytes
two() { step "$3 bun" bun $H "$1" "$2" "$O/$3"; step "$3 node" node $H "$1" "$2" "$O/$3.v8"; cmp "$O/$3" "$O/$3.v8" || exit 1; rm "$O/$3.v8"; echo "  $3 $(stat -c %s "$O/$3") bytes $(sha256sum "$O/$3" | cut -c1-16)"; }
like() { [ -f "bin/$1" ] && { cmp -s "$O/$1" "bin/$1" && echo "  = bin/$1" || echo "  NOT bin/$1 ($(stat -c %s "bin/$1") bytes)"; } || echo "  no bin/$1 to compare"; }
for b in $ALL; do case $b in
seed) # the root is src/main.bend with only the import that its main uses
  R=src/zz_seed.bend; { echo "import Base"; grep "^import .* as C$" src/main.bend; echo; sed -n '/^def main/,$p' src/main.bend; } > $R; trap 'rm -f "$W/src/zz_seed.bend"' EXIT
  book main $R; rm -f $R; two bin/seed.wasm "$O/main.book" first.wasm; two "$O/first.wasm" "$O/main.book" seed.wasm; two "$O/seed.wasm" "$O/main.book" third.wasm
  cmp "$O/seed.wasm" "$O/third.wasm" && echo "  it writes itself again"; like seed.wasm;;
spirv) book spirv src/Targets/Spirv/tests/compile.bend; two "$O/seed.wasm" "$O/spirv.book" spirv.wasm; two "$O/spirv.wasm" "$O/spirv.book" seed.spirv; like seed.spirv;;
coordinator) book coordinator src/coordinator.bend; two "$O/seed.wasm" "$O/coordinator.book" coordinator.wasm; like coordinator.wasm;;
front) book front src/front.bend; two "$O/seed.wasm" "$O/front.book" front.wasm; like front.wasm;;
solver) book solver src/Solver/Program/main.bend; two "$O/seed.wasm" "$O/solver.book" solver.wasm; like solver.wasm;;
esac; done
