set -u
run=$(cat .cache/merge/path); here=$PWD; F=$run/src/Compiler/Select/forks.bend; G=$run/src/Targets/Spirv/Build/group.bend
cp src/Compiler/Runtime/lanes.bend $run/src/Compiler/Runtime/; cp -r src/Targets/. $run/src/Targets/
cp .cache/lanes/forks/forks.bend $F; cp .cache/lanes/forks/group.bend $G; cd $run
bash tools/bend-synth/chk.sh src/Compiler/Select/forks.bend 2>&1 | grep -v "^CHECK\|^\$ sh" | tail -6 | cut -c1-300
bash tools/bend-synth/chk.sh src/Targets/Spirv/Build/group.bend 2>&1 | grep -v "^CHECK\|^\$ sh" | tail -6 | cut -c1-300
rm -f .cache/lanes/forks.wasm; bun tools/compile.ts src/Targets/Spirv/tests/compile_group.bend .cache/lanes/forks.wasm 2>&1 | tail -1; cp .cache/lanes/forks.wasm $here/.cache/lanes/v/forks.wasm
cp $here/src/Compiler/Select/forks.bend $F; cp $here/src/Targets/Spirv/Build/group.bend $G
mkdir -p .cache/lanes/books; for f in src/Compiler/tests/progs/*.bend src/Compiler/bench/progs/*.bend src/Targets/shared/tests/progs/*.bend; do n=$(echo $f | sed 's#src/##; s#/progs/#_#; s#/#_#g; s#.bend##'); UNCHECKED=1 timeout 200 bun tools/compile.ts $f .cache/lanes/books/$n.book > .cache/lanes/books/$n.txt 2>&1 || echo "no book: $n $(tail -1 .cache/lanes/books/$n.txt | cut -c1-100)"; done
mkdir -p $here/.cache/lanes/books; cp .cache/lanes/books/*.book $here/.cache/lanes/books/; ls $here/.cache/lanes/books | wc -l
