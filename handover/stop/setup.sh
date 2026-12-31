# setup.sh: from the root of the repo. Makes the compilers, the books and the programs of both kinds in .cache/lanes, and the
# copies .cache/t8 (the lane module, small enough for llvmpipe) and .cache/t1 (today's module) for gate.sh
set -eu
L=.cache/lanes; mkdir -p $L/v; HOST=src/Targets/Spirv/Model/host/target/release
[ -f $HOST/spvhost ] || cargo build --manifest-path src/Targets/Spirv/Model/host/Cargo.toml --release --locked
cp $HOST/spvhost $HOST/libspvmachine.so $L/; cp .cache/merge/3a-lanes/trial/*.ts $L/   # cases.ts is needed by equal.ts; put equal.ts of this file there AFTER this line
cp handover/stop/equal.ts $L/
for t in t8 t1; do mkdir -p .cache/$t/bend/bench/runtime .cache/$t/bend/bend2; cp -r src tools bin package.json tsconfig.json .cache/$t/; ln -sfn $PWD/node_modules .cache/$t/node_modules
  cp -r bend/bench/runtime/tree-bitonic .cache/$t/bend/bench/runtime/; cp bend/bend2/*.bend .cache/$t/bend/bend2/; mkdir -p .cache/$t/$HOST; cp $L/spvhost $L/libspvmachine.so .cache/$t/$HOST/; done
G=.cache/t8/src/Targets/Spirv
sed -i '/^def First.pages/{n;s/1700/1500/}; /^def Lanes()/{n;s/64/8/}' $G/Machine/group.bend; cp $G/tests/compile_group.bend $G/tests/compile.bend
bun tools/compile.ts src/Targets/Spirv/tests/compile.bend $L/v/one.wasm; bun tools/compile.ts $G/tests/compile_group.bend $L/v/group8.wasm
for p in bitonic work keep share arrays turns; do UNCHECKED=1 bun tools/compile.ts src/Targets/shared/tests/progs/$p.bend $L/$p.book; done
for p in deep count; do UNCHECKED=1 bun tools/compile.ts src/Compiler/tests/progs/$p.bend $L/$p.book; done
for b in $L/*.book; do p=$(basename $b .book); for k in one group8; do bun src/Compiler/tests/host.ts $L/v/$k.wasm $b $L/$p.$k.spirv; done; done

