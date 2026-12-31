# from the root of a checkout of the commit to test, after `patch -p1 < handover/random/reader.patch` and the .bend files of this folder in src/Targets/shared/tests/progs. About 1 GB
set -e; H="bun src/Compiler/tests/host.ts"
cargo build --manifest-path src/Targets/Spirv/Model/host/Cargo.toml --target-dir host --release --locked
bun tools/compile.ts src/Targets/Spirv/tests/compile_group.bend lanes.wasm; bun tools/compile.ts src/Targets/Spirv/tests/compile.bend one.wasm
for p in work keep turns arrays grow deep later large leak; do
  UNCHECKED=1 REACH=1 bun tools/compile.ts src/Targets/shared/tests/progs/$p.bend $p.book; $H bin/seed.wasm $p.book $p.wasm; $H one.wasm $p.book $p.one.spirv; $H lanes.wasm $p.book $p.spirv; done
python3 -c "import struct;[open(n+'.in','wb').write(struct.pack('<%dI'%len(v),*v)) for n,v in dict(work8=(0,8,890,7),work_four=(5,3,60,16),work_chain=(1,30,60,12),a0=(0,20000,3,60,7),a1=(1,20000,4,9000,7),t=(0,2,3,7),keep11=(11,40,22),keep14=(14,6,3)).items()]"
