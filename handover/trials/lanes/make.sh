# make.sh ROOT WORK: from this folder. ROOT: a tree with the lane machine to try. WORK: an empty folder for the copy. Two minutes
set -eu
H=$(cd "$(dirname "$0")" && pwd); R=$(cd "$1" && pwd); mkdir -p "$2"; W=$(cd "$2" && pwd)
mkdir -p "$W/warm" "$W/bend"; cp -r "$R/src" "$R/tools" "$R/bin" "$R/package.json" "$R/tsconfig.json" "$W/"; cp -rL "$R/bend/bend2" "$W/bend/"; ln -sfn "$R/node_modules" "$W/node_modules"
# the program starts with the lane machine
sed -i '/^def Wait.shader/{n;N;N;N;s/.*/  Group.shader()/}' "$W/src/Targets/Spirv/Machine/group.bend"
rm -rf "$W/src/Targets/Spirv/Model/host/target"; python3 "$H/patch.py" "$W/src/Targets/Spirv/Model/host/src/machine.rs" "$H/look.rs"
cargo build --manifest-path "$W/src/Targets/Spirv/Model/host/Cargo.toml" --target-dir "$W/host" --release --locked
cd "$W"; bun tools/compile.ts src/Targets/Spirv/tests/compile_group.bend "$W/lanes.wasm"; bun "$H/cases.ts" "$W" "$W"
for p in work keep; do UNCHECKED=1 bun tools/compile.ts src/Targets/shared/tests/progs/$p.bend "$W/$p.book"; bun src/Compiler/tests/host.ts "$W/lanes.wasm" "$W/$p.book" "$W/$p.spirv" > /dev/null; done
