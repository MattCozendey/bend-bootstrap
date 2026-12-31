# build.sh KIND: from the root: the lane compiler of this tree, and all books of .cache/lanes compiled by it, as KIND
L=$PWD/.cache/lanes; rm -f $L/v/$1.wasm $L/*.$1.spirv
bun tools/compile.ts src/Targets/Spirv/tests/compile_group.bend $L/v/$1.wasm 2>&1 | tail -3; [ -f $L/v/$1.wasm ] || exit 1
ls $L/*.book | xargs -P 4 -I{} sh -c 'b={}; bun src/Compiler/tests/host.ts '$L/v/$1'.wasm $b ${b%.book}.'$1'.spirv > /dev/null'
