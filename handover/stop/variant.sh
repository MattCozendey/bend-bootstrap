# variant.sh KIND SED..: the lane compiler of this tree with a change of Machine/group.bend, in the copy .cache/var, and its programs as KIND
K=$1; shift; rm -f .cache/lanes/v/$K.wasm .cache/lanes/*.$K.spirv; V=.cache/var-$K; mkdir -p $V; rm -rf $V/src; cp -r src tools bin package.json tsconfig.json $V/; ln -sfn $PWD/node_modules $V/node_modules; mkdir -p $V/bend; cp -r .cache/t8/bend/. $V/bend/
for e; do sed -i "$e" $V/src/Targets/Spirv/Machine/group.bend; done
cmp -s src/Targets/Spirv/Machine/group.bend $V/src/Targets/Spirv/Machine/group.bend && { echo "the variant has no change"; exit 1; }
L=$PWD/.cache/lanes; (cd $V && bun tools/compile.ts src/Targets/Spirv/tests/compile_group.bend $L/v/$K.wasm 2>&1 | tail -3)
[ -f $L/v/$K.wasm ] || exit 1
ls ${BOOKS:-$L/*.book} | xargs -P 4 -I{} sh -c 'b={}; bun src/Compiler/tests/host.ts '$L/v/$K'.wasm $b ${b%.book}.'$K'.spirv > /dev/null'
# the first build of a module by the driver may take longer than the host waits, and then it is not kept: the probe host waits longer
[ -x $L/spvprobe ] && MESA_SHADER_CACHE_DIR=$L/warm timeout 60 $L/spvprobe --groups 1 --turns 500 $L/count.$K.spirv $L/count.in > /dev/null 2>&1
true
