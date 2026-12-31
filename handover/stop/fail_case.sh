# fail_case.sh KIND: from .cache/lanes: two runs that went wrong at e9cc8574, as the parked first lane came back in the dispatch in which its other work was cancelled
export MESA_SHADER_CACHE_DIR=$PWD/warm; T=$(mktemp -d); I=$(ls -d mem-*/bitonic12 | tail -1); W=$(ls -d mem-*/work8 | tail -1)
./spvhost --groups 1 --turns 2000 bitonic.one.spirv $I > $T/b 2>/dev/null; ./spvhost --groups 1 --turns 2000 work.one.spirv $W > $T/w 2>/dev/null
timeout 30 ./spvhost --turns 300 --groups 128 --max-pages 89 bitonic.$1.spirv $I 2>/dev/null | cmp -s - $T/b && echo "bitonic12 right" || echo "bitonic12 WRONG"
timeout 30 ./spvhost --rounds 2000:8 --max-pages 68 work.$1.spirv $W 2>/dev/null | cmp -s - $T/w && echo "work8 right" || echo "work8 WRONG"
