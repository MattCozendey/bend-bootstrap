run=$(cat .cache/merge/path); cp -r src/Targets/. $run/src/Targets/; cp -r src/Compiler/Runtime/. $run/src/Compiler/Runtime/; cd $run; export CHK_TIMEOUT=300
for f in src/Targets/Spirv/Build/group.bend src/Targets/Spirv/tests/compile_group.bend; do bash tools/bend-synth/chk.sh $f 2>&1 | grep -v "^CHECK\|^\$ sh" | tail -12 | cut -c1-400; done
