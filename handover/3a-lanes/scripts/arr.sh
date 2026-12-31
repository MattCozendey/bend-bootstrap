set -u
run=$(cat .cache/merge/path); here=$PWD; cp -r src/Targets/. $run/src/Targets/; cp src/Compiler/Runtime/lanes.bend $run/src/Compiler/Runtime/; cd $run
UNCHECKED=1 timeout 300 bun tools/compile.ts src/Targets/shared/tests/progs/arrays.bend .cache/lanes/arrays.book 2>&1 | tail -3; cp .cache/lanes/arrays.book $here/.cache/lanes/
export CHK_TIMEOUT=300; bash tools/bend-synth/chk.sh src/Targets/shared/tests/progs/arrays.bend 2>&1 | grep -v "^CHECK\|^\$ sh" | tail -8 | cut -c1-300
