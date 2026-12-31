# gate.sh TREE [PART..]: from the root; builds once, then the parts of lanes.ts beside each other, J at a time, with a warm shader cache
R=$PWD; T=$1; shift; export MESA_SHADER_CACHE_DIR=$R/.cache/lanes/warm SEED=${SEED:-7} BUILT=$R/.cache/$T/built LOG=$R/.cache/lanes/log/$T
python3 $R/handover/stop/parts.py $R/.cache/$T || exit 1; cd $R/.cache/$T || exit 1; mkdir -p $LOG $BUILT; H=$(find src tools bend bin -type f \( -name '*.bend' -o -name '*.wasm' -o -name '*.ts' \) ! -path '*/target/*' -print0 | sort -z | xargs -0 cat | sha256sum)
if [ "$(cat $BUILT/stamp 2>/dev/null)" != "$H" ]; then rm -f $BUILT/*
bun tools/compile.ts src/Targets/Spirv/tests/compile.bend $BUILT/spirv-compile.wasm || exit 1
seq 0 6 | xargs -P 4 -I{} bun src/Targets/Spirv/tests/build_one.ts $BUILT {} || exit 1
echo "$H" > $BUILT/stamp; fi
echo "built in $SECONDS s"
[ $# = 0 ] && set -- together spread:even spread:chain spread:pair spread:constructor spread:argument spread:four stops memory sharing default bitonic result:0 result:1 result:2 result:3 result:4 result:5 result:6:0 result:6:1 result:6:2 result:6:3 result:6:4 result:6:5 result:7:0 result:7:1 result:7:2 result:7:3 result:7:4 result:7:5 result:8
printf '%s\n' "$@" | xargs -P ${J:-3} -I{} bash -c 's=$SECONDS; n=$(echo {} | tr : -); PART={} timeout ${LIM:-1500} bun src/Targets/Spirv/tests/lanes_parts.ts $PWD/work-$n $SEED > $LOG/$n.log 2>&1; echo "exit $? in $((SECONDS-s)) s" >> $LOG/$n.log'
L=$(for p; do echo $LOG/$(echo $p | tr : -).log; done); echo "parts: $#, ended $(grep -l 'failures$' $L | wc -l)"; grep -h '^FAIL' $L | sort; grep -H '^exit' $L | sed 's#.*/##' | tr '\n' ' '
