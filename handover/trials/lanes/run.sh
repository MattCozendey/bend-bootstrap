# run.sh WORK CASE ROUNDS [POKE [AFTER]]: a run; ROUNDS: TURNS:LANES,.. one after another, and again from the first one on
cd "$1"; export CHECK=1 POKE=${4:-} AFTER=${5:-3} MESA_SHADER_CACHE_DIR=$PWD/warm; O=$(mktemp -d)
timeout 60 host/release/spvhost --stats --rounds "$3" "${2%%[_0-9]*}.spirv" "$2.in" > "$O/out" 2> "$O/err"; x=$?
cmp -s "$O/out" "$2.want" && y=right || y=WRONG
grep "^CASE\|^POKE" "$O/err" | grep -v "asked: " | cut -c1-300; n=$(grep "^COUNT" "$O/err" | tail -1 | cut -d: -f1); grep "^$n:" "$O/err" | sed "s/^COUNT[^:]*: //"
echo "$2 $3 ${4:-}: exit $x, output $y"; rm -r "$O"
