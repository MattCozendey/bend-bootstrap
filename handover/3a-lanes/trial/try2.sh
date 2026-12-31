# try.sh DEVICE KIND CASE args...: runs and compares
D=REPOS/bb-merge/3a-lanes/.cache/lanes; dev=$1 kind=$2 c=$3; shift 3
timeout 60 $D/host/target/release/spvhost.exe --device $dev --stats "$@" $D/${c%%[_0-9]*}.$kind.spirv $D/$c.in > $D/out.bin 2> $D/err.txt; e=$?
cmp -s $D/out.bin $D/$c.want && r=right || r=WRONG
echo "$dev $kind $c $* | exit $e $r | $(tail -1 $D/err.txt | sed 's/"dispatches".*//' | cut -c1-330)"
grep -v '^{' $D/err.txt | head -${LINES_MAX:-12}
