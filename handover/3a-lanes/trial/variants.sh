# variants.sh DEVICE "V..." "CASE...": each variant at 1, 8 and 64 lanes, one run each
D=REPOS/bb-merge/3a-lanes/.cache/lanes
for c in $3; do for v in $2; do for g in "1 20000 4" "8 1000 16" "64 1000 16" "64 250 16"; do set -- $1 "$2" "$3"; read n t b <<< "$g"
timeout 60 $D/host/target/release/spvhost.exe --device $1 --stats --dump --max-pages 16000 --groups $n --turns $t --batch $b $D/v/$v/${c%%[0-9]*}.group.spirv $D/$c.in > $D/o.bin 2> $D/e.txt; e=$?
cmp -s $D/o.bin $D/$c.want && r=right || r=WRONG
echo "$1 $c $v n=$n t=$t | $e $r | ms $(grep -o '"ms":[0-9.]*' $D/e.txt | tail -1 | cut -d: -f2) | $(awk '/^[0-9]+: /{t=($2>t)?$2:t; o+=$3; k+=$4+$5; f+=$8; p+=$9} END{print "most turns " t ", offers " o ", used " k ", failed " f ", promotions " p}' $D/e.txt)"; [ $e = 0 ] || tail -1 $D/e.txt | cut -c1-200
done; done; done
