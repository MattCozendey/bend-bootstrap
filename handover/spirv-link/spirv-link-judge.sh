# usage: spirv-link-judge.sh NAME FILE..: our own solver on FILE.., one light job, waits for a slot up to 25 minutes
M=$REPOS/bend-bootstrap/.cache/merge; n=$1; shift
for i in $(seq 1 100); do
  out=$(pwsh -NoProfile -File $M/run.ps1 -Name "$n" -Light -Command "bash $REPOS/bend-bootstrap/.cache/merge/spirv-link-own.sh $*" 2>&1)
  if echo "$out" | grep -qE 'free [0-9]+M slots|below 6 G|being used by|exclusive|Try again'; then sleep 15; continue; fi
  sed -n '2,$p' $M/$n.log | cut -c1-900; exit 0
done
echo "no slot in 25 minutes"; exit 9
