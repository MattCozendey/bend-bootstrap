# size-run.sh NAME KIND(-Small|-Light) SCRIPT ARGS..: waits for a slot up to 25 minutes
M=REPOS/bend-bootstrap/.cache/merge; n=$1; k=$2; s=$3; shift 3
for i in $(seq 1 300); do
  out=$(pwsh -NoProfile -File $M/run.ps1 -Name "$n" $k -Command "bash REPOS/bend-bootstrap/.cache/merge/$s $*" 2>&1)
  if echo "$out" | grep -qE 'free [0-9]+M slots|below 6 G|being used by|exclusive|Try again'; then sleep 5; continue; fi
  sed -n '2,$p' $M/$n.log | cut -c1-900; exit 0
done
echo "no slot in 25 minutes"; exit 9
