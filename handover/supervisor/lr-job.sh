# lr-job.sh NAME COMMAND [MODE]: runs a WSL command in a slot (default -Small) and waits for one
M=REPOS/bend-bootstrap/.cache/merge
rm -f $M/$1.log
while true; do
  o=$(pwsh -NoProfile -File $M/run.ps1 ${3:--Small} -Name "$1" -Command "$2" 2>&1); r=$?
  echo "$o" | grep -q "being used by another\|free light slot\|exclusive job waits\|free .* slots\|elow 6 GiB" || break
  sleep 10
done
echo "job exit $r"; tail -${4:-40} $M/$1.log | cut -c1-600
