# job.sh NAME FILE: waits for a free light slot, then runs the native job
S=SCRATCH
while true; do
  o=$(pwsh -NoProfile -File $S/lr/native-alone.ps1 -Name "$1" -File "$2" 2>&1); r=$?
  echo "$o" | grep -q "being used by another\|free light slot\|exclusive job waits\|below 6 GiB" || break
  sleep 3
done
echo "$o" | head -20; echo "job exit $r"; tail -${3:-60} REPO/.cache/merge/$1.log
