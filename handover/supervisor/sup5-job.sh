# job.sh NAME FILE: waits for a free light slot, then runs the native job
S=HOME/AppData/Local/Temp/claude/s/891024423579/scratchpad
while true; do
  o=$(pwsh -NoProfile -File $S/native-light.ps1 -Name "$1" -File "$2" 2>&1); r=$?
  echo "$o" | grep -q "being used by another\|free light slot\|below 6 GiB" || break
  sleep 30
done
echo "$o" | head -20; echo "job exit $r"; tail -${3:-60} REPOS/bend-bootstrap/.cache/merge/$1.log
