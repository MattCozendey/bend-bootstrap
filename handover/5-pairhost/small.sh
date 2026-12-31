# small.sh NAME COMMAND: runs a WSL command in a small slot, and waits for one. Never the exclusive one
M=REPO/.cache/merge
rm -f $M/$1.log
while true; do
  o=$(pwsh -NoProfile -File $M/run.ps1 -Small -Name "$1" -Command "$2" 2>&1); r=$?
  echo "$o" | grep -q "being used by another\|free light slot\|exclusive job waits\|free 1200M slots\|below 6 GiB" || break
  sleep 3
done
echo "$o" | tail -3 | cut -c1-200; echo "small exit $r"
