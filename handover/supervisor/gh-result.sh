#!/bin/bash
# usage: gh-result.sh TRACK: waits for the newest check on checks/TRACK (up to 9 minutes a call) and prints the refused names, the size of the book and the time
t=$1; R=MattCozendey/bend-bootstrap
for k in $(seq 1 27); do
  x=$(gh run list -R $R --workflow checks.yml --branch "checks/$t" --limit 1 --json databaseId,headSha,status,conclusion --jq '.[]|"\(.databaseId) \(.status) \(.conclusion) \(.headSha[0:8])"')
  set -- $x; [ "${2:-}" = completed ] && break; sleep 20
done
echo "$x"; [ "${2:-}" = completed ] || { echo "not ended yet, call again"; exit 2; }
gh run view -R $R "$1" --log 2>/dev/null | grep -aE 'the solver finds [0-9]|NOT FOUND [A-Z]|out of memory|whole\.bendtt$|the solver ended with [0-9]' | cut -f3- | cut -c30-400
echo "compare: main-line d9f93510 has 83673 defs and 199591631 bytes. The same numbers for a commit with new proofs mean that they were NOT in the book"
