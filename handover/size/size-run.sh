# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-run.sh NAME KIND(-Small|-Light) SCRIPT ARGS..: waits for a slot up to 25 minutes
M=$HERE; n=$1; k=$2; s=$3; shift 3
for i in $(seq 1 300); do
  out=$(pwsh -NoProfile -File $M/run.ps1 -Name "$n" $k -Command "bash $HERE/$s $*" 2>&1)
  if echo "$out" | grep -qE 'free [0-9]+M slots|below 6 G|being used by|exclusive|Try again'; then sleep 5; continue; fi
  sed -n '2,$p' $M/$n.log | cut -c1-900; exit 0
done
echo "no slot in 25 minutes"; exit 9
