# mem.sh MB CMD... : runs CMD, and stops it when its bun has more than MB megabytes
m=$1; shift
"$@" & p=$!
while kill -0 $p 2>/dev/null; do
  for c in $p $(pgrep -P $p); do r=$(awk '/VmRSS/{print int($2/1024)}' /proc/$c/status 2>/dev/null); [ "${r:-0}" -gt $m ] && { echo "TOO MUCH MEMORY"; kill -9 $c; }; done
  sleep 1
done
wait $p
