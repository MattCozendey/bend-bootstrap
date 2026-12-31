# count.sh BOOK REGEX [GB] : what the Lean kernel would do on each def of REGEX, two at once: steps in all, in the worst comparison, text, and refusals.
# Needs: g++ -O2 -std=c++17 -pthread handover/tools/count.cpp -o .cache/cq. A def with 400,000,000 in the worst comparison is refused ("out of fuel").
# One def with the texts of its dear comparisons: NAMES=<file with its name> GB=7 SECS=90 SHOWN=20000000 LIM=800 .cache/cq BOOK 400000000
b=$1; d=$(mktemp -d .cache/count.XXXX); grep -oE '^(opaque )?[^ ]+ :' "$b" | sed 's/^opaque //;s/ :$//' | grep -E "$2" > $d/n; split -n l/2 $d/n $d/n.; echo "$(wc -l < $d/n) defs"
for x in aa ab; do GB=${3:-5} SECS=60 QUIET=1 NAMES=$d/n.$x .cache/cq "$b" 400000000 > $d/o.$x 2>&1 & done; wait
cat $d/o.a? | grep '^= ' | awk '{for(i=1;i<=NF;i++){if($i=="in"&&$(i+1)=="all,")a=$(i-1);if($i=="worst,")w=$(i-1)}; if($0!~/: ok/||a>60000000)print substr($0,1,260)}'
