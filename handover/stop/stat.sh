# stat.sh KIND CASE LANES MAXPAGES: one line of numbers and whether the result is right (against today's module); from .cache/lanes, after gen of mem-all
f=$(echo $2 | sed 's/work.*/work/;s/keep.*/keep/;s/arrays.*/arrays/;s/bitonic.*/bitonic/'); o=st.$1.$2.$3.$4
timeout 100 ./spvhost --stats --groups $3 --max-pages $4 --turns 2000 $f.$1.spirv mem-all/$2 > $o 2> $o.e; c=$?
[ -f want.$2 ] || { ./spvhost --turns 2000 $f.one.spirv mem-all/$2 > want.$2.$$ 2>/dev/null; mv want.$2.$$ want.$2; }
cmp -s $o want.$2 && r=right || r="exit $c"
awk -v w="$2 max $4 $3 lanes $1: $r" '{n=gsub(/turns":/,"&"); match($0,/"pages[^m]*/);p=substr($0,RSTART,RLENGTH-2); match($0,/"coll.*usefulTurns":[0-9]*/); print w, n, p, substr($0,RSTART,RLENGTH)}' $o.e | tail -1; rm -f $o $o.e
