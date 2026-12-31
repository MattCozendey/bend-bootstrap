# back.sh CASE LANES MAX TURNS KIND
n=$1; p=$(ls mem-*/$n | tail -1); f=$(echo $n | sed 's/work.*/work/;s/keep.*/keep/;s/arrays.*/arrays/;s/bitonic.*/bitonic/')
timeout 60 ./spvhost --stats --groups $2 --max-pages $3 --turns $4 $f.$5.spirv $p > back.$1$2$3$5 2> back.e$1$2$3$5; c=$?
echo "$1 $2 lanes max $3 $5: exit $c $(md5sum < back.$1$2$3$5 | cut -c1-8) $(grep -o '"stops":[0-9]*' back.e$1$2$3$5)"; rm -f back.$1$2$3$5 back.e$1$2$3$5
