#!/bin/sh
# the time of C on books, for each module, in turn, three runs. usage: bench.sh "BOOKS" MODULE...
W=/tmp/claude-0/s/032191005486/scratchpad/work
cd /home/user/bend-bootstrap
books=$1; shift
for b in $books; do
  for r in 1 2 3; do
    for m in "$@"; do
      t=$(bun src/Solver/scripts/drive.ts $W/$m.wasm B:$W/$b.book C | tail -1 | cut -f1)
      echo "$b $m $t"
    done
  done
done | awk '{k=$1" "$2; v=$3+0; if(!(k in min)||v<min[k])min[k]=v; all[k]=all[k]" "int(v)} END{for(k in min)print k, "min", int(min[k]), "runs", all[k]}' | sort
