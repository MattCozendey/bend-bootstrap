#!/bin/sh
# count.sh BOOK.bendtt [PROCESSES]: which defs of a book cost the kernel in Lean too much. About 3 minutes with 3 processes, at most 3 GB each.
#   A book: UNCHECKED=1 bun tools/compile.ts src/main.bend .cache/b.bendtt      (5 minutes, 4.3 GB)
# It is a counter and no judge: it leaves out termination and use counts. It exits with 1 when a def is over a limit.
#   UNENDING  text over 100,000 million nodes. The kernel does not share text: each substitution rebuilds a term, each equality walks it. So a term
#             counts as large as it is written out. These defs fill the memory.
#   SLOW      text over 1,000 million nodes. bs.eq.lose3.lt has 6,400 and takes over 93 s in CI
#   HEAVY     a comparison of over 100 million steps (the kernel stops at 400), or over 3 GB here
# One def, with both sides of each dear comparison:  EACH=1 LIM=400 .cache/counter BOOK.bendtt 400000000 'part_of_the_name'
#   (names as in the book: / is _2f_, : is _3a_, _ is __)
set -e
book=$1; procs=${2:-3}; here=$(dirname "$0"); mkdir -p .cache; out=.cache/count_$(basename "$book" .bendtt)
[ .cache/counter -nt "$here/counter.cpp" ] || g++ -O2 -std=c++17 -o .cache/counter "$here/counter.cpp" -lpthread
rm -rf "$out"; mkdir "$out"; n=$(grep -c . "$book"); s=$((n / 24 + 1))
seq 0 23 | xargs -P "$procs" -I{} sh -c 'a=$(({} * '$s')); ALL=20 FROM=$a TO=$((a + '$s')) SHOWN=2000000 .cache/counter "'"$book"'" 100000000 > "'"$out"'/{}.txt" 2>&1'
cat "$out"/*.txt | awk '
/^PIECE/ { print "DIED      " $0; bad = 1 }
/ in all, / {
  name = $2; sub(/:$/, "", name); gsub(/_2f_/, "/", name); gsub(/_3a_/, ":", name); gsub(/__/, "_", name)
  text = 0; if (match($0, /text [^ ]*M/)) { text = substr($0, RSTART + 5, RLENGTH - 6); if (text == "inf") text = 1e30 }
  worst = 0; if (match($0, /[0-9]+ worst/)) worst = substr($0, RSTART, RLENGTH - 6) + 0
  mb = 0; if (match($0, /[0-9]+ MB/)) mb = substr($0, RSTART, RLENGTH - 3) + 0
  kind = text + 0 > 100000 ? "UNENDING" : text + 0 > 1000 ? "SLOW" : (worst >= 100000000 || mb > 3000 || /STOP/) ? "HEAVY" : ""
  if (kind != "") { printf "%-9s %s: text %.3g million, worst comparison %d million steps, %d MB\n", kind, name, text, worst / 1000000, mb; if (kind != "SLOW") bad = 1 }
}
END { exit bad }' | sort -r
