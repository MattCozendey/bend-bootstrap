# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-mem2.sh ROOT..: memory of front.wasm for each root, whole, and with an open law on top (then it stops after reading)
source $HERE/size-sync.sh
set +e; OLD=$TREES/old
T=$HERE/size-mem.ts
for w in $W $OLD; do cd $w; for r in "$@"; do
  n=src/zz_open.bend; printf 'import Base\nimport ./%s as Zz\n\nlaw zz_open:\n  {True{} == True{} : Bool}\n' "${r#src/}" > $n
  echo "$w"; bun $T U $n; rm $n; [ -n "${READONLY:-}" ] || /usr/bin/time -f "process peak %M KiB" bun $T U $r; done; done
