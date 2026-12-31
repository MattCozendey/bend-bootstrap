# size-mem2.sh ROOT..: memory of front.wasm for each root, whole, and with an open law on top (then it stops after reading)
source REPOS/bend-bootstrap/.cache/merge/size-sync.sh
set +e; OLD=/var/tmp/bbmerge-size0
T=REPOS/bend-bootstrap/.cache/merge/size-mem.ts
for w in $W $OLD; do cd $w; for r in "$@"; do
  n=src/zz_open.bend; printf 'import Base\nimport ./%s as Zz\n\nlaw zz_open:\n  {True{} == True{} : Bool}\n' "${r#src/}" > $n
  echo "$w"; bun $T U $n; rm $n; [ -n "${READONLY:-}" ] || /usr/bin/time -f "process peak %M KiB" bun $T U $r; done; done
