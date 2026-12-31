# size-mem.sh ROOT..: the memory of front.wasm for these roots in the old tree and in the new one
source REPOS/bend-bootstrap/.cache/merge/size-sync.sh
set +e
for r in $ROOTS "$@"; do for w in /var/tmp/bbmerge-size0 /var/tmp/bbmerge-size; do cd $w; echo "$w"; bun REPOS/bend-bootstrap/.cache/merge/size-mem.ts ${CMD:-U} $r; done; done
