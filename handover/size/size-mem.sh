# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-mem.sh ROOT..: the memory of front.wasm for these roots in the old tree and in the new one
source $HERE/size-sync.sh
set +e
for r in $ROOTS "$@"; do for w in $TREES/old $TREES/new; do cd $w; echo "$w"; bun $HERE/size-mem.ts ${CMD:-U} $r; done; done
