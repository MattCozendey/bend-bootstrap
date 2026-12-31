# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-trial.sh NAME ROOT: in the folder of a checkout: the book of ROOT, its bytes, the copies of view_term, our own solver over it
mkdir -p .cache/size; b=.cache/size/$1
UNCHECKED=1 bun tools/compile.ts $2 $b.bendtt || exit 1
echo "book $(wc -c < $b.bendtt) bytes"; python $HERE/size-defs.py $b.bendtt _view__term 9 | head -10
FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm $b.bendtt $b.bytes $b.log 2>&1 | grep -aE "NOT FOUND|solver finds|rror" | cut -c1-500; rm -f $b.bytes* $b.log*
