# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-solve.sh NAME BOOK: our own solver on a book, one thread, fresh. NAME for the log
source $HERE/size-sync.sh
export BOOK=$2; ls -la $2
/usr/bin/time -f 'solver host elapsed %e s cpu %U s peak %M KiB' env FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm $2 out/$1.bytes out/$1.log 2>&1 | tail -25 | cut -c1-600
rm -f out/$1.bytes*
