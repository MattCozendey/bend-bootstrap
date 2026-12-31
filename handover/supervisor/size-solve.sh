# size-solve.sh NAME BOOK: our own solver on a book, one thread, fresh. NAME for the log
source REPOS/bend-bootstrap/.cache/merge/size-sync.sh
export BOOK=$2; ls -la $2
/usr/bin/time -f 'solver host elapsed %e s cpu %U s peak %M KiB' env FRESH=1 THREADS=1 bun src/Solver/scripts/host.ts bin/solver.wasm $2 out/$1.bytes out/$1.log 2>&1 | tail -25 | cut -c1-600
rm -f out/$1.bytes*
