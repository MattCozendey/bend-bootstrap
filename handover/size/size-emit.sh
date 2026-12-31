# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-emit.sh OUTNAME ROOT.bend : the book of a small root, its bytes by file
source $HERE/size-sync.sh
mkdir -p out
/usr/bin/time -f "elapsed %e s, peak %M KiB" env UNCHECKED=1 bun tools/compile.ts "$2" out/$1.bendtt
wc -c out/$1.bendtt; grep -cE '^(opaque )?[^ ]+ : ' out/$1.bendtt
