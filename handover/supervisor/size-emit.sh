# size-emit.sh OUTNAME ROOT.bend : the book of a small root, its bytes by file
source REPOS/bend-bootstrap/.cache/merge/size-sync.sh
mkdir -p out
/usr/bin/time -f "elapsed %e s, peak %M KiB" env UNCHECKED=1 bun tools/compile.ts "$2" out/$1.bendtt
wc -c out/$1.bendtt; grep -cE '^(opaque )?[^ ]+ : ' out/$1.bendtt
