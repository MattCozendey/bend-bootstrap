# usage: t4-books.sh COMMIT: a clean archive of COMMIT, and the books of its main, server and front programs in work/
source REPOS/bend-bootstrap/.cache/merge/t4-clean.sh "$1"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
mkdir -p work
for p in server front main; do
  /usr/bin/time -f "$p %e s peak %M KiB" env UNCHECKED=1 bun tools/compile.ts "src/$p.bend" "work/$p.bendtt"
done
ls -la work; grep -cE '^(opaque )?[^ ]+ : ' work/*.bendtt
