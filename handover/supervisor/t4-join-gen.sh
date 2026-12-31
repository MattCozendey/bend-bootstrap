# usage: t4-join-gen.sh BOOK: src/ of worktree 4a in the scratch folder, then src/Joining/Generated from BOOK (src/Joining/generate.ts), copied back
M=REPOS/bend-bootstrap/.cache/merge; W=REPOS/bb-merge/4a
cd "$(cat $M/t4-path)" || exit 1; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.elan/bin:$HOME/.bun/bin:$PATH"
for d in src tools bin; do rsync -a --checksum --delete $W/$d/ $d/; done; cp $W/lakefile.lean $W/package.json $W/lake-manifest.json .
mkdir -p work; cp "$1" work/main.bendtt; rm -f work/whole.book
/usr/bin/time -f 'generate %e s peak %M KiB' bun src/Joining/generate.ts work/main.bendtt || exit 2
cp src/Joining/Generated/*.lean $W/src/Joining/Generated/
