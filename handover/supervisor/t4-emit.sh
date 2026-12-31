# usage: t4-emit.sh: src, tools and bin of worktree 4a into the scratch folder of t4-path, and the whole book into work/main.bendtt (no check of any def)
M=REPOS/bend-bootstrap/.cache/merge; W=REPOS/bb-merge/4a
cd "$(cat $M/t4-path)" || exit 1; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.elan/bin:$HOME/.bun/bin:$PATH"
for d in src tools bin; do rsync -a --checksum --delete $W/$d/ $d/; done; cp $W/lakefile.lean $W/package.json $W/lake-manifest.json .; rm -f work/whole.book
for p in main server front; do /usr/bin/time -f "$p %e s peak %M KiB" env UNCHECKED=1 bun tools/compile.ts "src/$p.bend" "work/$p.bendtt" || exit 2; done
ls -la work
