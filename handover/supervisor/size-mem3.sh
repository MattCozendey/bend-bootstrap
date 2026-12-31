# size-mem3.sh ROOT..: source, compact bytes and memory of front.wasm for each root, in 3c-log 790b9d0b and in main-line d9f93510
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
T=REPOS/bend-bootstrap/.cache/merge/size-mem.ts
for r in "$@"; do for t in 3c ml; do cd /var/tmp/bbmerge-size-$t; [ -e $r ] || { echo "$t $r -"; continue; }; echo "$t $(OPEN=1 timeout 500 bun $T U $r 2>&1 | tail -2 | tr "\n" " ")"; done; done
