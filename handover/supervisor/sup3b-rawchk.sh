# sup3b-rawchk.sh OVERLAY FILE...: checks files of 3b-pair (COMMIT) with an overlay of M/sup3b-raw on top
set -uo pipefail
M=REPOS/bend-bootstrap/.cache/merge; repo=REPOS/bend-bootstrap
run=/var/tmp/sup3b-raw-$1; mkdir -p $run
[ -f $run/at-$COMMIT ] || { git -C $repo archive $COMMIT src tools package.json tsconfig.json bun.lock | tar x -C $run && touch $run/at-$COMMIT; }
ln -sfn $repo/bend $run/bend; ln -sfn $repo/node_modules $run/node_modules
rsync -rc $M/sup3b-raw/$1/src/ $run/src/
mkdir -p $run/bin; rsync -r REPOS/bb-merge/3b-parts/bin/ $run/bin/
cd $run; shift
for f in "$@"; do echo "== $f"; tools/bend-synth/chk.sh $f || true; done
