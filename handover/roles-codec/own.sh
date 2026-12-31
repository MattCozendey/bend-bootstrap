# own.sh FILE.. : sync, then our own solver
set -u
wt=/mnt/REPOS/bb-merge/roles-codec
bash $wt/.cache/merge/sync.sh || exit 3
cd "$(cat $wt/.cache/merge/path)"
bash /mnt/REPOS/bend-bootstrap/.cache/merge/own.sh "$@"
