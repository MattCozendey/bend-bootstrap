# our own solver on files of the spirv-link copy: args are the files
source $REPOS/bend-bootstrap/.cache/merge/spirv-link-sync.sh
set +e
bash $REPOS/bend-bootstrap/.cache/merge/own.sh "$@" 2>&1 | cut -c1-900
