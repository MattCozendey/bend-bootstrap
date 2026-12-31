set -eu
here=$PWD; run=$(cat .cache/merge/path); sed -n '1,40p' .cache/merge/buildg.sh > /dev/null
PLAIN=1 bash .cache/merge/buildg.sh
