# usage: t4-main.sh: the book of src/main.bend in the scratch folder of t4-books.sh, in work/main.bendtt
set -euo pipefail
cd "$(cat REPOS/bend-bootstrap/.cache/merge/t4-path)"
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
/usr/bin/time -f "main %e s peak %M KiB" env UNCHECKED=1 bun tools/compile.ts src/main.bend work/main.bendtt
ls -la work; grep -cE '^(opaque )?[^ ]+ : ' work/*.bendtt
