#!/bin/bash
# Time and memory of front.wasm for growing prefixes of one file. usage: prefix.sh COMMIT FILE SECONDS DEF..
set -uo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"; c=$1; f=$2; s=$3; shift 3; run="/var/tmp/bbmerge-3cl-at-$c"; export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$PATH"
bash "$dir/memat.sh" $c >/dev/null; cd "$run"; z="${f%.bend}_zzcut.bend"
for d in "$@"; do
  python3 - "$f" "$z" "$d" <<'P'
import sys,re
t=open(sys.argv[1],encoding='utf8').read(); m=re.search(r'^def '+re.escape(sys.argv[3])+r'\(',t,re.M); e=re.search(r'\n\n',t[m.start():]); e=m.start()+(e.start() if e else len(t))
open(sys.argv[2],'w',encoding='utf8').write(t[:e]+'\n\ndef main() -> Nat:\n  0n\n')
P
  echo "== up to $d"; /usr/bin/time -f '%e s %M KiB' timeout $s bun WSL_MAIN/.cache/merge/size-mem.ts ${CMD:-U} $z 2>&1 | tail -3 | cut -c1-260; done
rm -f "$z"
