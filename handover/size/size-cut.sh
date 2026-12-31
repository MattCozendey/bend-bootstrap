# HERE: this folder. TREES: a folder with checkouts of the source named new, old, 3c, ml, part (each with bend/ filled). REPOS: the folder that holds the repos.
HERE=${HERE:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}; TREES=${TREES:-/tmp/size-trees}
# size-cut.sh TREE FILE WITH N..: the file cut before its Nth def (0: only imports), as roots
export PATH="$HOME/.nvm/versions/node/v26.9.0/bin:$HOME/.bun/bin:$PATH"
cd $TREES/$1; f=$2; with=$3; shift 3; d=${f%.bend}
for n in "$@"; do
  python3 - $f ${d}_zz.bend $n <<'P'
import sys,re
t=open(sys.argv[1]).read(); n=int(sys.argv[3]); p=[m.start() for m in re.finditer(r'^(?:def|law|type) ',t,re.M)]
open(sys.argv[2],'w').write(t if n>=len(p) else t[:p[n]]+'def zz_n() -> Nat:\n  0n\n')
P
  echo "defs $n: $(OPEN=1 WITH=$with timeout 400 bun $HERE/size-mem.ts U ${d}_zz.bend 2>&1 | tail -1 | cut -c1-330)"
done; rm -f ${d}_zz.bend
