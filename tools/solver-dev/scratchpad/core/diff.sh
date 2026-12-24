# diff.sh GROUP COUNT SEED: the kernel against the core on damaged defs
S=/tmp/claude-0/s/922549226943/scratchpad; export PATH=$HOME/.elan/bin:$PATH; ulimit -s 1953125; export BUN_JSC_maxPerThreadStackUsage=2000000000
cd $S/core; python3 mutate.py $1 $2 $3; F=$S/ss/m_$1$3.bendtt
(cd /home/user/bend-bootstrap; BOOK=$F FRESH=1 CACHE= SHARD=0/1 timeout 100 lake lean src/Shared/scripts/Verdict.lean -- -j 1 --tstack=4194304 >$F.k 2>&1)
SHOW=100000 SLOW=0 timeout 60 bun core.ts $F >$F.c
python3 - $F <<'P'
import re,sys
F=sys.argv[1]; k={};c={}
for l in open(F+'.k'):
  m=re.match(r'(ok|fail) \S+ \S+ (\S+) ?(.*)',l)
  if m: k[m[2]]=(m[1],m[3])
if not k: print(open(F+'.k').read()[:600])
for l in open(F+'.c'):
  if l.startswith('BAD'): p=l.split(' ',2); c[p[1]]=p[2]
t=dict(both_ok=0,both_no=0,live=0,core_yes=[],core_no=[])
for n,(v,w) in k.items():
  if not n.startswith('mut'): continue
  bad=n in c
  if v=='ok': 
    if bad: t['core_no'].append((n,c[n][:150]))
    else: t['both_ok']+=1
  elif bad: t['both_no']+=1
  elif 'affine' in w: t['live']+=1
  else: t['core_yes'].append((n,w[:200]))
print({a:(b if type(b) is int else len(b)) for a,b in t.items()}); print(t['core_yes'][:5]); print(t['core_no'][:5])
P
