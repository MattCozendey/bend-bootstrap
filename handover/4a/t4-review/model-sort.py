# usage: model-sort.py REPO: every def and type of the two trusted models, main against HEAD, by source text.
# Output: model-sort.txt. SAME = the text is equal once comments, layout, import aliases and moved names are gone.
import re,subprocess,sys
from pathlib import Path
R=sys.argv[1]; OUT=Path(__file__).parent
def sh(*a): return subprocess.run(['git','-C',R,*a],capture_output=True,text=True,encoding='utf8',check=True).stdout
PAIRS=[]
for t in('Wasm','Spirv'):
    old=[p for p in sh('ls-tree','-r','--name-only','44b0df73',f'src/{t}').split() if p.endswith('.bend')]
    for p in old:
        if '/tests/' in p or '/proofs' in p or p.endswith(('proof.bend','laws.bend')): continue
        PAIRS.append((t,p,p.replace(f'src/{t}/',f'src/Targets/{t}/Model/')))
def split(text):
    out,cur={},None
    for l in text.splitlines():
        l=re.sub(r'(^|\s)#.*$','',l).rstrip()
        m=re.match(r'(def|type|law)\s+([\w.]+)',l)
        if m: cur=m[2]; out[cur]=[l]
        elif l and not l.startswith('import'):
            if l[0]!=' ' and l[0]!=')': cur=l; out[cur]=[l]
            else: out[cur].append(l)
    return {k:' '.join(' '.join(v).split()) for k,v in out.items()}
def aliases(text): return dict((m[2],m[1].split('/')[-1]) for m in re.finditer(r'^import (\S+) as (\w+)',text,re.M))
def norm(s,al):
    s=re.sub(r'\b(\w+)\.(?=[A-Z])',lambda m:'' if m[1] in al else m[0],s)
    s=re.sub(r'\bLanes(?=[.(])','Vec',s); s=re.sub(r'\b(Spirv|Wasm)\.(Session)?Outcome\b','Outcome',s)
    return re.sub(r'\s*([(){}<>,:\[\]])\s*',r'\1',s)
rows=[]; olds,news={},{}
for t,p,q in PAIRS:
    a=sh('show','44b0df73:'+p)
    try:b=sh('show','HEAD:'+q)
    except subprocess.CalledProcessError: rows.append((t,p,'FILE GONE','','')); continue
    A,B=split(a),split(b); aa,bb=aliases(a),aliases(b)
    for k in A:
        x=norm(A[k],aa); y=norm(B[k],bb) if k in B else None
        rows.append((t,p.split('/',2)[2],k,'SAME' if x==y else 'GONE' if y is None else 'DIFFERENT',(x,y)))
    for k in B:
        if k not in A: rows.append((t,p.split('/',2)[2],k,'NEW',(None,norm(B[k],bb))))
from collections import Counter
print(len(PAIRS),Counter((r[0],r[3]) for r in rows))
with open(OUT/'model-sort.txt','w',encoding='utf8') as f:
    for r in rows:
        if r[3]!='SAME': f.write(f'{r[3]} {r[0]} {r[1]} {r[2]}\n  OLD {r[4][0]}\n  NEW {r[4][1]}\n' if r[4] else str(r)+'\n')
for g in('FILE GONE','GONE','DIFFERENT','NEW'):
    print(g,[r[0][0]+':'+r[1].split('/')[-1][:-5]+':'+r[2] for r in rows if (r[3]==g or r[2]==g)])
