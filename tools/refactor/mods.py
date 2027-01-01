# modules that do the same job: shared def names and shared constructor names, weighted by how rare a name is
import re,os,collections,math
M=collections.defaultdict(lambda:[collections.Counter(),set(),0])
for d,ds,fs in os.walk('src'):
    ds[:]=[x for x in ds if x not in('target','node_modules','tests','bench','solver_contract','proofs')]
    for f in fs:
        p=os.path.join(d,f).replace('\\','/')
        if not p.endswith('.bend') or re.search(r'proofs?\.bend|spec\.bend|laws\.bend|/Theory/|/Load/(tab|memo)',p): continue
        s=open(p,encoding='utf8').read(); m=M[p.replace('src/','').replace('/impl.bend','')]
        for l in re.split(r'(?m)^(?=def )',s):
            n=re.match(r'def ([\w.]+)',l)
            if n: m[0][n.group(1)]+=sum(1 for x in l.split('\n') if x.strip() and not x.strip().startswith('#'))
        m[1]|={c.split('.')[-1] for c in re.findall(r'^  ([\w.]+)\{',s,re.M)}; m[2]=s.count('\n')
df=collections.Counter(n for m in M.values() for n in m[0]); dc=collections.Counter(c for m in M.values() for c in m[1]); N=len(M)
R=[]
ks=sorted(M)
for i,a in enumerate(ks):
    for b in ks[i+1:]:
        sh=set(M[a][0])&set(M[b][0]); w=sum(math.log(N/df[n]) for n in sh); c=M[a][1]&M[b][1]; wc=sum(math.log(N/dc[x]) for x in c)
        if w+wc>14: R.append((w+0.7*wc,min(sum(M[a][0][n] for n in sh),sum(M[b][0][n] for n in sh)),a,b,len(sh),len(c),sorted(sh,key=lambda n:df[n])[:7]))
for r in sorted(R,reverse=True)[:34]: print(f'{r[4]:3} defs {r[1]:4} lines {r[5]:3} ctors  {r[2][:36]:36} {r[3][:38]:38}', ', '.join(r[6])[:90])
