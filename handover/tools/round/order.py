import re,os,sys
sys.setrecursionlimit(100000)
F={}
def load(p):
    if p in F: return F[p]
    t=open(p).read(); d=os.path.dirname(p)
    im=[(a,os.path.normpath(os.path.join(d,m))) for m,a in re.findall(r"^import (\S+\.bend) as (\S+)",t,re.M)]
    body=re.sub(r"#.*","",t)
    F[p]=(im,body,set(re.findall(r"^law ([^\s:(]+)",body,re.M))); return F[p]
rank={};by={}
def visit(p,top):
    if p in by: return
    by[p]=top
    for a,q in load(p)[0]:
        if os.path.exists(q): visit(q,top)
    rank[p]=len(rank)
im=load("src/main.bend")[0]
for a,q in im: visit(q,q)
proof={}
for p,(ims,b,l) in F.items():
    for a,q in ims:
        if q in F and F[q][2]:
            for n in re.findall(r"^def "+re.escape(a)+r"\.([^\s(]+)\(",b,re.M):
                if n in F[q][2]: proof[(q,n)]=p
bad=set()
for p,(ims,b,l) in F.items():
    for a,q in ims:
        if q in F and F[q][2]:
            for n in set(re.findall(r"(?<![\w.])"+re.escape(a)+r"\.([\w.]+)\(",b)):
                g=proof.get((q,n))
                if g and g!=p and rank[g]>rank[p]: bad.add((p,by[p],n,g,by[g]))
for x in sorted(bad): print(*[y.replace("src/Targets/shared/roles/proofs/","") for y in x])
