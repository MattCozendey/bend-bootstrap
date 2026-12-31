# size.py: how much of the lane module each function of Machine/group.bend is, with all its copies: an estimate, as each use of a function is a copy
import re,sys
from functools import lru_cache
s=open('src/Targets/Spirv/Machine/group.bend').read()
D={}
for m in re.finditer(r'^def ([\w.]+)\(([^\n]*)\n((?:  .*\n|\n)+)',s,re.M): D[m[1]]=re.sub(r'#.*','',m[3])
names=sorted(D,key=len,reverse=True); rx=re.compile(r'(?<![\w.])('+'|'.join(map(re.escape,names))+r')\(')
def mult(body):
    # Each(~(i => X), n, ..): X counts n times
    out=[];st=[];i=0;w=1
    pos=[]
    for m in re.finditer(r'Each\(',body):
        d=0;j=m.end()-1
        while True:
            if body[j]=='(': d+=1
            if body[j]==')':
                d-=1
                if d==0: break
            j+=1
        seg=body[m.start():j]; t=re.search(r', (\w+(?:\(\))?),? ?[\w]*$',seg); k=t and t[1]
        n={'Entries()':8,'Bits()':6}.get(k) or (int(k[:-1]) if k and k[:-1].isdigit() else 8)
        pos.append((m.start(),j,n))
    def w(p):
        r=1
        for a,b,n in pos:
            if a<p<b: r*=n
        return r
    return w
@lru_cache(None)
def calls(f):
    b=D[f]; w=mult(b); own=0; cs=[]
    for m in re.finditer(r'Ma\.\w+\(|Sh\.(?:Exp|Code)\.\w+\{|When\(|Seq\(|Hold\(',b): own+=w(m.start())
    for m in rx.finditer(b):
        if m[1]!=f: cs.append((m[1],w(m.start())))
    return own,tuple(cs)
@lru_cache(None)
def size(f): own,cs=calls(f); return own+sum(n*size(g) for g,n in cs)
root='Group.shader'; cnt={}
def walk(f,k):
    cnt[f]=cnt.get(f,0)+k
    for g,n in calls(f)[1]: walk(g,k*n)
walk(root,1); T=size(root)
print('all',T)
for f in sorted(cnt,key=lambda f:-cnt[f]*size(f))[:45]: print(f'{f:22} {cnt[f]:5} copies of {size(f):6} = {cnt[f]*size(f)/T:6.1%}')
