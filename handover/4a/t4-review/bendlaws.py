# usage (WSL): bendlaws.py MAINBOOK OURBOOK LAWS.txt OUT: for each line of frozen/laws.txt the new line, and the defs that both fingerprints hold (as BendLaws.lean reaches them)
import re,sys,json
MB,NB,LF,OUT=sys.argv[1:5]
def index(p):
    ix={}; f=open(p,'rb'); at=0; prev=None
    while True:
        at=f.tell(); l=f.readline()
        if not l: break
        m=re.match(rb'(?:opaque )?(\S+) : ',l)
        if m: ix[m[1].decode()]=at
    return f,ix
def text(b,k): f,ix=b; f.seek(ix[k]); return f.readline().decode(),f.readline().decode()
NAME=re.compile(r"(?<![.\w'])[A-Za-z_][\w.]*")
def refs(b,t): return [x for x in dict.fromkeys(NAME.findall(t)) if x in b[1]]
def reach(b,law,progs):
    seen={}; todo=refs(b,text(b,law)[0].split(' : ',1)[1])
    while todo:
        k=todo.pop()
        if k in seen: continue
        T,v=text(b,k); seen[k]=1; todo+=refs(b,T.split(' : ',1)[1])+([] if k in progs else refs(b,v))
    return set(seen)
nice=lambda n:re.sub(r'__','_',re.sub(r'_3a_',': ',re.sub(r'_2f_','/',re.sub(r'_2e_','.',n))))
M,N=index(MB),index(NB)
MAP=json.load(open(OUT+'.map.json')); lines=[]; out=[]
for row in open(LF).read().split('\n'):
    if not row: continue
    law,ps,h=row.split(' '); ps=[p for p in ps.split(',') if p!='-']; nl=MAP['laws'].get(law,law)
    np=[]
    for p in ps:
        q=MAP['programs'].get(p,p)
        for x in ([q] if isinstance(q,str) else q):
            if x and x not in np: np.append(x)
    r=reach(M,law,set(ps)); miss=[p for p in [nl,*np] if p not in N[1]]
    if miss: out.append(dict(old=law,new=nl,miss=miss)); continue
    r2=reach(N,nl,set(np)); unused=[p for p in np if p not in r2]
    out.append(dict(old=law,new=nl,progs=ps,nprogs=[p for p in np if p in r2],unused=unused,h=h,a=sorted(r),b=sorted(r2)))
    print(nice(law),'|',len(r),'->',nice(nl),len(r2),'| programs that the new one does not reach:',[nice(x) for x in unused])
for x in out:
    if 'miss' in x: print('NOT IN OUR BOOK',nice(x['old']),[nice(k) for k in x['miss']])
json.dump(out,open(OUT,'w'))
