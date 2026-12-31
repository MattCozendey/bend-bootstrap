# size-roots.py TREE LISTFILE: for each root the bytes of source, the files, and the laws that stay open in it
import sys,re,os
R=sys.argv[1]; T={}
def rd(p):
    if p not in T:
        try: t=open(p,encoding='utf8').read()
        except OSError: T[p]=None; return None
        imp={m[2]:os.path.normpath(os.path.join(os.path.dirname(p),m[1])) for m in re.finditer(r'^import (\S+)(?: as (\w+))?',t,re.M) if m[1]!='Base'}
        T[p]=(len(t.encode()),imp,re.findall(r'^law ([\w.]+)',t,re.M),{(imp[a.split('.',1)[0]],a.split('.',1)[1]) for a in re.findall(r'^def ([\w.]+)',t,re.M) if '.' in a and a.split('.',1)[0] in imp}|{(p,a) for a in re.findall(r'^def ([\w.]+)',t,re.M)})
    return T[p]
for r in open(sys.argv[2]).read().split():
    p=os.path.normpath(os.path.join(R,r))
    if rd(p) is None: print(0,0,'-',r); continue
    s=set();todo=[p]
    while todo:
        x=todo.pop()
        if x in s or rd(x) is None: continue
        s.add(x); todo+=rd(x)[1].values()
    fills=set().union(*(rd(x)[3] for x in s)); op=[l for x in s for l in rd(x)[2] if (x,l) not in fills]
    print(sum(rd(x)[0] for x in s),len(s),len(op),r,op if op else '')
