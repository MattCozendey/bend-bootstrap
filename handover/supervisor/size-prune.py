#!/usr/bin/env python3
# size-prune.py TREE MODE: takes templates (~) that no concrete def uses out of the source below src/main.bend, in place. For a diagnosis only.
# "Unused" means: not used below src/main.bend. Other programs (front, server, server_spirv, demand, demand_spirv, partner, coordinator, tests) may use it: never delete from the branch by this list.
# MODE: cut:REGEX (each def whose path:name matches, with ALL that use it, then the templates that lost their last user; SHOW=1 only counts) | list | all | files:REGEX (those in files whose path matches) | names:FILE (path:name, one a line), each with all that use them | not:REGEX (all but those files)
import sys,re,os,collections
R=os.path.abspath(sys.argv[1]).replace(os.sep,'/'); mode=sys.argv[2]
TOK=re.compile(r"[A-Za-z_]\w*(?:\.\w+)*"); HEAD=re.compile(r'^(def|type|law) ([A-Za-z_][\w.]*)')
F={}
def code(t): return '\n'.join(re.sub(r'#.*$','',l) if '"' not in l else l for l in t.split('\n'))
def load(p):
    t=open(p,encoding='utf8',newline='').read()
    imp={m[2]:os.path.normpath(os.path.join(os.path.dirname(p),m[1])).replace(os.sep,'/') for m in re.finditer(r'^import (\.\S+) as (\w+)[ \t]*$',t,re.M)}
    ds={};cur=None;pos=0
    for l in t.split('\n'):
        m=HEAD.match(l)
        if m or (l and not l[0].isspace() and l[0] not in ')}]'):
            if cur: ds[cur[0]]=(cur[1],cur[2],pos); cur=None
        if m: cur=(m[2],m[1],pos)
        pos+=len(l)+1
    if cur: ds[cur[0]]=(cur[1],cur[2],len(t))
    F[p]=(t,imp,ds)
todo=[R+'/src/main.bend']
while todo:
    p=todo.pop()
    if p in F or not os.path.exists(p): continue
    load(p); todo+=F[p][1].values()
use=collections.defaultdict(set); tm=set(); law=set(); con={}
# a constructor stands for its type
for p,(t,imp,ds) in F.items():
    for n,(k,a,b) in ds.items():
        if k=='type':
            for m in re.finditer(r'^  ([\w.]+)\{',t[a:b],re.M): con[(p,m[1])]=(p,n)
def find(p,w):
    t,imp,ds=F[p]; h,_,r=w.partition('.')
    q,n=(imp[h],r) if h in imp and r else (p,w)
    if q not in F: return None
    return (q,n) if n in F[q][2] else con.get((q,n))
for p,(t,imp,ds) in F.items():
    for n,(k,a,b) in ds.items():
        s=code(t[a:b])
        if k=='law': law.add((p,n))
        if k in('def','law') and (re.match(r'def [\w.]+\(\s*~',s) or re.search(r'^  for ~',s,re.M) and k=='law'): tm.add((p,n))
        for w in set(TOK.findall(s)):
            x=find(p,w)
            if x and x!=(p,n): use[x].add((p,n))
fill={}
for p,(t,imp,ds) in F.items():
    for n,(k,a,b) in ds.items():
        x=find(p,n) if k=='def' and '.' in n else None
        if x and x in law and x!=(p,n): fill[(p,n)]=x
# live: each def that is no template and no law, a law that a live def uses or that is no template, and all templates below them
alln={(p,n) for p in F for n in F[p][2]}
live={x for x in alln if x not in tm and x not in fill}|{f for f,l in fill.items() if l not in tm and f not in tm}
rev=collections.defaultdict(set)
for x,us in use.items():
    for u in us: rev[u].add(x)
for f,l in fill.items(): rev[l].add(f); rev[f].add(l)
st=list(live)
while st:
    for y in rev[st.pop()]:
        if y not in live: live.add(y); st.append(y)
dead=alln-live
rel=lambda x:x[0][len(R)+1:]
def up(s,among=None):
    among=dead if among is None else among
    s=set(s); st=list(s)
    while st:
        x=st.pop()
        for u in use[x]|{f for f,l in fill.items() if l==x}|({fill[x]} if x in fill else set()):
            if u in among and u not in s: s.add(u); st.append(u)
    return s
if mode=='list':
    c=collections.Counter(rel(x) for x in dead); print('files',len(F),'templates',len(tm),'dead',len(dead),'bytes',sum(F[p][2][n][2]-F[p][2][n][1] for p,n in dead))
    for x in sorted(dead): print(rel(x)+':'+x[1])
    sys.exit()
kind,_,arg=mode.partition(':')
if kind=='cut':
    S=up({x for x in alln if re.search(arg,rel(x)+':'+x[1])},alln) if arg!='none' else set()
    if any(rel(x)=='src/main.bend' for x in S): sys.exit('this takes main out')
    # templates that no concrete def uses any more
    left=alln-S; live={x for x in left if x not in tm and x not in fill}|{f for f,l in fill.items() if f in left and l not in tm and f not in tm}; st=list(live)
    while st:
        for y in rev[st.pop()]:
            if y in left and y not in live: live.add(y); st.append(y)
    print('cut',len(S),'defs, and then',len(left-live),'templates without a user')
    S=up(S|(left-live),alln); dead=alln
S=S if kind=='cut' else dead if kind=='all' else up(x for x in dead if re.search(arg,rel(x))) if kind=='files' else up(set(x for x in dead if rel(x)+':'+x[1] in set(open(arg).read().split()))) if kind=='names' else dead-up(x for x in dead if re.search(arg,rel(x))) if kind=='not' else sys.exit('mode')
if kind=='not': S=up(S)
if os.environ.get('SHOW'):
    c=collections.Counter(rel(x) for x in S); print(sum(F[p][2][n][2]-F[p][2][n][1] for p,n in S),'bytes in',len(c),'files:',', '.join(f'{k} {v}' for k,v in c.most_common(6))); sys.exit()
by=collections.defaultdict(list)
for p,n in S: by[p].append(F[p][2][n][1:])
for p,cs in by.items():
    t=F[p][0]
    for a,b in sorted(cs,reverse=True): t=t[:a]+t[b:]
    open(p,'w',encoding='utf8',newline='').write(t)
print('took out',len(S),'of',len(dead),'unused templates,',sum(b-a for cs in by.values() for a,b in cs),'bytes, in',len(by),'files')
