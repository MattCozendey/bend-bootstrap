# hidden big-O: recursive defs that walk a whole structure at each step. Repeatable: prints what changed since the last pass
import re,os,sys,json,time,collections
t0=time.time(); S=os.path.dirname(os.path.abspath(__file__)); src={}
for d,ds,fs in os.walk('src'):
    ds[:]=[x for x in ds if x not in('target','node_modules','tests','bench','solver_contract','zz_walk','zz_link')]
    for f in fs:
        if f.endswith('.bend'): p=os.path.join(d,f).replace('\\','/'); src[p]=open(p,encoding='utf8').read()
BASE='bend/bend2/base.bend'; src[BASE]=open(BASE,encoding='utf8').read()
isproof=lambda p: bool(re.search(r'/proofs/|proof\.bend|proofs\.bend|/Theory/|spec\.bend|laws\.bend|tab_all|memo_(base|edit|walk)',p))
ID=r"[A-Za-z_][\w.]*"
def close(s,i):
    d=1
    while i<len(s) and d: d+=(s[i] in '([{')-(s[i] in ')]}'); i+=1
    return i
def split(s):
    out=[];d=0;a=0
    for i,c in enumerate(s):
        if c in '([{': d+=1
        elif c in ')]}': d-=1
        elif c=='<' and re.match(r'<(&|[+\-]?[A-Z])',s[i:]): d+=1
        elif c=='>' and s[i-1:i] not in('-','=') and d>0: d-=1
        elif c==',' and d==0: out.append(s[a:i].strip()); a=i+1
    if s[a:].strip(): out.append(s[a:].strip())
    return out
defs={}; al={}; rectypes={}
for p,s in src.items():
    s=re.sub(r'(?m)^\s*#.*\n','',s); al[p]={m.group(2):os.path.normpath(os.path.join(os.path.dirname(p),m.group(1))).replace('\\','/') for m in re.finditer(r'(?m)^import (\S+) as (\w+)',s)}
    for ch in re.split(r'(?m)^(?=def |type |import |law )',s):
        m=re.match(r'type ([\w.]+)[^\n]*:\n',ch)
        if m:
            nm=m.group(1); rectypes[(p,nm)]=max([len(re.findall(r':\s*'+re.escape(nm)+r'(?![\w.])',l)) for l in ch.split('\n')[1:]] or [0])
        m=re.match(r'def ([\w.]+)\(',ch)
        if not m: continue
        i=close(ch,m.end()); ps=[re.match(r'[~+\-]*([\w.]+)\s*:?\s*(.*)',x,re.S) for x in split(re.sub(r'\s+',' ',ch[m.end():i-1]))]
        ps=[(x.group(1),x.group(2)) if x else ('?','') for x in ps]; k=ch.find(':\n',i); defs[(p,m.group(1))]=(ps,ch[k+2:] if k>=0 else '')
def res(p,n):
    if (p,n) in defs: return (p,n)
    a,_,r=n.partition('.')
    if a in al[p] and (al[p][a],r) in defs: return (al[p][a],r)
    if (BASE,n) in defs: return (BASE,n)
def wide(p,t):   # a type whose walk goes down one way only is a list; a tree with 2+ children only when each is walked
    t=re.sub(r'^[+\-]','',t); m=re.match(ID,t)
    if not m: return 0
    n=m.group(0)
    if n=='List': return 1
    a,_,r=n.partition('.')
    return rectypes.get((p,n)) or (rectypes.get((al[p].get(a),r)) if a in al[p] else 0) or 0
PRIM=re.compile(r'^((Nat|U32|Bool|Cmp|Word|F32|Char|Equal|Unit|Empty)\.|(\w+\.)?(Name\.(is_eq|same|hash)|Node\.has)$)')
CALL=re.compile(r'(?<![\w.])('+ID+r')\(|[()\[\]{},]')
def calls(s):   # one pass with a stack: each call, its arguments, and where it is
    st=[];out=[]
    for m in CALL.finditer(s):
        t=m.group(0)
        if m.group(1): st.append([m.group(1),m.start(),[m.end()]])
        elif t in '([{': st.append(None)
        elif t==',':
            if st and st[-1]: st[-1][2].append(m.start()); 
        elif st:
            x=st.pop()
            if x:
                c=x[2]+[m.start()]; out.append((x[0],[s[c[i]+(i>0):c[i+1]].strip() for i in range(len(c)-1)] if m.start()>x[2][0] else [],x[1],m.end()))
    return out
def clauses(b):   # the innermost case bodies, each with the patterns above it
    st=[];cur=[];out=[]
    for l in b.split('\n'):
        if not l.strip(): continue
        ind=len(l)-len(l.lstrip())
        if re.match(r'\s*(case|match) ',l):
            if cur: out.append(([x[1] for x in st if x[1]],[x[2] for x in st if x[2]],'\n'.join(cur))); cur=[]
            while st and st[-1][0]>=ind: st.pop()
            st.append((ind,l.strip()[5:].rstrip(':') if l.strip().startswith('case') else None,l.strip()[6:].rstrip(':') if l.strip().startswith('match') else None))
        else:
            if st and ind<=st[-1][0]:
                if cur: out.append(([x[1] for x in st if x[1]],[x[2] for x in st if x[2]],'\n'.join(cur))); cur=[]
                while st and st[-1][0]>=ind: st.pop()
            cur.append(l)
    if cur: out.append(([x[1] for x in st if x[1]],[x[2] for x in st if x[2]],'\n'.join(cur)))
    return out
CL={k:clauses(v[1]) for k,v in defs.items()}
CC={k:[(c,calls(c[2])) for c in v] for k,v in CL.items()}
print(f'read in {time.time()-t0:.0f}s',flush=True)
bare=lambda x: re.sub(r'^[+\-&]+','',x.strip())
walks=collections.defaultdict(set); own={}
for (p,n),(ps,b) in defs.items():
    w=set()
    for (pats,ms,c),cl in CC[(p,n)]:
        cs=[a for g,a,_,_ in cl if res(p,g)==(p,n)]
        if not cs: continue
        bound=set(re.findall(r'[+\-]?\b([a-z_]\w*)\b',' '.join(pats)))
        for i,(x,t) in enumerate(ps):
            hit=[bare(a[i]) for a in cs if len(a)>i and bare(a[i]) in bound]
            if not hit: continue
            if wide(p,t)==1: w.add(i)
            elif wide(p,t)>1 and len(set(hit))>1:   # a tree: a walk only when the sides are both taken, not one of them by a test
                lazy=[any(ms_>=s0 and me_<=e0 and re.search(r'\w+ => ',c[s0:ms_]) for g0,_,s0,e0 in cl if re.search(r'(^|\.)(if|pick)$',g0)) for g,a,ms_,me_ in cl if res(p,g)==(p,n)]
                if not all(lazy): w.add(i)
    own[(p,n)]=w; walks[(p,n)]|=w
users=collections.defaultdict(list)   # (walker, position) -> who gives it a parameter of its own
for (p,n),(ps,b) in defs.items():
    nm={x:i for i,(x,t) in enumerate(ps)}
    for _,cl in CC[(p,n)]:
        for g,a,_,_ in cl:
            if PRIM.match(g): continue
            r=res(p,g)
            if r and r!=(p,n):
                for j,x in enumerate(a):
                    if bare(x) in nm: users[(r,j)].append(((p,n),nm[bare(x)]))
todo=[(k,j) for k,w in own.items() for j in w]
while todo:
    for k,i in users[todo.pop()]:
        if i not in walks[k]: walks[k].add(i); todo.append((k,i))
F=[]
for (p,n),(ps,b) in defs.items():
    if p==BASE or not own[(p,n)]: continue
    names=[x for x,t in ps]
    for (pats,ms,c),cc in CC[(p,n)]:
        me=[(a,s,e) for g,a,s,e in cc if res(p,g)==(p,n)]
        if not me: continue
        bound=set(re.findall(r'[+\-]?\b([a-z_]\w*)\b',' '.join(pats))); tails={bare(a[i]) for a,_,_ in me for i in own[(p,n)] if i<len(a)}&bound
        same={x for i,x in enumerate(names) if all(i<len(a) and bare(a[i])==x for a,_,_ in me)}; acc=set(names)-same-bound
        for g,a,s,e in cc:
            r=res(p,g)
            if not r or r==(p,n) or PRIM.match(g): continue
            for j in walks[r]:
                if j>=len(a): continue
                x=bare(a[j]); why=None
                if any(s<ms_ and me_<=e for _,ms_,me_ in me) and re.search(r'(?<![\w.])'+re.escape(n)+r'\(',x): why='result of the recursion'
                elif x in tails: why='the rest'
                elif x in same and x not in bound: why='unchanged'
                elif x in acc: why='accumulator'
                if why: F.append((why,p,n,g,x if len(x)<30 else '..',r))
seen=set(); G=[]
for f in F:
    k=f[:4]
    if k not in seen: seen.add(k); G.append(f)
old=set()
try: old=set(map(tuple,json.load(open(S+'/bigo.json'))))
except Exception: pass
json.dump([list(f[:4]) for f in G],open(S+'/bigo.json','w'))
for part in ('runtime','proof'):
    H=[f for f in G if isproof(f[1])==(part=='proof')]; print(f'\n## {part}: {len(H)} calls that walk a whole structure at each step, in {len({f[1:3] for f in H})} defs'); 
    for w in ('result of the recursion','accumulator','the rest','unchanged'):
        K=[f for f in H if f[0]==w]; print(f'  {w}: {len(K)}')
        if part=='runtime' or '-v' in sys.argv:
            for f in sorted(K,key=lambda f:f[1]): print(f'     {f[1].replace("src/",""):44} {f[2][:34]:34} {f[3]}(.. {f[4]} ..)'+('' if f[:4] in old else '  NEW' if old else ''))
print(len(defs),'defs,',sum(1 for k in own if own[k]),'walk a list or a whole tree;',f'{time.time()-t0:.0f}s')
