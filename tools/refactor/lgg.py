# anti-unification over defs. usage: lgg.py [runtime|proof] [area prefix]   Prints families: common size, holes, lines saved
import re,os,sys,collections,time
sys.setrecursionlimit(20000); t0=time.time(); want=sys.argv[1]; area=sys.argv[2] if len(sys.argv)>2 else ''
isproof=lambda p: bool(re.search(r'/proofs/|proof\.bend|proofs\.bend|/Theory/|spec\.bend|laws\.bend|/Load/(tab|memo)',p))
TOK=re.compile(r'[A-Za-z_][\w.]*|\d+n?|->|=>|==|&&|\|\||[^\s\w]'); OPEN={'(':')','{':'}','[':']','<':'>'}
def parse(ts,i,end):
    out=[]; cur=[]
    while i<len(ts) and ts[i]!=end:
        t=ts[i]
        if t in '({[' or (t=='<' and i and re.match(r'[A-Z]',ts[i-1])):
            g,i=parse(ts,i+1,OPEN[t]); n=(t,)+tuple(g)
            if cur and isinstance(cur[-1],str) and re.match(r'\w',cur[-1]): cur[-1]=(cur[-1],n)
            elif cur and isinstance(cur[-1],tuple) and t!='<' and isinstance(cur[-1][0],str) and re.match(r'\w',cur[-1][0]): cur[-1]=cur[-1]+(n,)
            else: cur.append(n)
        elif t==',': out.append(tuple(cur)); cur=[]
        else: cur.append(t)
        i+=1
    out.append(tuple(cur)); return out,i
size=lambda t: 1 if isinstance(t,str) else sum(map(size,t))
ID=re.compile(r'[A-Za-z_]')
def lgg(a,b,h,self_):
    if a==b: return size(a)
    if isinstance(a,str) and isinstance(b,str):
        if (a,b)==self_: return 1
        if ID.match(a) and ID.match(b):
            if '.' in a or '.' in b or a[0].isupper() or b[0].isupper(): h.setdefault((a,b),0)
            elif re.match(r'(match|case|def)$',a) or re.match(r'(match|case|def)$',b): h[(a,b)]=0
            else: return 1
            return 0
        h.setdefault((str(a),str(b)),0); return 0
    if isinstance(a,tuple) and isinstance(b,tuple) and len(a)==len(b) and a and b and (not isinstance(a[0],str) or not isinstance(b[0],str) or ID.match(a[0]) or a[0]==b[0]):
        return sum(lgg(x,y,h,self_) for x,y in zip(a,b))
    h.setdefault((a,b),0); return 0
D=[]; 
for d,ds,fs in os.walk('src'):
    ds[:]=[x for x in ds if x not in('target','node_modules','tests','bench','solver_contract')]
    for f in fs:
        p=os.path.join(d,f).replace('\\','/')
        if not p.endswith('.bend') or not p.startswith('src/'+area) or isproof(p)!=(want=='proof'): continue
        s=re.sub(r'(?m)[ \t]*#.*$','',open(p,encoding='utf8').read())
        for ch in re.split(r'(?m)^(?=def |type |import |law )',s):
            m=re.match(r'def ([\w.]+)',ch)
            if not m: continue
            ls=[l for l in ch.split('\n') if l.strip()]; al={}
            txt='\n'.join(ls); txt=re.sub(r'(?<![\w.])[A-Z]\w{0,3}\.(?=[A-Za-z])','',txt)   # import names
            tr=tuple(tuple(parse(TOK.findall(l),0,None)[0]) for l in txt.split('\n')); n=size(tr)
            if n<30 or len(ls)<3: continue
            D.append((p,re.sub(r'(?<![\w.])[A-Z]\w{0,3}\.(?=[A-Za-z])','',m.group(1)),tr,n,len(ls)))
# buckets: lines, and for each line its indentation-free kind and arity
def key(tr): return tuple((x[0][0] if x and x[0] and isinstance(x[0][0],str) and x[0][0] in('case','match','def') else '.',len(x),min(len(x[0]),9)) for x in tr)
B=collections.defaultdict(list)
for x in D: B[key(x[2])].append(x)
F=[]
for k,v in B.items():
    reps=[]
    for x in v[:700]:
        for r in reps[:60]:
            h={}; c=lgg(r[0][2],x[2],h,(r[0][1],x[1]))
            if len(h)<=4 and c>=0.62*max(r[0][3],x[3]): r.append(x); r_h[id(r)]=max(r_h.get(id(r),0),len(h)) if (r_h:=globals().setdefault('RH',{})) is not None else 0; break
        else: reps.append([x])
    F+=[r for r in reps if len(r)>1]
RH=globals().get('RH',{})
ar=lambda p: '/'.join(p.split('/')[1:3]) if p.split('/')[1] in('Compiler','Targets','Solver','Front') else p.split('/')[1]
sv=lambda r: sum(x[4] for x in r[1:])-(len(r) if RH.get(id(r),0)>0 else 0)
F=sorted([r for r in F if sv(r)>0],key=sv,reverse=True)
inn=[r for r in F if len({ar(x[0]) for x in r})==1]; out=[r for r in F if len({ar(x[0]) for x in r})>1]
print(f'{want} {area or "all"}: {len(D)} defs, {sum(x[4] for x in D)} lines; families {len(F)}; saved at most: in one area {sum(map(sv,inn))} lines, across areas {sum(map(sv,out))} lines; {time.time()-t0:.0f}s')
N=int(os.environ.get('N','30'))
for name,fam in (('ACROSS AREAS',out),('IN ONE AREA',inn)):
    print('\n## '+name)
    for r in fam[:N]:
        a=collections.Counter(ar(x[0]) for x in r).most_common(3)
        print(f'{sv(r):5} saved {len(r):3}x{r[0][4]:<3} holes {RH.get(id(r),0)}  {", ".join(dict.fromkeys(x[1] for x in r[:5]))[:92]:92}', ', '.join(f'{x}:{n}' for x,n in a))
