# The engine half for any target: the functions of a target become ~ parameters. usage: gen2.py [save] [show FILE]
import bendlib as B,re,sys,collections,json
P=lambda p:B.norm(B.ROOT+'/'+p); rel=lambda p:p[len(B.ROOT)+1:]
E='Incremental/Engine/proofs/'
EN=P('Incremental/Engine/impl.bend'); CO=P('Incremental/Engine/core.bend'); OB=P('Targets/Wasm/Object/impl.bend'); LK=P('Targets/Wasm/Link/impl.bend'); BU=P('Targets/Wasm/Build/impl.bend'); TU_=P('Targets/Wasm/tuning.bend'); TN=P(E+'turns.bend')
CFG=[p for p in [P('Compiler/config.bend'),P('Compiler/Config/impl.bend')]]
FILES=json.load(open('gen2_files.json')); SKIP={tuple(x) for x in json.load(open('gen2_skip.json'))}
fs=B.load(); F2={P(E+f+'.bend') if '/' not in f else P(f) for f in FILES}
FN=['lim','of','homes','names','rt_homes','with','empty','link']; TY=['R','O','L','P']; ORD=['lim','R','O','L','P','of','homes','names','rt_homes','with','empty','link']
VAR={'lim':'lim','of':'mk','homes':'hom','names':'nam','rt_homes':'sth','with':'str','empty':'emp','link':'lnk'}
WASM={'lim':'@TU@.limits()','R':'@OB@.Obj','O':'@OB@.Obj','L':'@LK@.Linked','P':'@LK@.Patch','of':'@OB@.Obj.of','homes':'@BU@.Obj.homes','names':'@EN@.Obj.names','rt_homes':'@BU@.Obj.homes','with':'@LK@.Runtime.with','empty':'@EN@.Link.none','link':'@EN@.Link.step'}
TYPE={'lim':'{Cfg}.Limits','of':'List<&2, {Nt}.Fun> -> {O}','homes':'{O} -> List<&2, {Nt}.Home>','names':'{O} -> {Nt}.Home -> Bool','rt_homes':'{R} -> List<&2, {Nt}.Home>','with':'{R} -> List<&2, {Nt}.Fun> -> {R}','empty':'{R} -> {L}',
 'link':'{L} -> {R} -> List<&2, {Be}.Edit<{O}>> -> {Nm}.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, {Nt}.Home> -> {Be}.LinkOut<{L}, {P}>'}
USES={'lim':'','of':'O','homes':'O','names':'O','rt_homes':'R','with':'R','empty':'RL','link':'ROLP'}
AL={"Cfg":"Compiler/shared.bend"}
def sig(p,n):
    k,a,b=fs[p].defs[n]; t=fs[p].text[a:b]; i=len(k)+1+len(n)
    if k=='law': return [(m[1],m[2]) for m in re.finditer(r'^  for ([-+~]?)(\w+):',t,re.M)]
    if t[i:i+1] not in('(','<'): return []
    if t[i]=='<': return [re.match(r'\s*([-+~]?)(\w+)',x).groups() for x in B.args('('+t[i+1:t.index('>',i)]+')',0)[0]]
    return [re.match(r'\s*([-+~]?)(\w+)',x).groups() for x in B.args(t,i)[0]]
SIG={}
def S(q,d):
    if (q,d) not in SIG: SIG[(q,d)]=sig(q,d)
    return SIG[(q,d)]
TV={'R':'R','TR':'R','O':'O','TO':'O','L':'L','TL':'L','P':'P'}
def body(p,n):
    k,a,b=fs[p].defs[n]; t=fs[p].text[a:b]; i=t.index(':\n') if ':\n' in t else -1
    return re.sub(r'\s*\n\s*(#[^\n]*)?','\n',t[i+2:].strip())
def is_fw(p,n):
    """a forward: one expression, no match, no local name"""
    t=fs[p].defs[n]; 
    if t[0]!='def': return False
    b=body(p,n); return not re.search(r'^(match|case|\+\w+ ?=|%|\()',b,re.M) and re.match(r'(Co|Be|Wk|Bd)\.',b) is not None
NB=P('Targets/Wasm/Link/numbers.bend')
def linker(p,n):
    k,a,b=fs[p].defs[n]; r=[]
    for m in B.TOK.finditer(fs[p].text,a,b):
        if m.start()>0 and fs[p].text[m.start()-1]=='.': continue
        q,d,z=B.resolve(fs,fs[p],m.group())
        if not z and q==p and p!=TN: continue
        if q==LK and d not in('Linked','Patch','Runtime.with') or q==NB and d!='Part' or rel(q).startswith('Targets/Wasm/Link/proofs') or q==OB and d not in('Obj','Obj.of','Obj.homes') or q==BU and d!='Obj.homes' and not is_fw(q,d) or q==EN and d not in('Obj.names','Link.none','Link.step') and d in fs[q].defs and not is_fw(q,d) or q==P(E+'laws.bend') and d not in fs[q].defs: r.append(m.group())
        if q==TN and (q,d) not in {(TN,x) for x in fs[TN].defs if is_fw(TN,x)} and q not in F2: r.append(m.group())
    return r
class C:
    def __init__(s):
        s.set={(p,n) for p in F2 for n in fs[p].defs}
        s.why={x:linker(*x) for x in s.set}; s.why={x:v for x,v in s.why.items() if v}
        for x in s.set:
            if (rel(x[0]).rsplit('/',1)[1],x[1]) in SKIP: s.why[x]=['by hand']
        dep={}
        for p,n in s.set:
            k,a,b=fs[p].defs[n]; d=set()
            for m in B.TOK.finditer(fs[p].text,a,b):
                q,r,z=B.resolve(fs,fs[p],m.group())
                while r and q in fs and r not in fs[q].defs: r=r.rpartition('.')[0]
                if q in fs and r and (q,r)!=(p,n): d.add((q,r))
            m=re.match(r'def (\w+)\.([\w.]+)\(',fs[p].text[a:b]); dep[(p,n)]=d
        bad=set(s.why); ch=True
        while ch:
            ch=False
            for x in s.set-bad:
                if dep[x]&bad: bad.add(x); ch=True
        s.bad=bad; s.set-=bad; s.dep=dep
        s.need={x:set() for x in s.set}; s.tm=set(); s.err=[]; s.va={}
        for p in F2:
            f=fs[p]; words={w for m in B.tokens(f) for w in [m.group().split('.')[0]]}|set(f.imports)
            locs=set(re.findall(r'(?:[-+~]|\b)(\w+):',f.text))|set(re.findall(r'\+(\w+)',f.text))
            s.va[p]={v:(v if v not in words else {'R':'TR','O':'TO','L':'TL','P':'TP'}[v]) for v in TY}; 
            for v in FN: s.va[p][v]=VAR[v] if VAR[v] not in words|locs else VAR[v]+'0'
        ch=True
        while ch:
            ch=False
            for x in s.set:
                got=set(); tm=[False]; s.rw(x,None,got,tm)
                for g in list(got): got|=set(USES.get(g,''))
                if got-s.need[x]: s.need[x]|=got; ch=True
                if (tm[0] or got&set(FN)) and x not in s.tm and got&set(TY): s.tm.add(x); ch=True
        s.err=[]
    def order(s,x): return [v for v in ORD if v in s.need[x]]
    def rw(s,x,al,got,tm):
        """the text of the def x converted; al: file -> alias getter (None: only measure)"""
        p,n=x; k,a,b=fs[p].defs[n]; return s.go(p,x,fs[p].text[a:b],al,got,tm,True,None,head=len(k)+1)
    def v(s,p,g,got): got.add(g); return s.va[p][g]
    def alias(s,al,q): return al(q) if al else 'X'
    def go(s,p,x,t,al,got,tm,inside,ctx,head=-1,src=None):
        """t: text whose names are those of the file src (default p), to be written into the file p. ctx: the type variable that the place asks for"""
        src=src or p; f=fs[src]; out=[]; i=0; spans=list(B.code_spans(t)); code=lambda j:any(a<=j<b for a,b in spans)
        conv=x in s.set
        def name(q,r,z,w):
            if not z and src==p: return w
            if not z and r.split('.')[0] in SUB: return w
            if q not in fs: return w
            if not z and r not in fs[q].defs and r.rpartition('.')[0] not in fs[q].defs: return w
            return w if src==p else s.alias(al,q)+'.'+r
        SUB=()
        while True:
            m=B.TOK.search(t,i)
            if not m: out.append(t[i:]); break
            if (m.start()>0 and t[m.start()-1]=='.') or not code(m.start()) or m.start()==head: out.append(t[i:m.end()]); i=m.end(); continue
            out.append(t[i:m.start()]); w=m.group(); q,r,z=B.resolve(fs,f,w); j=m.end(); nx=t[j:j+1]; pre=''.join(out)[-14:]
            if conv:
                if q==TU_ and r=='limits': out.append(s.v(p,'lim',got)); i=j+2; continue
                if q==OB and r=='Obj' and nx!='{':
                    c=ctx if t.strip()==w or re.fullmatch(r'~?[\w.]+',t.strip()) else None
                    g=c if c in('R','O') else 'R' if re.search(r'(?<![\w.])[-+]?(rt|r0|\w*runtime)\d?(\([^()]*\))?: *$|== *(rt|r0)\d? : $',pre) or s.rt_eq(t,m.start()) else 'O'
                    out.append(s.v(p,g,got)); i=j; continue
                if q==LK and r in('Linked','Patch') and nx!='{': out.append(s.v(p,'L' if r=='Linked' else 'P',got)); i=j; continue
                fnv={(OB,'Obj.of'):'of',(BU,'Obj.homes'):'homes',(EN,'Obj.names'):'names',(LK,'Runtime.with'):'with',(EN,'Link.none'):'empty',(EN,'Link.step'):'link'}.get((q,r))
                if fnv:
                    if fnv=='homes' and ctx=='S': fnv='rt_homes'
                    out.append(s.v(p,fnv,got)); i=j; continue
                if q==OB and r=='Obj.homes' and nx=='(':
                    c,e=B.args(t,j)
                    if c[1]!='Nil{}': s.err.append((x,w,c[1])); 
                    c0=s.go(p,x,c[0],al,got,tm,inside,None,src=src)
                    h='rt_homes' if re.fullmatch(r'-?\+?(rt|r0)\d?|_',c[0]) and not (c[0]=='_' and not s.near_rt(t,m.start())) or re.match(r'(La\.)?Start\(|\w+\.Turn\.runtime\(|La\.Start\(|(\w+\.)?Lk\.Runtime\.with|Tu\.Turn\.runtime|Lk\.Runtime\.with',c[0]) else 'homes'
                    out.append(s.v(p,h,got)+'('+c0+')'); i=e; continue
                # forwards are written out
                if q in(EN,BU,TN) and (q,r) not in s.set and r in fs[q].defs and is_fw(q,r):
                    ps=[y[1] for y in S(q,r)]; c,e=(B.args(t,j) if nx=='(' else ([],j))
                    if len(c)!=len(ps): s.err.append((x,w,'arity',len(c),len(ps))); out.append(w); i=j; continue
                    c=[s.go(p,x,y.lstrip('~'),al,got,tm,inside,None,src=src) for y in c]
                    bd=s.go(p,x,body(q,r),al,got,tm,inside,None,src=q); 
                    for y,z2 in sorted(zip(ps,range(len(ps))),key=lambda u:-len(u[0])): bd=re.sub(r'(?<![\w.])'+y+r'(?![\w])(?!\.)',f'\x01{z2}\x02',bd)
                    for z2 in range(len(ps)): bd=bd.replace(f'\x01{z2}\x02',c[z2])
                    out.append(bd.replace('\n',' ')); i=e; continue
            d=r
            if q in fs:
                while d and d not in fs[q].defs: d=d.rpartition('.')[0]
            y=(q,d)
            if q in fs and d and d==r and d in fs[q].defs and nx in('(','<') and fs[q].defs[d][0] in('def','type','law') and nx!='{':
                sg=S(q,d); fill=q
                if nx=='(' : c,e=B.args(t,j)
                else:
                    try: e2=s.angle(t,j); c=B.args('('+t[j+1:e2-1]+')',0)[0]; e=e2
                    except Exception: c=None
                if c is not None:
                    nw=[]
                    for u,yy in enumerate(c):
                        cx=TV.get(sg[u][1]) if u<len(sg) else None
                        if u<len(sg) and sg[u][1] in('start_homes',): cx='S'
                        bare=yy.lstrip('~+-'); 
                        zz=s.go(p,x,yy,al,got,tm,inside,cx,src=src)
                        if conv and u<len(sg) and sg[u][0]=='~' and cx and (yy.lstrip('~').strip() in('Ob.Obj',) or B.resolve(fs,f,yy.lstrip('~').strip())[1] in('Obj','Linked','Patch')): tm[0]=True
                        nw.append(zz)
                    ins=[]
                    if y in s.set:
                        for g in s.order(y):
                            if conv: got.add(g)
                            pre2='~' if g in FN or y in s.tm else ''
                            ins.append(pre2+(s.va[p][g] if conv else s.wasm(al,g)))
                        if conv and y in s.tm: tm[0]=True
                    out.append(name(q,r,z,w)+t[j]+', '.join(ins+nw)+{'(':')','<':'>'}[t[j]]); i=e; continue
            if y in s.set and d==r and s.order(y) and nx not in('{',):
                k2=fs[q].defs[d][0]
                ins=[('~' if (g in FN or y in s.tm) and k2!='type' else '')+(s.va[p][g] if conv else s.wasm(al,g)) for g in s.order(y)]
                if conv: got.update(s.order(y))
                if k2=='type': out.append(name(q,r,z,w)+'<'+', '.join(ins)+'>'); i=j; continue
                if not S(q,d) and k2=='def': out.append(name(q,r,z,w)+'('+', '.join(ins)+')'); i=j; continue
                s.err.append((x,w,'as a value'))
            out.append(name(q,r,z,w)); i=j
        return ''.join(out)
    def near_rt(s,t,i): return False
    def rt_eq(s,t,i):
        """the type at i closes an equation between runtimes: { a == b : Obj }"""
        if not re.match(r'[\w.]+\s*\}',t[i:]): return False
        d=0; k=i-1
        while k>=0:
            if t[k] in '}])': d+=1
            elif t[k] in '{[(':
                if d==0: break
                d-=1
            k-=1
        e=t[k+1:i]; return re.search(r'La\.Start\(|(?<![\w.])Start\(|runtime\(|Runtime\.with\(|^(rt|r0)\d? ==|== (rt|r0)\d? :',e) is not None
    def angle(s,t,i):
        d=0; k=i
        while k<len(t):
            if t[k]=='<': d+=1
            elif t[k]=='>' and t[k-1] not in '-=': d-=1
            elif t[k]=='\n': raise Exception('line')
            if d==0: return k+1
            k+=1
        raise Exception('angle')
    def wasm(s,al,g):
        t=WASM[g]
        for a,q in(('TU',TU_),('OB',OB),('LK',LK),('BU',BU),('EN',EN)):
            if f'@{a}@' in t: t=t.replace(f'@{a}@',s.alias(al,q))
        return t
    def headed(s,x,t,al):
        p,n=x; k=fs[p].defs[n][0]; o=s.order(x)
        if not o: return t
        q=lambda c,d:s.alias(al,P(d)) if '{'+c+'}' in ' '.join(TYPE[g] for g in o if g in FN) else ''
        env={'Nt':q('Nt','Compiler/Native/impl.bend'),'Be':q('Be','Targets/shared/backend.bend'),'Nm':q('Nm','Compiler/Names/impl.bend'),'Cfg':q('Cfg',AL['Cfg']),**{v:s.va[p][v] for v in TY}}
        ps=[]
        for g in o:
            if g in TY: ps.append((('~' if x in s.tm else '-') if k!='type' else '-')+s.va[p][g]+': Data')
            else: ps.append('~'+s.va[p][g]+': '+TYPE[g].format(**env))
        i=len(k)+1+len(n)
        if k=='type': return t[:i]+('<'+', '.join(ps)+', '+t[i+1:] if t[i]=='<' else '<'+', '.join(ps)+'>'+t[i:])
        if k=='law':
            j=t.index('\n',i)+1; return t[:j]+''.join(f'  for {y}\n' for y in ps)+t[j:]
        assert t[i]=='(',(x,t[:80])
        # the fill of a law has no types
        m=re.match(r'def (\w+)\.([\w.]+)\(',t)
        if m and m[1] in fs[p].imports and fs[p].imports[m[1]] in fs and fs[fs[p].imports[m[1]]].defs.get(m[2],('',))[0]=='law': ps=[y.split(':')[0].lstrip('~-') for y in ps]
        return t[:i+1]+', '.join(ps)+('' if t[i+1]==')' else ', ')+t[i+1:]
    def run(s,save):
        done={}
        for p,f in list(fs.items()):
            hit=p in F2
            if not hit and not any(q in F2 for q in f.imports.values()): continue
            if p in(EN,): continue
            base=f.text; extra={}
            used=set(f.imports)|{m.group().split('.')[0] for m in B.tokens(f)}|set(re.findall(r'\b[A-Z]\w*\b',f.text))
            pref={OB:'Ob',LK:'Lk',BU:'Bui',EN:'En',CO:'Co',TU_:'Tune',P('Targets/shared/backend.bend'):'Be',P('Targets/shared/walk.bend'):'Wk',P('Compiler/Names/impl.bend'):'Nm',P('Compiler/Native/impl.bend'):'Nt',P(AL['Cfg']):'Cfg',P('Compiler/Build/impl.bend'):'Bd',P('Targets/shared/homes.bend'):'Hm',P('Targets/shared/proofs/turns.bend'):'Tu'}
            def al(q):
                for a,r in f.imports.items():
                    if r==q: return a
                if q in extra: return extra[q]
                a=pref.get(q) or 'Q'; b=a; i=2
                while b in used|set(extra.values()): b=f'{a}{i}'; i+=1
                extra[q]=b; return b
            out=[]; last=0
            for n,(k,a,b) in sorted(f.defs.items(),key=lambda z:z[1][1]):
                x=(p,n); u=s.rw(x,al,set(),[False]); u=s.headed(x,u,al) if x in s.set else u
                out.append(f.text[last:a]); out.append(u); last=b
            new=''.join(out)+f.text[last:]
            if new!=base:
                if extra:
                    ls=new.split('\n'); k=max(i for i,l in enumerate(ls) if l.startswith('import ')); ls[k+1:k+1]=[f'import {f.rel(q)} as {a}' for q,a in extra.items()]; new='\n'.join(ls)
                done[p]=new
        if save:
            for p,t in done.items(): fs[p].set(t); B.prune(fs[p]) if False else None; fs[p].save()
        return done
if __name__=='__main__':
    c=C(); n=collections.Counter(''.join(v[0] if v in TY else v[:2] for v in c.order(x)) or '-' for x in c.set)
    print('defs',len(c.set),'left out',len(c.bad),'of them directly',len(c.why),n.most_common(12))
    by=collections.defaultdict(list)
    for x,v in c.why.items(): by[rel(x[0]).split('/')[-1]].append(x[1]+':'+','.join(sorted(set(v))[:3]))
    for f,v in sorted(by.items()): print(' ',f,len(v),'|',' '.join(v)[:700])
    b2=collections.Counter(rel(x[0]).split('/')[-1] for x in c.bad); print(dict(b2))
    d=c.run('save' in sys.argv); print('files',len(d),'bytes',sum(len(fs[p].text) for p in d) if 'save' in sys.argv else (sum(len(fs[p].text) for p in d),sum(len(t) for t in d.values())))
    for e in sorted({str((rel(e[0][0]).split('/')[-1],e[0][1])+tuple(e[1:])) for e in c.err})[:60]: print(e)
    json.dump(['src/'+rel(p) for p in d],open('gen2_out.json','w'))
    if 'show' in sys.argv: print(d.get(P(E+sys.argv[sys.argv.index('show')+1]+'.bend'),'none')[int(sys.argv[-2]):int(sys.argv[-1])])
