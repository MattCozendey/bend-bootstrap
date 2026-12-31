# Make proofs general over the types of a target: R (runtime), O (object), L (linked program), as erased parameters.
from classes import *
import re,sys
EN=B.norm(B.ROOT+'/'+E); CO=B.norm(B.ROOT+'/Incremental/Engine/core.bend'); OB=B.norm(B.ROOT+'/Targets/Wasm/Object/impl.bend'); LK=B.norm(B.ROOT+'/Targets/Wasm/Link/impl.bend')
VARS='ROL'
def params(p,n):
    """names of the parameters of a def with their marks"""
    k,a,b=fs[p].defs[n]; t=fs[p].text[a:b]; i=len(k)+1+len(n)
    if t[i:i+1]!='(': return []
    return [re.match(r'\s*([-+~]?)(\w+)',x).groups() for x in B.args(t,i)[0]]
def body(p,n):
    k,a,b=fs[p].defs[n]; t=fs[p].text[a:b]; return t[t.index(':\n')+2:].strip()
# forwards of the engine that need only types: name -> (parameters, [(text or slot)])
FW={}
for n,(k,a,b) in fs[EN].defs.items():
    if k!='def' or fn((EN,n)): continue
    t=body(EN,n); m=re.match(r'Co\.([\w.]+)([(<])',t)
    if not m or '\n' in t: continue
    if m[2]=='<': c=[x.strip() for x in t[m.end():-1].split(',')]; sig=['R','O','L']
    else:
        c,e=B.args(t,m.end()-1); sig=[x[1] for x in params(CO,m[1])]
        if e!=len(t) or len(sig)!=len(c): continue
    out=[]; ok=True; ps=[x[1] for x in params(EN,n)]
    for s,x in zip(sig,c):
        y=x.lstrip('~')
        if y in('Ob.Obj','Lk.Linked'): v=s if s in VARS else ('O' if y=='Ob.Obj' else 'L'); out.append(('T',v))
        elif y in ps: out.append(('P',ps.index(y)))
        else: ok=False
    if ok: FW[n]=(len(ps),m[1],m[2],out)
CON={'R':'@Ob@.Obj','O':'@Ob@.Obj','L':'@Lk@.Linked'}
def runtime(text,i):
    """whether the Ob.Obj at i is a runtime"""
    return re.search(r'(?<![\w.])[-+]?(rt|r0)\d?: *$',text[max(0,i-12):i]) is not None
RT={('ops.bend','Seed.runtime'),('turns.bend','Turn.runtime')}
class Conv:
    def __init__(s,C): s.C=C; s.need={x:set() for x in C}; s.err=[]; s.fix()
    def fix(s):
        ch=True
        while ch:
            ch=False
            for x in s.C:
                k,a,b=fs[x[0]].defs[x[1]]; got=set(); s.rw(fs[x[0]],x,fs[x[0]].text[a:b],None,got)
                if got-s.need[x]: s.need[x]|=got; ch=True
        s.err=[]
    def order(s,x): return [v for v in VARS if v in s.need[x]]
    def rw(s,f,x,t,names,got):
        """the text t of the def x (None: no conversion) in the file f. names: variable -> text"""
        nm=names or {v:v for v in VARS}; out=[]; i=0; spans=list(B.code_spans(t)); inside=x in s.C if x else False
        def code(j): return any(a<=j<b for a,b in spans)
        while True:
            m=B.TOK.search(t,i)
            if not m: out.append(t[i:]); break
            if m.start()>0 and t[m.start()-1]=='.' or not code(m.start()): out.append(t[i:m.end()]); i=m.end(); continue
            out.append(t[i:m.start()]); w=m.group(); q,r,z=B.resolve(fs,f,w); j=m.end(); nx=t[j:j+1]
            if x and m.start()==len(fs[x[0]].defs[x[1]][0])+1: out.append(w); i=j; continue
            def ty(v): got.add(v); return nm[v]
            if inside and q==OB and r=='Obj' and z: out.append(ty('R' if runtime(t,m.start()) or (x[0].rsplit('/',1)[1],x[1]) in RT else 'O')); i=j; continue
            if inside and q==LK and r=='Linked' and z: out.append(ty('L')); i=j; continue
            if inside and q==EN and z:
                if r in FW:
                    n,co,br,sl=FW[r]; al=nm.get('Co','Co')
                    if nx=='(': c,e=B.args(t,j)
                    elif n==0: c,e=[],j
                    else: s.err.append((x,w,'no call')); out.append(w); i=j; continue
                    if len(c)!=n: s.err.append((x,w,'arity',len(c),n)); out.append(w); i=j; continue
                    c=[s.rw(f,x,y,names,got) if B.TOK.search(y) else y for y in c]
                    if n==0 and nx=='(' : pass
                    out.append(f'{al}.{co}'+br+', '.join(ty(v) if h=='T' else c[v] for h,v in sl)+(')' if br=='(' else '>')); i=e; continue
                s.err.append((x,w,'engine def with no forward')); out.append(w); i=j; continue
            d=r; con=False
            if q in fs:
                while d and d not in fs[q].defs: d=d.rpartition('.')[0]; con=True
            y=(q,d)
            if y in s.C and not con and nx!='{':
                a=s.order(y); 
                if inside: got.update(a)
                if a:
                    v=[nm[u] if inside else s.con(f,u) for u in a]
                    if fs[q].defs[d][0]=='type':
                        if nx=='<': out.append(w+'<'+', '.join(v)+', '); i=j+1
                        else: out.append(w+'<'+', '.join(v)+'>'); i=j
                    elif nx=='(':
                        c=t[j+1:]; e=c.lstrip()[:1]
                        out.append(w+'('+', '.join(v)+('' if e==')' else ', ')); i=j+1
                    elif not params(q,d): out.append(w+'('+', '.join(v)+')'); i=j
                    else: s.err.append((x,w,'not a call')); out.append(w); i=j
                    continue
            out.append(w); i=j
        return ''.join(out)
    def con(s,f,v): return CON[v]
    def head(s,x,t):
        a=s.order(x); k=fs[x[0]].defs[x[1]][0]; i=len(k)+1+len(x[1])
        if not a: return t
        nm=s.nm[x[0]]
        if k=='type':
            v=', '.join(f'-{nm[u]}: Data' for u in a)
            return t[:i]+('<'+v+', '+t[i+1:] if t[i]=='<' else '<'+v+'>'+t[i:])
        v=', '.join(f'-{nm[u]}: Data' for u in a)
        assert t[i]=='(',(x,t[:60])
        return t[:i+1]+v+('' if t[i+1]==')' else ', ')+t[i+1:]
    def run(s,save=False):
        s.nm={}; n=0; files=set()
        for p in {x[0] for x in s.C}:
            f=fs[p]; used=set(f.imports)|{w.split('.')[0] for w in B.TOK.findall(f.text)}
            s.nm[p]={v:(v if v not in used else {'R':'TR','O':'TO','L':'TL'}[v]) for v in VARS}
            for v,w in s.nm[p].items(): assert v==w or w not in used,(p,v,w)
        for p,f in list(fs.items()):
            if p==EN or 'Joining' in p: continue
            hit=any(x[0]==p for x in s.C)
            if not hit and not any(q in {y[0] for y in s.C} for q in f.imports.values()): continue
            if hit:
                c=f.need(CO,'Co'); s.nm[p]['Co']=c
            out=[]; last=0; new=f.text
            for d,(k,a,b) in sorted(f.defs.items(),key=lambda z:z[1][1]):
                t=f.text[a:b]; x=(p,d)
                if x in s.C: u=s.rw(f,x,t,s.nm[p],set()); u=s.head(x,u)
                else: u=s.rw(f,None,t,None,set())
                out.append(f.text[last:a]); out.append(u); last=b
            out.append(f.text[last:]); new=''.join(out)
            if new!=f.text: files.add(p); s.out=getattr(s,'out',{}); s.out[p]=new
        if save:
            for p in files:
                f=fs[p]; f.set(s.out[p])
                for a,q in (('Ob',OB),('Lk',LK)):
                    if f'@{a}@' in f.text: b=f.need(q,a); f.set(f.text.replace(f'@{a}@',b))
                f.save()
        return files
if __name__=='__main__':
    reg=lambda d: rel(d[0]) in('Targets/Wasm/Link/proofs/num_reg.bend','Targets/Wasm/Link/proofs/num_order.bend','Targets/Wasm/Link/proofs/num_mem.bend','Targets/Wasm/Link/proofs/num_edit.bend','Targets/Wasm/Link/numbers.bend')
    bad=lambda d: reg(d) or d[0]==LK and d[1]!='Linked' or d[0]==EN and d[1] not in FW or d[0].endswith('Session/Server/impl.bend') or d[0].endswith('Session/Server/spec.bend') and False
    N={x for x in S-F if fs[x[0]].defs[x[1]][0]=='law' or any(bad(d) for d in G[x])}; ch=True
    while ch:
        ch=False
        for x in S-F-N:
            if any(d in N for d in G[x]): N.add(x); ch=True
    C1=S-F-N; c=Conv(C1); print('forwards',len(FW),'pass',len(C1),collections.Counter(''.join(c.order(x)) for x in C1))
    fl=c.run('save' in sys.argv); print(len(fl),'files'); 
    for e in {str(e) for e in c.err}: print(e[-170:])
    json=__import__('json'); json.dump(sorted('src/'+rel(p) for p in fl),open('gen_files.json','w'))
    if 'save' not in sys.argv:
        import difflib
        for n in ('ops','picks','moves','turn_lock'):
            p=B.norm(B.ROOT+f'/Incremental/Engine/proofs/{n}.bend')
            if p in fl: print('\n'.join(l[:210] for l in list(difflib.unified_diff(fs[p].text.split('\n'),c.out[p].split('\n'),n=0,lineterm=''))[:30]))
