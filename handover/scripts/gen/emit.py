import sys, itertools, re, z3, json, os
from ops6 import *
BASE='WORKTREE/src/Targets/Pair/proofs/link/'
par=lambda t: re.sub(r'\b(one|two|out)\b(?!\{)',lambda m:WHO[m.group(1)],t)
# states: 0..n for links, x contexts are texts too
class Ctx:
    def __init__(s,op): s.op=op
def atxt(op,f):
    """f=('s',st,name,args) -> bend text"""
    st,n,args=f[1],f[2],[WHO.get(x,x) for x in f[3:]]
    if n in op.ctx: return op.ctx[n].format(*args)
    kind,t=ATOMS[n]; i=0 if st=='' else int(st)
    m={'l':op.T(i),'d':'d','g':'g','x':op.X(i)}
    return t.format(*[m[q] for q in kind]+args)
def btxt(op,f):
    if f[0]=='s': return atxt(op,f)
    if f[0]=='t': return 'True{}'
    s=[btxt(op,z) for z in f[1:]]
    return {'not':'Bool.not(%s)','and':'(%s && %s)','or':'(%s || %s)','so':'Tt.so(%s, %s)','same':'Tt.same(%s, %s)','if':'Tt.pick(%s, %s, %s)'}[f[0]]%tuple(s)
LAM16=''.join(f'z{i} => ' for i in range(1,17))+'{==}'
LAM10=''.join(f'z{i} => ' for i in range(1,11))+'{==}'
LAM14=''.join(f'z{i} => ' for i in range(1,15))+'{==}'
def lam(k): return ' => '.join(k)+' => {==}'
class Stage:
    changed={}
    def eq(s,op,i,n,args):
        """formula of atom n args at stage i, over stage i-1, and the proof term of the equality"""
        A=lambda n,*x:('s',str(i-1) if n not in op.ctx and n not in STATIC else '',n)+x
        if n in s.changed:
            f,t=s.changed[n](A,*args); return f,t
        f=A(n,*args); T,U=op.T(i),op.T(i-1); wa=[WHO.get(x,x) for x in args]
        if n in('M',): return f,s.main(op,i)
        if n=='Nd': return f,f"At.node.eq({U}, {T}, {wa[0]}, {s.shapes(op,i)})"
        if n=='Kd': return f,f"At.kid.eq({U}, {T}, {wa[0]}, {wa[1]}, {s.shapes(op,i)})"
        if n=='P': return f,f"At.has.any({U}, {T}, {wa[0]}, {s.call(op,i,wa[0],'x => True{}')})"
        if n in QC: return f,s.call(op,i,wa[0],'x => '+QC[n].split('=> ',1)[1].format(*wa[1:]) if n!='Xr' else QC[n].replace('rs',op.rs))
        if n in QS: return f,s.side(op,i,n,wa[0],QS[n].format(*wa[1:]))
        raise Exception(n)
class Put(Stage):
    def __init__(s,X,Y,h,changed): s.XX=X;s.Y=Y;s.h=h;s.changed=changed
    def text(s,p): return f"L.Link.put({p}, e, {s.Y})"
    def main(s,op,i): return f"At.put.main({op.T(i-1)}, e, {s.Y})"
    def shapes(s,op,i): return f"At.put.shapes({op.T(i-1)}, e, {s.Y})"
    def call(s,op,i,c,q): return f"At.of.keep({op.T(i-1)}, e, {s.XX}, {s.Y}, {c}, {q}, {s.h}, {{==}})"
    def side(s,op,i,n,v,q): return f"At.side.eq(Bool, L.Link.side({op.T(i)}, {v}), L.Link.side({op.T(i-1)}, {v}), {q}, At.put.side({op.T(i-1)}, e, {s.Y}, {v}))"
def putnew(op,i,n,val):
    # A' = pick(E(e,j), val, A)
    def f(A,j,*r):
        w=[WHO.get(x,x) for x in r]; st=op.stages[i-1]
        return ite(('s','','E',e,j),val(A,*r),A(n,j,*r)), f"At.of.put({op.T(i-1)}, e, {st.Y}, {j}, {QC[n].format(*w)})"
    return f
class Set(Stage):
    def __init__(s,w,f,changed,keep=None): s.w=w;s.f=f;s.changed=changed;s.kp=keep
    def new(s,p): return s.f(f"L.Link.side({p}, {s.w})")
    def text(s,p): return f"L.Link.set({p}, {s.w}, {s.new(p)})"
    def main(s,op,i): return f"At.set.main({op.T(i-1)}, {s.w}, {s.new(op.T(i-1))})"
    def shapes(s,op,i): return f"At.set.shapes({op.T(i-1)}, {s.w}, {s.new(op.T(i-1))})"
    def call(s,op,i,c,q): return f"At.of.to({op.T(i-1)}, {op.T(i)}, {c}, {q}, At.set.calls({op.T(i-1)}, {s.w}, {s.new(op.T(i-1))}))"
    def side(s,op,i,n,v,q):
        p=op.T(i-1); sd=f"L.Link.side({p}, {s.w})"
        k=s.kp(sd,q) if s.kp else f"At.any.side(Bool, {sd}, s => {s.f('s')}, {q}, {LAM14})"
        return f"At.set.keep({p}, {s.w}, {s.new(p)}, {v}, {q}, {k})"
class Push(Stage):
    def __init__(s,w,first,what,c,changed): s.w=w;s.first=first;s.what=what;s.c=c;s.changed=changed
    def ar(s,p): return f"{p}, {s.w}, {s.first(p)}, {s.what}, {s.c}"
    def text(s,p): return f"L.Link.push({s.ar(p)})"
    def main(s,op,i): return f"At.push.main({s.ar(op.T(i-1))})"
    def shapes(s,op,i): return f"At.push.shapes({s.ar(op.T(i-1))})"
    def call(s,op,i,c,q): return f"At.of.to({op.T(i-1)}, {op.T(i)}, {c}, {q}, At.push.calls({s.ar(op.T(i-1))}))"
    def side(s,op,i,n,v,q):
        p=op.T(i-1); sd=f"L.Link.side({p}, {s.w})"
        return f"At.push.keep({s.ar(p)}, {v}, {q}, At.push.any({sd}, {s.first(p)}, {s.what}, {s.c}, {q}, {LAM16}))"
class Step(Stage):
    # a change by a def with its own lemmas: Ed.NAME.main, .shapes, .side, .keep. ar: what they all take after the link
    def __init__(s,name,ar,text,changed): s.name=name;s.args=ar;s.tx=text;s.changed=changed
    def text(s,p): return s.tx(p)
    def main(s,op,i): return f"Ed.{s.name}.main({op.T(i-1)}, {s.args})"
    def shapes(s,op,i): return f"Ed.{s.name}.shapes({op.T(i-1)}, {s.args})"
    def call(s,op,i,c,q): return f"Ed.{s.name}.keep({op.T(i-1)}, {s.args}, {c}, {q}, {LAM10})"
    def side(s,op,i,n,v,q): return f"At.side.eq(Bool, L.Link.side({op.T(i)}, {v}), L.Link.side({op.T(i-1)}, {v}), {q}, Ed.{s.name}.side({op.T(i-1)}, {s.args}, {v}))"
class Oper:
    consts=['e','w0']; ctx={}; xt=('x','x'); xch={}; rs='rs'; xfree=()
    def __init__(s,name,params,hyps,stages,at,pre,**k):
        s.name=name;s.params=params;s.hyps=hyps;s.stages=stages;s.at=at;s.pre=pre;s.__dict__.update(k)
        s.n=len(stages)
        for st in stages: 
            if hasattr(st,'late'): st.changed=st.late(s)
    def T(s,i):
        return 'l' if i==0 or s.n==0 else f"{s.name}.s{i}({s.sargs})"
    def defs(s):
        o=''
        for i in range(1,s.n+1): o+=f"\ndef {s.name}.s{i}({s.sparams}) -> L.Link:\n  {s.stages[i-1].text(s.T(i-1))}\n"
        return o
    def X(s,i): return s.xt[1] if i==s.n and s.n else s.xt[0] if s.n else (s.xt[i] if i<2 else s.xt[1])
XX=['Xs','Xt','Xp','Xo','Xd','Xf','Xa','Xb','Ra','Rs','Rc','Rf']
def last(op): return str(max(op.n,1))
def lift(op,f):
    """facts of an atom that is not of state 0"""
    st,n,args=f[1],f[2],f[3:]
    if n in XX or n=='Xr':
        if n in op.xfree: return []
        r=op.xch.get(n)
        A=lambda n,*x:('s','0' if n not in op.ctx and n not in STATIC else '',n)+x
        if r: g,t=r(A,*args); return [(('T',f"At.eqs({atxt(op,f)}, {btxt(op,g)}, {t})"),same(f,g))]
        g=A(n,*args)
        if n!='Xr' or op.n==0: return [(('T',f"At.eqs({atxt(op,f)}, {atxt(op,g)}, {{==}})"),same(f,g))]
    if op.n==0:
        g=('s','0')+f[2:]; return [(('T',f"At.eqs({atxt(op,f)}, {atxt(op,g)}, {{==}})"),same(f,g))]
    # go down while nothing changes
    i=int(st); ts=[]; cur=f
    while i>0:
        g,t=op.stages[i-1].eq(op,i,n,args); ts.append((cur,g,t)); 
        i-=1
        if n in op.stages[i].changed: break
        cur=g
    end=ts[-1][1]
    term=ts[-1][2]
    for (a_,b_,t) in reversed(ts[:-1]): term=f"Equal.trans(Bool, {atxt(op,a_)}, {atxt(op,b_)}, {btxt(op,end)}, {t}, {term})"
    return [(('T',f"At.eqs({atxt(op,f)}, {btxt(op,end)}, {term})"),same(f,end))]
def isT(f): return f[0]=='s' and f[1] not in('','0')
def tagop(op,f,st):
    if f[0]=='a': return ('s','' if f[1] in STATIC or f[1] in op.ctx else st)+f[1:]
    if f[0] in('t','s'): return f
    return (f[0],)+tuple(tagop(op,z,st) for z in f[1:])
def uterm(x): return WHO.get(x,x)
AXV={}
def run(op,cl,timeout=60000,goalf=None):
    goalf=goalf or CLS[cl]; goal=tagop(op,goalf,last(op)); terms=[]
    for t in vars_(goalf)+op.consts+['one','two','out']:
        if t not in terms: terms.append(t)
    facts=[]; seen=set(); todo=ats(goal,[])
    while todo:
        a_=todo.pop()
        if a_ in seen: continue
        seen.add(a_)
        if isT(a_):
            for w,f in lift(op,a_): facts.append((w,f)); todo+=ats(f,[])
    for vs,f,t in op.pre:
        for m in (dict(zip(vs,c)) for c in itertools.product(*[[q for q in terms if sort(q)==sort(x)] for x in vs])):
            mm={k:uterm(v) for k,v in m.items()}
            facts.append((('T',re.sub(r'\{(\w+)\}',lambda z:mm.get(z.group(1),z.group(0)),t)),tagop(op,sub(f,m),'0')))
    for n,f in CLS.items():
        for m in insts(f,terms):
            u=lambda q,dflt:uterm(m.get(q,dflt))
            facts.append((('T',f"Ge.{n}(l, d, g, {op.xt[0]}, old, {u('v','one')}, {u('c','0')}, {u('k','0')}, {u('r','0')})"),tagop(op,sub(f,m),'0')))
            facts[-1]=((facts[-1][0]+(n,)),facts[-1][1])
    for n,f in AX.items():
        for m in insts(f,terms): facts.append((('AX',n,m),tagop(op,sub(f,m),'0')))
    for n,(vs,f,t) in EQS.items():
        for c in itertools.product(*[[q for q in terms if sort(q)==sort(x)] for x in vs]):
            m=dict(zip(vs,c)); facts.append((('T',t.format(*[uterm(x) for x in c])),tagop(op,sub(f,m),'')))
    # facts of x that are formulas already
    if op.xold:
        more=[]
        for a_ in {q for _,f in facts for q in ats(f,[])}:
            if a_[1]=='0' and a_[2] in op.xold:
                g=op.xold[a_[2]](lambda n,*x:('s','0' if n not in op.ctx and n not in STATIC else '',n)+x,*a_[3:]); pf='{==}'
                if type(g[0]) is tuple: g,pf=g
                more.append((('T',f"At.eqs({atxt(op,a_)}, {btxt(op,g)}, {pf})"),same(a_,g)))
        facts+=more
    # what is known of the call e
    al={q for _,f in facts for q in ats(f,[])}
    for a_ in sorted(al):
        if a_[1]=='0' and a_[2] in op.at and len(a_)>3 and a_[3]=='e':
            g=op.at[a_[2]](*a_[4:]); g=tagop(op,g,''); al|=set(ats(g,[]))
            q=QC[a_[2]].format(*[uterm(x) for x in a_[4:]])
            facts.append((('T',f"At.eqs({atxt(op,a_)}, {btxt(op,g)}, At.of.at(l, e, {op.xx}, {q}, h))"),same(a_,g)))
    for x in sorted(al):
        if x[2] in('E','W') : continue
        if isT(x): continue
        for i in range(3,len(x)):
            for y in [t for t in terms if sort(t)==sort(x[i])]:
                x2=x[:i]+(y,)+x[i+1:]
                if y!=x[i] and x2 in al:
                    hole=atxt(op,x[:i]+('HOLE',)+x[i+1:]).replace('HOLE','z')
                    nm='cong' if sort(y)=='U' else 'who.cong'
                    facts.append((('T',f"At.{nm}({uterm(x[i])}, {uterm(y)}, +z => {hole})"),so(('s','','E' if sort(y)=='U' else 'W',x[i],y),same(x,x2))))
    env={}; s=z3.Solver(); s.set('timeout',timeout); s.set('core.minimize',True)
    for i,(w,f) in enumerate(facts): s.add(z3.Implies(z3.Bool('p!%d'%i),z(f,env)))
    s.add(z3.Not(z(goal,env)))
    r=s.check(*[z3.Bool('p!%d'%i) for i in range(len(facts))])
    if r!=z3.unsat:
        if r==z3.sat:
            mo=s.model(); return None,[' '.join(x[1:]) for x in env if z3.is_true(mo.eval(env[x]))]
        return None,['timeout']
    core=[facts[int(p.decl().name()[2:])] for p in s.unsat_core()]
    core.sort(key=lambda q:-len(str(q[1])))
    i=0
    while i<len(core):
        t=core[:i]+core[i+1:]; q=z3.Solver(); en={}
        q.add(*[z(f,en) for _,f in t]); q.add(z3.Not(z(goal,en)))
        if q.check()==z3.unsat: core=t
        else: i+=1
    return goal,core
# --- order of the Bools: greedy by simulated cost
def ev3(f,m):
    k=f[0]
    if k=='s': return m.get(f)
    if k=='t': return True
    v=[ev3(x,m) for x in f[1:]]
    if k=='not': return None if v[0] is None else not v[0]
    if k=='and': return False if False in v else (None if None in v else True)
    if k=='or': return True if True in v else (None if None in v else False)
    if k=='so': return True if v[0] is False or v[1] is True else (None if None in v else False)
    if k=='same': return None if None in v else v[0]==v[1]
    if k=='if': 
        if v[0] is None: return v[1] if v[1] is not None and v[1]==v[2] else None
        return v[1] if v[0] else v[2]
def cost(order,fs,goal,cap):
    n=0; st=[(0,{})]
    while st:
        i,m=st.pop(); n+=1
        if n>cap: return n
        if any(ev3(f,m) is False for f in fs) or ev3(goal,m) is True: continue
        for b in (True,False): q=dict(m); q[order[i]]=b; st.append((i+1,q))
    return n
def order(fs,goal):
    al=[]
    for f in [goal]+fs: ats(f,al)
    al=list(dict.fromkeys(al)); out=[]; live=[{}]
    # pick the Bool that leaves the fewest open cases
    while live and len(out)<len(al):
        best=None
        for a_ in al:
            if a_ in out: continue
            nx=[]
            for m in live:
                for b in(True,False):
                    q=dict(m); q[a_]=b
                    if any(ev3(f,q) is False for f in fs) or ev3(goal,q) is True: continue
                    nx.append(q)
                if best is not None and len(nx)>len(best[1]): break
            un=sum(1 for f in fs+[goal] if a_ in ats(f,[]))
            key=(len(nx),-un)
            if best is None or key<best[2]: best=(a_,nx,key)
        out.append(best[0]); live=best[1]
    if live: raise Exception('no proof')
    return out+[a_ for a_ in al if a_ not in out]
def ftxt(f,ix):
    k=f[0]
    if k=='s': return f"Tt.F.v{{{ix[f]}n}}"
    if k=='t': return "Tt.F.t{}"
    nm={'not':'not','and':'and','or':'or','so':'so','same':'same','if':'if'}[k]
    return f"Tt.F.{nm}{{{', '.join(ftxt(x,ix) for x in f[1:])}}}"
def proof(op,cl,goal,core,used,ty=None):
    fs=[f for _,f in core]; o=order(fs,goal); ix={a_:i for i,a_ in enumerate(o)}
    ts=[]
    for w,f in core:
        if w[0]=='AX': used[w[1]]=1; ts.append(axterm(op,w[1],w[2]))
        else: ts.append(w[1])
    tup='Unit{}'
    for t in reversed(ts): tup=f"Tuple{{{t}, {tup}}}"
    bs=', '.join(atxt(op,a_) for a_ in o)
    ty=ty or f"I.is.{cl}({op.T(op.n)}, d, g, {op.xt[1]}, v, c, k, r)"
    head=f"def {op.name}.{cl}({op.params}, +v: L.Who, +c: U32, +k: U32, +r: U32) -> {{{ty} == True{{}} : Bool}}:\n"
    return head+f"  Tt.by({len(o)}n, [{', '.join(ftxt(f,ix) for f in fs)}], {ftxt(goal,ix)}, [{bs}],\n    {tup}, Unit{{}}, {{==}})\n",len(o),len(fs)
def axterm(op,n,m):
    vs=[q for q in ('k','r','v','w') if q in vars_(AX[n])]
    cl='l' 
    if n=='tk': return f"La.tk(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, {uterm(m['v'])})), {uterm(m['c'])}), {uterm(m['k'])}, {uterm(m['r'])})"
    return f"La.{n}(I.call(l, {uterm(m['c'])})"+''.join(', '+uterm(m[q]) for q in vs)+')'
EQS={'refl':(['c'],a('E','c','c'),'At.eq.refl({0})'),'sym':(['c','k'],so(a('E','c','k'),a('E','k','c')),'At.eq.sym({0}, {1})'),
'trans':(['c','k','r'],so(an(a('E','c','k'),a('E','k','r')),a('E','c','r')),'At.eq.trans({0}, {1}, {2})'),
'w.refl':(['v'],a('W','v','v'),'At.who.refl({0})'),'w.sym':(['v','w'],so(a('W','v','w'),a('W','w','v')),'At.who.sym({0}, {1})'),
'w.trans':(['v','w','w2'],so(an(a('W','v','w'),a('W','w','w2')),a('W','v','w2')),'At.who.trans({0}, {1}, {2})'),
'w.all':(['v'],orr(a('W','v','one'),a('W','v','two'),a('W','v','out')),'At.who.all({0})')}
for x,y in itertools.permutations(['one','two','out'],2): EQS[f'w.{x}.{y}']=([],no(a('W',x,y)),'{{==}}')
STATIC.clear(); STATIC.update({'E','W','It','Vl','Lw'})
