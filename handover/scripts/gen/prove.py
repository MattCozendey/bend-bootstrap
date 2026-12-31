import itertools, z3
from dsl import *
SORT={'v':'W','one':'W','two':'W','out':'W'}
def sort(t): return 'W' if t in WHO or t in('v','w','w2','w0','w1','v2') else 'U'
CLS={n:f for n,_,f in CL}
def sub(f,m,st=None):
    if f[0]=='a': return ('a',f[1])+tuple(m.get(x,x) for x in f[2:]) if st is None else ('s',st,f[1])+tuple(m.get(x,x) for x in f[2:])
    if f[0] in('t','s'): return f
    return (f[0],)+tuple(sub(z,m,st) for z in f[1:])
def tag(f,st):  # give each atom its state; E and W and M have none
    if f[0]=='a': return ('s',st if f[1] not in STATIC else '',)+f[1:]
    if f[0] in('t','s'): return f
    return (f[0],)+tuple(tag(z,st) for z in f[1:])
STATIC={'E','W','M','Nd','Kd','It','Vl','Lw','Of0'}
def vars_(f,out=None):
    out=[] if out is None else out
    if f[0]=='a':
        for z in f[2:]:
            if z not in WHO and z not in out: out.append(z)
    elif f[0] not in('t','s'):
        for z in f[1:]: vars_(z,out)
    return out
def ats(f,out):
    if f[0]=='s':
        if f not in out: out.append(f)
    elif f[0]!='t':
        for z in f[1:]: ats(z,out)
    return out
def z(f,env):
    k=f[0]
    if k=='s':
        n='|'.join(f[1:]); return env.setdefault(f,z3.Bool(n))
    if k=='t': return z3.BoolVal(True)
    s=[z(x,env) for x in f[1:]]
    return {'not':lambda:z3.Not(s[0]),'and':lambda:z3.And(*s),'or':lambda:z3.Or(*s),'so':lambda:z3.Implies(*s),'same':lambda:s[0]==s[1],'if':lambda:z3.If(*s)}[k]()
OF=['O','F','T','U','Ui','R','Ri','N','A','S','Z','G','Sp','Nr0','An','Av','K','Pt','Aw']
# laws of the atoms of one state: name -> formula over c, k, r, v, w
AX={}
for n in OF:
    ar={'F':'v','T':'k','U':'k','R':'k','N':'v','A':'v','S':'v','Av':'k','K':'k','Pt':'k','Aw':'k'}.get(n)
    AX['has.'+n]=so(a(n,'c',*([ar] if ar else [])),a('P','c'))
for n in ['F']: AX['one.'+n]=so(an(a(n,'c','v'),a(n,'c','w')),a('W','v','w'))
for n in ['T','U','R','K','Av']: AX['one.'+n]=so(an(a(n,'c','k'),a(n,'c','r')),a('E','k','r'))
for x,y in itertools.combinations(['N','A','S'],2): AX['ex.%s.%s'%(x,y)]=so(a(x,'c','v'),no(a(y,'c','w')))
for x in 'NAS': AX['one.'+x]=so(an(a(x,'c','v'),a(x,'c','w')),a('W','v','w')); AX['z.'+x]=so(a(x,'c','v'),no(a('Z','c')))
AX['g.N']=so(a('N','c','v'),a('G','c'));AX['g.A']=so(a('A','c','v'),a('G','c'));AX['g.S']=so(a('S','c','v'),an(no(a('G','c')),a('Sp','c')))
AX['g.sp']=so(a('Sp','c'),no(a('G','c'))); AX['g.z']=so(a('P','c'),orr(a('Z','c'),a('G','c'),a('Sp','c')))
AX['near']=so(a('Nr0','c'),a('G','c'))
AX['z.G']=so(a('G','c'),no(a('Z','c'))); AX['z.Sp']=so(a('Sp','c'),no(a('Z','c')))
AX['sp.all']=so(a('Sp','c'),orr(a('S','c','one'),a('S','c','two'),a('S','c','out')))
AX['g.all']=so(a('G','c'),orr(a('N','c','one'),a('N','c','two'),a('N','c','out'),a('A','c','one'),a('A','c','two'),a('A','c','out')))
AX['f.all']=so(a('P','c'),orr(a('F','c','one'),a('F','c','two'),a('F','c','out')))
AX['u.is']=so(a('U','c','k'),a('Ui','c'));AX['r.is']=so(a('R','c','k'),a('Ri','c'))
AX['an']=so(a('Av','c','k'),no(a('An','c')))
AX['tk']=so(an(a('Tk','v','c','k'),a('Tk','v','c','r')),a('E','k','r'))
EQ={'refl':a('E','c','c'),'sym':so(a('E','c','k'),a('E','k','c')),'trans':so(an(a('E','c','k'),a('E','k','r')),a('E','c','r')),
 'w.refl':a('W','v','v'),'w.sym':so(a('W','v','w'),a('W','w','v')),'w.trans':so(an(a('W','v','w'),a('W','w','w2')),a('W','v','w2')),
 'w.all':orr(a('W','v','one'),a('W','v','two'),a('W','v','out'))}
for x,y in [('one','two'),('one','out'),('two','out')]:
    EQ['w.%s.%s'%(x,y)]=no(a('W',x,y)); EQ['w.%s.%s'%(y,x)]=no(a('W',y,x))
def insts(f,terms):
    vs=vars_(f)
    for t in itertools.product(*[[q for q in terms if sort(q)==sort(x)] for x in vs]): yield dict(zip(vs,t))
class Op:
    def __init__(s,name,upd,pre,xupd=None,consts=('e',)): s.consts=consts;s.name=name;s.upd=upd;s.pre=pre;s.xupd=xupd or {}
def new(op,name,args):
    g=op.upd.get(name) or op.xupd.get(name)
    return g(*args) if g else ('a',name)+args
def goal_facts(op,goalatoms):
    # the facts on the new state that the goal speaks about
    out=[]
    for s in goalatoms:
        if s[1]=='1':
            out.append((('op',s[2],s[3:]),same(s,tag(new(op,s[2],s[3:]),'0'))))
    return out
def attempt(op,cl,extra=(),timeout=20000,tr=True):
    consts=op.consts; goal=tag(CLS[cl],'1'); ga=ats(goal,[])
    terms=[]
    for t in vars_(CLS[cl])+list(consts)+['one','two','out']+list(extra):
        if t not in terms: terms.append(t)
    facts=goal_facts(op,ga)
    for i,p in enumerate(op.pre): 
        for m in insts(p,terms) if any(x not in consts for x in vars_(p)) else [{}]: facts.append((('pre',i,tuple(sorted(m.items()))),tag(sub(p,m),'0')))
    for n,f in CLS.items():
        for m in insts(f,terms): facts.append((('old',n,tuple(m.items())),tag(sub(f,m),'0')))
    for n,f in AX.items():
        for m in insts(f,terms): facts.append((('ax',n,tuple(m.items())),tag(sub(f,m),'0')))
    for n,f in EQ.items():
        for m in insts(f,terms): facts.append((('eq',n,tuple(m.items())),tag(sub(f,m),'')))
    env={}
    for _,f in facts: 
        pass
    al=[]
    for _,f in facts: ats(f,al)
    alset=set(al)
    # congruence: E(x,y) -> (A(..x..) <-> A(..y..)), one place at a time
    Us=[t for t in terms if sort(t)=='U']; Ws=[t for t in terms if sort(t)=='W']
    for x in list(alset):
        if x[2] in('E','W'): continue
        for i in range(3,len(x)):
            for y in (Us if sort(x[i])=='U' else Ws):
                if y==x[i]: continue
                x2=x[:i]+(y,)+x[i+1:]
                if x2 in alset: 
                    facts.append((('cong',x,i,y),so(('s','','E' if sort(y)=='U' else 'W',x[i],y),same(x,x2))))
    s=z3.Solver(); s.set('timeout',timeout); s.set('unsat_core',True); s.set('core.minimize',True)
    ps={}
    for i,(w,f) in enumerate(facts):
        p=z3.Bool('p!%d'%i); ps[p.decl().name()]=i; s.add(z3.Implies(p,z(f,env)))
    s.add(z3.Not(z(goal,env)))
    r=s.check(*[z3.Bool(n) for n in ps])
    if r==z3.sat:
        m=s.model(); return False,[(x[1:]) for x in env if z3.is_true(m.eval(env[x]))]
    if r!=z3.unsat: return None,'timeout'
    core=[facts[ps[p.decl().name()]] for p in s.unsat_core()]
    # smaller by deletion
    i=0
    while i<len(core):
        t=core[:i]+core[i+1:]; q=z3.Solver(); e={}
        q.add(*[z(f,e) for _,f in t]); q.add(z3.Not(z(goal,e)))
        if q.check()==z3.unsat: core=t
        else: i+=1
    return True,(goal,core)
