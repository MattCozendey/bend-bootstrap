# formulas over texts of Bools, and the call of Tt.by that shows one from others
import itertools
def A(s): return ('b',s)
def o(*x):
    r=x[-1]
    for y in reversed(x[:-1]): r=('or',y,r)
    return r
def an(*x):
    r=x[-1]
    for y in reversed(x[:-1]): r=('and',y,r)
    return r
def no(x): return ('not',x)
def so(x,y): return ('so',x,y)
def same(x,y): return ('same',x,y)
def ite(c,x,y): return ('if',c,x,y)
T=('t',); F=('not',T)
def atoms(f,out):
    if f[0]=='b':
        if f[1] not in out: out.append(f[1])
    else:
        for z in f[1:]: atoms(z,out)
    return out
def ev(f,e):
    k=f[0]
    if k=='b': return e[f[1]]
    if k=='t': return True
    v=[ev(z,e) for z in f[1:]]
    return {'or':lambda:v[0] or v[1],'and':lambda:v[0] and v[1],'not':lambda:not v[0],'so':lambda:(not v[0]) or v[1],'same':lambda:v[0]==v[1],'if':lambda:v[1] if v[0] else v[2]}[k]()
def fm(f,ix):
    k=f[0]
    if k=='b': return 'Tt.F.v{%dn}'%ix[f[1]]
    if k=='t': return 'Tt.F.t{}'
    if f==F: return 'Tt.F.not{Tt.F.t{}}'
    return 'Tt.F.%s{%s}'%(k,', '.join(fm(z,ix) for z in f[1:]))
def bend(f):
    k=f[0]
    if k=='b': return f[1]
    if k=='t': return 'True{}'
    if f==F: return 'False{}'
    s=[bend(z) for z in f[1:]]
    return {'not':'Bool.not(%s)','and':'(%s && %s)','or':'(%s || %s)','so':'Tt.so(%s, %s)','same':'Tt.same(%s, %s)','if':'Tt.pick(%s, %s, %s)'}[k]%tuple(s)
def tb(goal,facts):
    at=atoms(goal,[])
    for f,_ in facts: atoms(f,at)
    assert len(at)<=16,len(at)
    for vs in itertools.product((True,False),repeat=len(at)):
        e=dict(zip(at,vs))
        if all(ev(f,e) for f,_ in facts) and not ev(goal,e): raise SystemExit('no tautology: '+str([k for k,v in e.items() if v])+' goal '+bend(goal))
    ix={a:i for i,a in enumerate(at)}
    pf='Unit{}'
    for _,p in reversed(facts): pf='Tuple{%s, %s}'%(p,pf)
    return 'Tt.by(%dn, [%s], %s, [%s], %s, Unit{}, {==})'%(len(at),', '.join(fm(f,ix) for f,_ in facts),fm(goal,ix),', '.join(at),pf)
