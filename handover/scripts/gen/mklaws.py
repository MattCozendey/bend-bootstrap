from ops6 import *
WW=['L.Who.one{}','L.Who.two{}','L.Who.out{}']
o='''# What one call can be
# ====================
#
# A call is from one role, one role runs it, and so on. m: the call with some number.

import Base
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../link.bend as L
import ./inv.bend as I

def num.if(b: Bool, +a: U32, +k: U32, +r: U32, e: {U32.is_eq(a, k) == b : Bool}) -> {Tt.so(b && U32.is_eq(a, r), U32.is_eq(k, r)) == True{} : Bool}:
  match b:
    case True{}:
      %Q.eq.of(a, k, e) : {Tt.so(U32.is_eq(a, r), U32.is_eq(_, r)) == True{} : Bool}
      num.refl(U32.is_eq(a, r))
    case False{}:
      {==}

def num.one(+a: U32, +k: U32, +r: U32) -> {Tt.so(U32.is_eq(a, k) && U32.is_eq(a, r), U32.is_eq(k, r)) == True{} : Bool}:
  num.if(U32.is_eq(a, k), a, k, r, {==})

def tk(m: Maybe<&2, U32>, +k: U32, +r: U32) -> {Tt.so(I.is_at(m, k) && I.is_at(m, r), U32.is_eq(k, r)) == True{} : Bool}:
  match m:
    case Some{+a}:
      num.one(a, k, r)
    case None{}:
      {==}
'''
o=o.replace("def num.if(","def num.refl(a: Bool) -> {Tt.so(a, a) == True{} : Bool}:\n  match a:\n    case True{}:\n      {==}\n    case False{}:\n      {==}\n\ndef num.if(",1)
def t(f):
    if f[0]=='a':
        if f[1]=='P': return 'Maybe.is_some(&2, L.Call, m)'
        if f[1]=='E': return f'U32.is_eq({f[2]}, {f[3]})'
        ar=[WHO.get(x,x) for x in f[2:]]
        if f[1]=='W': return 'L.Who.is_same(%s, %s)'%tuple(ar)
        return f"I.there(L.Call, m, {QC[f[1]].format(*ar[1:])})"
    if f[0]=='t': return 'True{}'
    s=[t(z) for z in f[1:]]
    return {'not':'Bool.not(%s)','and':'(%s && %s)','or':'(%s || %s)','so':'Tt.so(%s, %s)','same':'Tt.same(%s, %s)','if':'Tt.pick(%s, %s, %s)'}[f[0]]%tuple(s)
RUNS=['L.Runs.none{}']+[f'L.Runs.{k}{{{w}}}' for k in('new','at','stop') for w in WW]
def pat(**k): return 'Some{L.Call{'+', '.join(k.get(q,'_') for q in ('node','frm','tk','under','root','op','runs','ans','parts','away'))+'}}'
for n,f in AX.items():
    if n=='tk': continue
    vs=[q for q in ('k','r','v','w') if q in vars_(f)]
    ps=''.join(', '+('+' if q in 'krvw' else '')+q+': '+('L.Who' if q in 'vw' else 'U32') for q in vs)
    o+=f"\ndef {n}(m: Maybe<&2, L.Call>{ps}) -> {{{t(f)} == True{{}} : Bool}}:\n"
    ws=[q for q in vs if q in 'vw']; nm=[a_ for a_ in vars_(f)]
    ns={x[2] if x[0]=='s' else x[1] for x in atoms(f)}
    cs=[]
    if n.startswith('has.'):
        at_=n[4:]; q=QC[at_].format(*[x for x in vs]).split('=> ',1)[1]
        o+=f"  match m:\n    case Some{{x}}:\n      has.so({q})\n    case None{{}}:\n      {{==}}\n"; continue
    if n in('one.T','one.K'): o+=f"  match m:\n    case {pat(tk='+a') if n=='one.T' else pat(node='+a')}:\n      num.one(a, k, r)\n    case None{{}}:\n      {{==}}\n"; continue
    if n in('one.U','one.R'):
        z='under' if n=='one.U' else 'root'
        o+=f"  match m:\n    case {pat(**{z:'a'})}:\n      tk(a, k, r)\n    case None{{}}:\n      {{==}}\n"; continue
    if n=='one.Av': o+=f"  match m:\n    case {pat(ans='L.Answer.value{+a}')}:\n      num.one(a, k, r)\n"+''.join(f"    case {pat(ans=z)}:\n      {{==}}\n" for z in('L.Answer.none{}','L.Answer.local{}'))+"    case None{}:\n      {==}\n"; continue
    if n=='an': o+=f"  match m:\n    case {pat(ans='L.Answer.value{_}')}:\n      has.so(U32.is_eq(a, k))\n".replace('value{_}','value{a}')+''.join(f"    case {pat(ans=z)}:\n      {{==}}\n" for z in('L.Answer.none{}','L.Answer.local{}'))+"    case None{}:\n      {==}\n"; continue
    if n in('u.is','r.is'):
        z='under' if n=='u.is' else 'root'
        o+=f"  match m:\n    case {pat(**{z:'Some{a}'})}:\n      has.so(U32.is_eq(a, k))\n    case {pat(**{z:'None{}'})}:\n      {{==}}\n    case None{{}}:\n      {{==}}\n"; continue
    first=[('frm',WW)] if ns&{'F'} else [('runs',RUNS)]
    o+=f"  match {' '.join(['m']+ws)}:\n"
    for z in first[0][1]:
        for c in itertools.product(WW,repeat=len(ws)): o+=f"    case {' '.join([pat(**{first[0][0]:z})]+list(c))}:\n      {{==}}\n"
    for c in itertools.product(WW,repeat=len(ws)): o+=f"    case {' '.join(['None{}']+list(c))}:\n      {{==}}\n"
o=o.replace("def tk(","def has.so(a: Bool) -> {Tt.so(a, True{}) == True{} : Bool}:\n  match a:\n    case True{}:\n      {==}\n    case False{}:\n      {==}\n\ndef tk(",1)
open('WORKTREE/src/Targets/Pair/proofs/link/laws.bend','w').write(o)
print(len(o))
