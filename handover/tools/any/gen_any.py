import re,os,sys
exec(open('handover/tools/any/show.py').read())
OUT='src/Targets/shared/roles/proofs/any'; REL='../../../../../'
B=lambda f:os.path.basename(f)
SP='src/Compiler/Select/proofs/'
HAND={(SP+'sim_spec.bend',n) for n in ('head','tail','cons','box','min','split','norm')}|{(SP+'tree_spec.bend',n) for n in ('size','look','write','near','near_none','near_put','near_put_none')}|\
     {(SP+'sim_funs.bend',n) for f,n in bad if f.endswith('sim_funs.bend')}|{(SP+'sim_memory.bend','jump.memory')}
SKIP={(SP+'sim_spec.bend','Fix.fs'),(SP+'find.bend','Prog.funs')}
# reached from the bodies, with the hand made ones as leaves
def reach():
    st=[(SP+'sim_block.bend','plain.body'),(SP+'sim_block.bend','fast.body')]+ENDS; s=set()
    while st:
        k=st.pop()
        if k in s or k in SKIP: continue
        s.add(k)
        if k in HAND:
            # only its type
            continue
        st+=[d for d in dep[k] if d in bad]
    return s
use=reach()
use|={(SP+'sim_spec.bend',n) for n in('Helper.run','Ends','Ends.call','Is.call')}
use|={(SP+'sim_round.bend',n) for n in('Round','Round.next','Round.pass')}
# those that need the agreement
ag=set(k for k in use if k in HAND); ch=True
while ch:
    ch=False
    for k in use:
        if k not in ag and dep[k]&ag: ag.add(k); ch=True
def binders(t):
    o=set()
    o|=set(re.findall(r'[(,\[{]\s*[+\-~]?([a-z]\w*)\s*:',t)); o|=set(re.findall(r'(?m)^\s*[+\-]?([a-z]\w*)\s*=\s',t)); o|=set(re.findall(r'[+\-]?\b([a-z]\w*)\s*=>',t))
    for m in re.findall(r'(?m)^\s*case (.*):$',t): o|=set(re.findall(r'(?<![\w.])([a-z]\w*)(?![\w.{(])',m))
    for m in re.findall(r'(?m)^\s*\(([^()]*(?:\([^()]*\))*[^()]*)\)\s*=\s',t): o|=set(re.findall(r'[a-z]\w*',m))
    return o
warn=[]
def close(t,i): # index after the paren that closes the one at i
    d=0
    while True:
        if t[i]=='(': d+=1
        if t[i]==')':
            d-=1
            if d==0: return i+1
        i+=1
def conv(f,n,t):
    imp,d=defs[f]; loc=binders(t); out=[]; i=0; used=set()
    for w in loc:
        if (f,w) in bad or w in d: warn.append((B(f),n,w))
    pat=re.compile(r'(?<![\w.])([A-Za-z_]\w*(?:\.\w+)*)')
    head=True
    while True:
        m=pat.search(t,i)
        if not m: out.append(t[i:]); break
        out.append(t[i:m.start()]); w=m[1]; e=m.end(); h=w.split('.')[0]
        k=None
        if t[:m.start()].endswith(('def ','law ')) and w==n and m.start()<6: k=None; out.append(w); i=e; continue
        if w in d and not (w in loc): k=(f,w); pre=''
        elif h in imp and '.' in w and w.split('.',1)[1] in defs[imp[h]][1]: k=(imp[h],w.split('.',1)[1]); pre=h
        if k is None: out.append(w); i=e; continue
        if k in SKIP:
            assert t[e]=='(',(n,w); out.append('gs'); i=close(t,e); continue
        if k in use:
            if k[0]!=f: used.add((h,k[0]))
            q=(w if k[0]==f else h+'9.'+w.split('.',1)[1])
            a='gs, ag' if k in ag else 'gs'
            if t[e]=='(':
                z=t[e+1:].lstrip().startswith(')'); out.append(q+'('+a+('' if z else ', ')); i=e+1; continue
            warn.append(('BARE',B(f),n,w)); out.append(q); i=e; continue
        if k in bad: raise Exception((n,w,'bad but not used'))
        if k[0]==f: out.append('Own9.'+w); used.add('own')
        else: out.append(w)
        i=e
    s=''.join(out)
    a='+gs: Cl.Funs(), +ag: Hv.Fine(gs)' if (f,n) in ag else '+gs: Cl.Funs()'
    s=re.sub(r'^def '+re.escape(n)+r'\((\)?)',lambda m:'def '+n+'('+a+(')' if m[1] else ', '),s,1)
    return s,used
files={}
order=lambda f:list(defs[f][1])
def main():
    os.makedirs(OUT,exist_ok=True); tot=0
    for f in sorted({k[0] for k in use}):
        ns=[n for n in order(f) if (f,n) in use]
        body=[];us=set()
        for n in ns:
            if (f,n) in HAND: continue
            t=re.sub(r'(?m)[ \t]*#.*$','',defs[f][1][n]); t=re.sub(r'\n\s*\n+','\n',t).rstrip()+'\n'
            assert t.startswith('def '),(f,n,t[:50])
            s,u=conv(f,n,t); body.append(s); us|=u
        yield f,ns,body,us
if __name__=='__main__':
    for f,ns,body,us in main(): print(B(f),len(ns),sum(b.count('\n') for b in body),us)
    print(len(use),len(ag)); print(sorted(set(warn)))
    print([k for k in use if k in HAND])

H=[1,2,3,18,19,20,40,41]+list(range(69,92))+[96,99,100,102]+list(range(104,111))
def nat(k): return f'{k}n'
def fine():
    prf='Unit{}'
    for _ in H: prf='(({==}, {==}), '+prf+')'
    return '''# The functions of the runtime that the blocks of a program use
# ===========================================================
#
# A role has other functions than the program it comes from. What the proofs of Select say of a block holds in each list of
# functions that has these.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as An
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as Aw
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Wasm/tuning.bend as Tw
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../closed.bend as Cl

# the numbers of the helpers: labels, pairs, lists and flat arrays. None starts a collection
def Us() -> Cl.Us():
  ['''+', '.join(map(nat,H))+''']

# a list that has them
def Some.funs() -> Cl.Funs():
  Rt.Runtime.funs.of(Tw.layout())

def Same(+gs: Cl.Funs()) -> Data:
  Cl.Agree(Us(), Us(), Some.funs(), gs)

# The end with no memory jumps to Rt.output with the empty list. c: what this does with a list that has a byte; d: with
# another one. The main of a pair looks first whether the status is that of a request
def Tail(+d: Nt.Ins) -> Data:
  Gc.Alt({d == Do.Last.code() : Nt.Ins},
    Hp.Ex(Nt.Ins, q => {d == Rt.If.ctor(Pg.Program.name.nil(), 0n, Rt.L(4n), Rt.Eq(Rt.L(3n), Rt.W(Nt.Status.more()), q, Dz.Nil.code()), Sl.Ins.stuck()) : Nt.Ins}))

def Read(+c: Nt.Ins, +d: Nt.Ins) -> Nt.Ins:
  Rt.If.ctor(Pg.Program.name.con(), 2n, Rt.L(4n), c, d)

def Output(+gs: Cl.Funs()) -> Data:
  Hp.Ex(Nt.Ins, c => Hp.Ex(Nt.Ins, d => Gc.And({Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.output()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.output()}, 4n, Rt.Ctor(Rt.L(0n), Read(c, d))}} : Maybe<&2, Nt.Fun>}, Tail(d))))

def Fine(+gs: Cl.Funs()) -> Data:
  K.P2(Same(gs), Output(gs))

def same(+gs: Cl.Funs(), ag: Fine(gs)) -> Same(gs):
  (a, _) = ag
  a

def output(+gs: Cl.Funs(), ag: Fine(gs)) -> Output(gs):
  (_, b) = ag
  b

def prog(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Fine(F.Prog.funs(y, st, ps)):
  ('''+prf+''', (Do.Con.code(), (Do.Last.code(), ({==}, Inl{{==}}))))

def fix(x: Ss.Fix) -> Fine(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      prog(y, st, ps)

# FACT: a helper runs in gs as in the program
def helper(+gs: Cl.Funs(), +ag: Fine(gs), +x: Ss.Fix, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +i: Cl.T(Cl.has(Us(), u))) -> {Ss.Helper.run(x, n, u, ws, h) == Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs) : Nt.Res}:
  Equal.trans(Nt.Res, Ss.Helper.run(x, n, u, ws, h), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), Some.funs()), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs),
    Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), Some.funs()), Ss.Helper.run(x, n, u, ws, h), Cl.helper(n, u, Us(), Some.funs(), Ss.Fix.fs(x), same(Ss.Fix.fs(x), fix(x)), ws, Ss.Here.state(h), i)),
    Cl.helper(n, u, Us(), Some.funs(), gs, same(gs, ag), ws, Ss.Here.state(h), i))

# Finding them
# ------------

def At(+gs: Cl.Funs(), +u: Nat) -> Data:
  {Nt.Fun.find(gs, Nt.Fn.rt{u}) == Nt.Fun.find(Some.funs(), Nt.Fn.rt{u}) : Maybe<&2, Nt.Fun>}

def one.at(+u: Nat, +gs: Cl.Funs(), o: Cl.One(u, Us(), Some.funs(), gs)) -> At(gs, u):
  (e, _) = o
  Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(Some.funs(), Nt.Fn.rt{u}), Nt.Fun.find(gs, Nt.Fn.rt{u}), e)

def at(+gs: Cl.Funs(), +ag: Fine(gs), +u: Nat, i: Cl.T(Cl.has(Us(), u))) -> At(gs, u):
  one.at(u, gs, Cl.agree.at(Us(), u, Us(), Some.funs(), gs, same(gs, ag), i))
'''
IMP=lambda p,a: f'import {os.path.relpath(p,OUT) if os.path.relpath(p,OUT).startswith(".") else "./"+os.path.relpath(p,OUT)} as {a}\n'
def law(f,n):
    imp,d=defs[f]; t=re.sub(r'(?m)[ \t]*#.*$','',d[n]); ls=[l for l in t.split('\n')[1:] if l.strip()]
    ps=[]; ex=None; i=0
    while ls[i].strip().startswith('for '): ps.append(ls[i].strip()[4:]); i+=1
    if ls[i].strip().startswith('exs '): ex=ls[i].strip()[4:]; i+=1
    con=' '.join(l.strip() for l in ls[i:])
    a=', '.join(re.match(r'[+\-]?([\w]+)\s*:',p)[1] for p in ps)
    m=re.search(r'(?:Ss\.)?Helper\.run\(',con); e=close(con,m.end()-1); call=con[m.start():e]
    u=re.match(r'x, n, (Sl\.Rt\.[\w.]+\((?:Nt\.Special\.of\(k\))?\)), ',con[m.end():])[1]; ws=con[m.end()+len('x, n, '+u+', '):e-len(', h)')]
    typ=f'Sigma<{ex.split(":",1)[1].strip()}, {ex.split(":",1)[0].strip()} => {con}>' if ex else con
    s,us=conv(f,n,f'def {n}({", ".join(ps)}) -> {typ}:\n')
    head,ty=s[:s.index(') -> ')],s[s.index(') -> ')+5:-2]
    q=re.search(r'(?:Ss9\.)?Helper\.run\(gs, x, n, ',ty); new=ty[q.start():close(ty,ty.index('(',q.start()))]; ws=new[new.index(u)+len(u)+2:-len(', h)')]
    pr=f'  %Hv.helper(gs, ag, x, n, {u}, {ws}, h, {"box.in(Nt.Special.of(k), boxed)" if n=="box" else "{==}"}) : {ty.replace(new,"_")}\n  Own9.{n}({a})\n'
    return s+pr,us|{'own'}
BOX="""def box.in(s: Nt.Special, h: Own9.T(Own9.Box.is(s))) -> Cl.T(Cl.has(Hv.Us(), Sl.Rt.box(s))):
  match s:
    case Nt.Special.zero{}:
      K.ff(Cl.T(Cl.has(Hv.Us(), Sl.Rt.box(Nt.Special.zero{}))), h)
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      K.ff(Cl.T(Cl.has(Hv.Us(), Sl.Rt.box(Nt.Special.wnil{}))), h)
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}
    case Nt.Special.none{}:
      K.ff(Cl.T(Cl.has(Hv.Us(), Sl.Rt.box(Nt.Special.none{}))), h)
"""
def CLASH(T):
    i=T.index('def ends.back('); j=T.index('\ndef ',i); d=T[i:j]
    d=d.replace('+gs: List<&2, Fl.Frame>','+js: List<&2, Fl.Frame>').replace('Fl.State{d, w, gs}','Fl.State{d, w, js}').replace('d, w, gs, s, e','d, w, js, s, e')
    return T[:i]+d+T[j:]

MEM='''def jump.memory(+gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix, h: Ss.Here, fine: Ss.Fix.fine(x), live: Ss.Here.live(x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  Mm.end(gs, Hv.output(gs, ag), x, h, fine, live, p, ls)
'''
def funs(n):
    m=re.search(r'\{\+y, _, _, \+st, \+ps\}:\n\s*(.*)$',defs[SP+'sim_funs.bend'][1][n],re.S)[1].strip()
    num={x:re.search(r'Nt\.Fn\.rt\{([^}]*)\}',defs[SP+'sim_funs.bend'][1][x])[1] for f,x in bad if f.endswith('sim_funs.bend') and x.endswith('.at')}
    b=re.sub(r'([\w.]+\.at)\(y, st, ps\)',lambda q:f'Hv.at(gs, ag, {num[q[1]]}, {{==}})',m)
    ty=re.search(r'-> ([\w.]+)\(',defs[SP+'sim_funs.bend'][1][n])[1]
    return f'def {n}(+gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix) -> {ty}(gs):\n  {b}\n'
def write():
    os.makedirs(OUT,exist_ok=True); open(OUT+'/fine.bend','w').write(fine())
    for f,ns,body,us in main():
        b=B(f); out=[]; imp=defs[f][0]; txt=re.search(r'(?s)^.*?(?=^(?:def|law|type) )',open(f).read(),re.M)[0]
        it=iter(body)
        for n in ns:
            if (f,n) not in HAND: out.append(next(it)); continue
            if b=='sim_funs.bend': out.append(funs(n)); continue
            if b=='sim_memory.bend': out.append(MEM); continue
            if n=='box': out.append(BOX)
            s,u=law(f,n); us|=u; out.append(s)
        T='\n'.join(out)
        h='import Base\n'; al=set(re.findall(r'(?<![\w.])([A-Z]\w*)\.',T))
        for a,p in imp.items():
            if a in al: h+=IMP(p,a)
        for x in sorted(u for u in us if u!='own'): h+=IMP(OUT+'/'+B(x[1]),x[0]+'9')
        if 'Own9.' in T: h+=IMP(f,'Own9')
        if 'K' not in imp and 'K.' in T and 'K' in al: h+=IMP('src/Shared/proofs/kit.bend','K')
        h+=IMP(OUT+'/../closed.bend','Cl')
        if 'Hv.' in T: h+=IMP(OUT+'/fine.bend','Hv')
        if 'Mm.' in T: h+=IMP(OUT+'/memory.bend','Mm')
        if b=='walk_fast.bend': T=CLASH(T)
        open(OUT+'/'+b,'w').write(f'# {b} of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script\n\n'+h+'\n'+T)
if __name__=='__main__': write()
