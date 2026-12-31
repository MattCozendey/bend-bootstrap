#!/usr/bin/env python3
# Late: src/Targets/Spirv/Machine/proofs/late.bend
P='WORKTREE/src/Targets/Spirv/Machine/proofs/'
S='{R.State{%s, %s} : R.State}'
out=[]
w=out.append
w('''import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Ub
import ./operand.bend as O
import ./wait.bend as Wt
import ./areas_then.bend as T
import ./late_text.bend as X

# Late is a computation, up to its questions for the 8 entries
# ==============================================================

def Ask(+i: U32) -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.KF()), G.K(8)), Ma.And(Ma.Lt(G.K(i), G.V(G.Fc())), Ma.And(Ma.Eq(G.M(G.Entry(i, 1)), G.K(2)), G.Entry.done(G.K(i)))))

def Yes(+i: U32) -> Sh.Code:
  Ma.Let(G.KF(), G.K(i), Ma.End())

def Loop(n: Nat, +i: U32) -> Sh.Code:
  G.Each(~(i => G.When(Ask(i), Yes(i))), n, i)

def Drop.last() -> Sh.Code:
  G.When(G.V(G.Phase()), G.Drop(Ma.Sub(G.V(G.Ent()), G.K(1))))

def Popped() -> Sh.Code:
  Ma.Let(G.Ent(), Ma.Sub(G.V(G.Ent()), G.K(1)), G.Tops())

def Goes.on() -> Sh.Code:
  Ma.Let(G.Ent(), Ma.Add(G.V(G.KF()), G.K(1)), Ma.Let(G.Join(), G.K(0), Ma.Let(G.T2(), G.Root(G.V(G.KF())), Ma.Let(G.GL(), Sh.Exp.at{1, G.V(G.T2())}, Ma.Let(G.GH(), Sh.Exp.at{1, Ma.Add(G.V(G.T2()), G.K(1))}, G.Deliver.last())))))

def parts() -> {G.Late() == Ma.Let(G.Late.var(), G.K(0), Ma.Let(G.KF(), G.K(8), G.Seq(Loop(8n, 0), G.When(Ma.Lt(G.V(G.KF()), G.K(8)), Goes.on())))) : Sh.Code}:
  {==}

# the answer to a question, as the machine makes it. kf: 8 up to the first late entry
def Test(+kf: U32, +ph: U32, +fc: U32, +ready: U32, +i: U32) -> U32:
  U32.and(Me.Bit(U32.is_eq(kf, 8)), U32.and(Me.Bit(U32.is_lt(i, fc)), U32.and(Me.Bit(U32.is_eq(ph, 2)), X.Done(ready, i))))

def three(a: Bool, b: Bool, c: Bool) -> {U32.is_ne(U32.and(1, U32.and(Me.Bit(a), U32.and(Me.Bit(b), Bool.to_u32(c)))), 0) == (a && (b && U32.is_ne(Bool.to_u32(c), 0))) : Bool}:
  match a b c:
''')
for a in('True','False'):
  for b in('True','False'):
    for c in('True','False'):
      w(f'    case {a}{{}} {b}{{}} {c}{{}}:\n      {{==}}\n')
w('''
def is.late(+a: Bool, +b: Bool, +z: U32) -> {U32.is_ne(U32.and(1, U32.and(Me.Bit(a), U32.and(Me.Bit(b), U32.and(z, 1)))), 0) == (a && (b && U32.is_ne(U32.and(z, 1), 0))) : Bool}:
  %Equal.sym(U32, U32.and(z, 1), Bool.to_u32(Ub.Bit(z)), Ub.and.one(z)) : {U32.is_ne(U32.and(1, U32.and(Me.Bit(a), U32.and(Me.Bit(b), _))), 0) == (a && (b && U32.is_ne(_, 0))) : Bool}
  three(a, b, Ub.Bit(z))

def one.of(b: Bool, h: {U32.is_ne(Bool.to_u32(b), 0) == True{} : Bool}) -> {Bool.to_u32(b) == 1 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(({0 == 1 : U32}), h)

def one(+z: U32, h: {U32.is_ne(U32.and(z, 1), 0) == True{} : Bool}) -> {U32.and(z, 1) == 1 : U32}:
  Equal.trans(U32, U32.and(z, 1), Bool.to_u32(Ub.Bit(z)), 1, Ub.and.one(z), one.of(Ub.Bit(z), (%Ub.and.one(z) : {U32.is_ne(_, 0) == True{} : Bool}; h)))

# before the first one
def before(+ph: U32, +fc: U32, +ready: U32, +i: U32, +q: Bool, h: {(U32.is_lt(i, fc) && (U32.is_eq(ph, 2) && U32.is_ne(X.Done(ready, i), 0))) == q : Bool}) -> {U32.is_ne(Test(8, ph, fc, ready, i), 0) == q : Bool}:
  Equal.trans(Bool, U32.is_ne(Test(8, ph, fc, ready, i), 0), U32.is_lt(i, fc) && (U32.is_eq(ph, 2) && U32.is_ne(X.Done(ready, i), 0)), q, is.late(U32.is_lt(i, fc), U32.is_eq(ph, 2), O.Right(ready, U32.to_nat(i))), h)

# behind it
def behind(+kf: U32, +ph: U32, +fc: U32, +ready: U32, +i: U32, +h: {U32.is_eq(kf, 8) == False{} : Bool}) -> {U32.is_ne(Test(kf, ph, fc, ready, i), 0) == False{} : Bool}:
  +x = U32.and(Me.Bit(U32.is_lt(i, fc)), U32.and(Me.Bit(U32.is_eq(ph, 2)), X.Done(ready, i)))
  %Equal.sym(Bool, U32.is_eq(kf, 8), False{}, h) : {U32.is_ne(U32.and(Me.Bit(_), x), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(0, x), 0, Wt.zero.and(x)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

''')
EB=lambda e:', '.join(f'+r{i}: A.Val, +p{i}: U32' for i in range(8) if i!=e)
EA=lambda e:', '.join(f'r{i}, p{i}' for i in range(8) if i!=e)
ent=lambda i,e:'X.Ent{A.Ptr{2n, 0}, 2}' if i==e else f'X.Ent{{r{i}, p{i}}}'
ES=lambda e:'['+', '.join(ent(i,e) for i in range(8))+']'
kinds={
 'n':dict(rs='X.Areas.none(links)',fs='X.Facts.none(s, fc, ready)',b='+s: U32, +links: Nat, +fc: U32, +ready: U32',a='s, links, fc, ready',ps=lambda e:f'X.Links({ES(e)}, 0)'),
 'y':dict(rs='X.Areas(links, rec, ba, fp, g)',fs='X.Facts(s, fc, ready, own)',b='+f: U32, +gh: A.Val, +s: U32, +links: Nat, +rec: Nat, +ba: Nat, +fp: Nat, +g: Nat, +fc: U32, +ready: U32, +own: U32, +hd: U32, +kl: A.Val, +kh: A.Val, +f0: A.Val, +f1: A.Val, +f2: A.Val, +f3: A.Val',a='f, gh, s, links, rec, ba, fp, g, fc, ready, own, hd, kl, kh, f0, f1, f2, f3',ps=lambda e:f'X.Words({ES(e)}, {"f" if e is None else e}, gh, kl, kh, hd, f0, f1, f2, f3)')}
go=lambda c,us,k,ps,z:f'{{R.Go({c}, {us}, {k["fs"]}, {ps}, {k["rs"]}) == Some{{{z}}} : Maybe<&2, R.State>}}'
OLD=['[V.Fact{G.Late.var(), A.Num{0}}]','X.Start()']
for kn,k in [('y',kinds['y'])]:
  ps=k['ps'](None);St=f'{{R.State{{us, ps}} : R.State}}'
  w(f'# {"with" if kn=="y" else "without"} a late entry: the question for each entry\n')
  for i,o in [(i,o) for i in range(8) for o in (0,1) if o==0 or kn=='y']:
    Us='Con{V.Fact{G.KF(), A.Num{kf}}, %s}'%OLD[o]
    com=f'  +us = {{{Us} : V.Facts()}}\n  +ps = {{{ps} : V.Cells()}}\n  +fs = {k["fs"]}\n  +rs = {k["rs"]}\n  +v = {{A.Num{{Test(kf, p{i}, fc, ready, {i})}} : A.Val}}\n'
    rest=f'Loop({7-i}n, {i+1})'
    w(f'def skip.{kn}{i}{'ab'[o]}({EB(None)}, {k["b"]}, +kf: U32, +w: R.State, +hq: {{U32.is_ne(Test(kf, p{i}, fc, ready, {i}), 0) == False{{}} : Bool}}, +hw: {go(rest,Us,k,ps,"w")}) -> {go(f"Loop({8-i}n, {i})",Us,k,ps,"w")}:\n{com}  +st = {St}\n'
      f'  T.go.if(True{{}}, G.K(1), G.When(Ask({i}), Yes({i})), Ma.End(), {rest}, us, fs, ps, rs, A.Num{{1}}, st, w, {{==}}, {{==}}, T.go.if(False{{}}, Ask({i}), Yes({i}), Ma.End(), Ma.End(), us, fs, ps, rs, v, st, st, {{==}}, hq, {{==}}, {{==}}), hw)\n\n')
    if kn=='y' and o==0:
      U1=f'Con{{V.Fact{{G.KF(), A.Num{{{i}}}}}, {Us}}}'
      w(f'def take.n{i}({EB(None)}, {k["b"]}, +kf: U32, +w: R.State, +hq: {{U32.is_ne(Test(kf, p{i}, fc, ready, {i}), 0) == True{{}} : Bool}}, +hw: {go(rest,U1,k,ps,"w")}) -> {go(f"Loop({8-i}n, {i})",Us,k,ps,"w")}:\n{com}  +st = {{R.State{{{U1}, ps}} : R.State}}\n'
      f'  T.go.if(True{{}}, G.K(1), G.When(Ask({i}), Yes({i})), Ma.End(), {rest}, us, fs, ps, rs, A.Num{{1}}, st, w, {{==}}, {{==}}, T.go.if(True{{}}, Ask({i}), Yes({i}), Ma.End(), Ma.End(), us, fs, ps, rs, v, st, st, {{==}}, hq, {{==}}, {{==}}), hw)\n\n')
nth=lambda i,n:'('*0+''.join('(_, ' for _ in range(0))
# none
k=kinds['n'];ps=k['ps'](None)
hs=', '.join(f'+n{i}: {{X.Is.late({ent(i,None)}, fc, ready, {i}) == False{{}} : Bool}}' for i in range(8))
KN='+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, '+k['b'];KNA='vs, bs, n, '+k['a']
prem=lambda es:f'+r: L.Room(vs), +fi: A.Areas.fine(X.Areas.none(links)), +ha: L.Has.all(V.Un(X.Facts.none(s, fc, ready), X.Areas.none(links)), vs), al: V.All(X.Links({es}, 0), X.Areas.none(links), s, bs)'
M='Maybe<&2, Me.St>'
gnone='{Me.Code.run(G.Group.slice(G.Late()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(X.Start(), X.Areas.none(links)), vs), bs}} : Maybe<&2, Me.St>}'
w(f"""# Without a late entry
# --------------------

# a question with the answer no, and one at the end
def step(+t: Sh.Exp, +c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {{V.Sx(t, us, fs, ps, rs) == Some{{v}} : Maybe<&2, A.Val>}}, +hq: {{U32.is_ne(A.Real(v, rs), 0) == False{{}} : Bool}}) ->
    {{R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs) == R.Run(d, n, us, vs, bs, rs) : {M}}}:
  Equal.trans({M}, R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs), T.Goes(R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), c, Ma.End()), n, us, vs, bs, rs), d, n), R.Run(d, n, us, vs, bs, rs),
    (%T.ask(t, c, Ma.End(), n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, h) : {{R.Run(G.Seq(G.When(t, c), d), n, us, vs, bs, rs) == T.Goes(_, d, n) : {M}}}; {{==}}),
    (%Equal.sym(Bool, U32.is_ne(A.Real(v, rs), 0), False{{}}, hq) : {{T.Goes(R.Run(Bool.pick(Sh.Code, _, c, Ma.End()), n, us, vs, bs, rs), d, n) == R.Run(d, n, us, vs, bs, rs) : {M}}}; {{==}}))

def last(+t: Sh.Exp, +c: Sh.Code, +n: U32, +us: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {{V.Sx(t, us, fs, ps, rs) == Some{{v}} : Maybe<&2, A.Val>}}, +hq: {{U32.is_ne(A.Real(v, rs), 0) == False{{}} : Bool}}) ->
    {{R.Run(G.When(t, c), n, us, vs, bs, rs) == R.Run(Ma.End(), n, us, vs, bs, rs) : {M}}}:
  Equal.trans({M}, R.Run(G.When(t, c), n, us, vs, bs, rs), R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), c, Ma.End()), n, us, vs, bs, rs), R.Run(Ma.End(), n, us, vs, bs, rs), T.ask(t, c, Ma.End(), n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, h),
    (%Equal.sym(Bool, U32.is_ne(A.Real(v, rs), 0), False{{}}, hq) : {{R.Run(Bool.pick(Sh.Code, _, c, Ma.End()), n, us, vs, bs, rs) == R.Run(Ma.End(), n, us, vs, bs, rs) : {M}}}; {{==}}))

""")
END='Some{Me.St{L.Puts(V.Un(us, rs), vs), bs}}'
run=lambda c:f'R.Run({c}, n, us, vs, bs, rs)'
body='{==}'
for i in range(7,-1,-1):
  body=f'Equal.trans({M}, {run(f"Loop({8-i}n, {i})")}, {run(f"Loop({7-i}n, {i+1})")}, {END}, step(Ask({i}), Yes({i}), Loop({7-i}n, {i+1}), n, us, vs, fs, ps, bs, rs, s, A.Num{{Test(8, p{i}, fc, ready, {i})}}, r, fi, su, {{==}}, before(p{i}, fc, ready, {i}, False{{}}, n{i})), {body})'
w(f"""def none.of({EB(None)}, {KN}, {hs}, {prem(ES(None))}) -> {gnone}:
  +us = X.Start()
  +rs = X.Areas.none(links)
  +fs = X.Facts.none(s, fc, ready)
  +ps = X.Links({ES(None)}, 0)
  +su = {{(ha, ({{==}}, (V.known(fs, vs, G.Base(), A.Num{{s}}, rs, ha, {{==}}), al))) : R.Sure(us, vs, fs, ps, bs, rs, s)}}
  +w = G.When(Ma.Lt(G.V(G.KF()), G.K(8)), Goes.on())
  +all = {{{body} : {{{run('Loop(8n, 0)')} == {END} : {M}}}}}
  %Equal.sym({M}, {run('Loop(8n, 0)')}, {END}, all) : {{T.Goes(_, w, n) == {END} : {M}}}
  last(Ma.Lt(G.V(G.KF()), G.K(8)), Goes.on(), n, us, vs, fs, ps, bs, rs, s, A.Num{{0}}, r, fi, su, {{==}}, {{==}})

""")
# found
k=kinds['y']
def U(i): return f'Con{{V.Fact{{G.KF(), A.Num{{{i}}}}}, X.Start()}}'
w('# The late entry is found\n# -----------------------\n\n')
for f in range(8):
  ps=k['ps'](f)
  sets=[('Ent',f'A.Num{{{f+1}}}'),('Join','A.Num{0}'),('T2',f'A.Wrd{{3n, {2+2*f}}}'),('GL','A.Ptr{5n, 0}'),('GH','gh'),('T','A.Ptr{2n, 0}'),('KL','kl'),('KH','kh')]
  us=U(f)
  for a,b in sets: us=f'Con{{V.Fact{{G.{a}(), {b}}}, {us}}}'
  hd='+gh: A.Val, '
  KB=k['b'].replace('+f: U32, +gh: A.Val, ','');KA=k['a'].replace('f, gh, ','',1);bind=f'{EB(f)}, {hd}{KB}';arg=f'{EA(f)}, gh, {KA}'
  don=f'+hd1: {{U32.is_ne(X.Done(ready, {f}), 0) == True{{}} : Bool}}'
  stl=f'  +us = {{{us} : V.Facts()}}\n  +ps = {{{ps} : V.Cells()}}\n  +fs = {k["fs"]}\n  +rs = {k["rs"]}\n'
  st=f'R.State{{{us}, {ps}}}'
  dr='G.Drop(Ma.Sub(G.V(G.Ent()), G.K(1)))'
  w(f'def drop.n{f}(q: Bool, {bind}, {don}) -> {go(f"Bool.pick(Sh.Code, q, {dr}, Ma.End())",us,k,ps,st)}:\n  match q:\n    case False{{}}:\n      {{==}}\n    case True{{}}:\n')
  w(stl.replace('  +','      +'))
  inner='Ma.And(Ma.Ne(G.Entry.phase(I), G.K(3)), Ma.And(Ma.Ne(G.Entry.rec(I), G.K(0)), Ma.Eq(G.Entry.done(I), G.K(0))))'.replace('I','Ma.Sub(G.V(G.Ent()), G.K(1))')
  put='G.Rec.put(G.Entry.rec(I), Ma.Add(G.K(9), G.Later()), G.K(1), Ma.End())'.replace('I','Ma.Sub(G.V(G.Ent()), G.K(1))')
  w(f'      T.go.if(False{{}}, {inner}, {put}, Ma.End(), Ma.End(), us, fs, ps, rs, A.Num{{U32.and(1, U32.and(1, Me.Bit(U32.is_eq(X.Done(ready, {f}), 0))))}}, R.State{{us, ps}}, R.State{{us, ps}}, {{==}}, (%Equal.sym(U32, X.Done(ready, {f}), 1, one(O.Right(ready, {f}n), hd1)) : {{U32.is_ne(U32.and(1, U32.and(1, Me.Bit(U32.is_eq(_, 0)))), 0) == False{{}} : Bool}}; {{==}}), {{==}}, {{==}})\n\n')
  es=ES(f)
  z=f'R.State{{X.Sets({f}, kl, kh, gh, hd), X.Words({es}, {f}, gh, kl, kh, hd, kl, kh, A.Ptr{{5n, 0}}, gh)}}'
  popd=f'Con{{V.Fact{{G.Again(), A.Num{{1}}}}, Con{{V.Fact{{G.Ent(), A.Num{{{f}}}}}, {us}}}}}'
  w(f'def deliver.n{f}({bind}, {don}) -> {go("G.When(Ma.Lt(G.V(G.KF()), G.K(8)), Goes.on())",U(f),k,ps,z)}:\n{stl}'
    f'  +st = {{R.State{{us, ps}} : R.State}}\n  +pp = {{R.State{{{popd}, ps}} : R.State}}\n  +q = U32.is_ne(own, 0)\n  +z = {{{z} : R.State}}\n'
    f'  +dr = {{T.go.if(q, G.V(G.Phase()), {dr}, Ma.End(), Ma.End(), us, fs, ps, rs, A.Num{{own}}, st, st, {{==}}, {{==}}, drop.n{f}(q, {arg}, hd1), {{==}}) : {go("Drop.last()","us",k,"ps","st")}}}\n'
    f'  +po = {{T.go.if(True{{}}, G.K(1), Drop.last(), Ma.End(), Popped(), us, fs, ps, rs, A.Num{{1}}, st, pp, {{==}}, {{==}}, dr, {{==}}) : {go("G.Pop()","us",k,"ps","pp")}}}\n'
    f'  +de = {{T.go.if(True{{}}, G.K(1), G.Pop(), Ma.End(), G.Deliver(), us, fs, ps, rs, A.Num{{1}}, pp, z, {{==}}, {{==}}, po, {{==}}) : {go("G.Seq(G.Pop(), G.Deliver())","us",k,"ps","z")}}}\n'
    f'  T.go.if(True{{}}, Ma.Lt(G.V(G.KF()), G.K(8)), Goes.on(), Ma.End(), Ma.End(), {U(f)}, fs, ps, rs, A.Num{{1}}, z, z, {{==}}, {{==}}, de, {{==}})\n\n')
  # loop
  body='{==}'
  ea=', '.join('A.Ptr{2n, 0}, 2' if i==f else f'r{i}, p{i}' for i in range(8))
  ph=lambda i:'2' if i==f else f'p{i}'
  end=f'R.State{{{U(f)}, {ps}}}'
  for i in range(7,-1,-1):
    if i>f: body=f'skip.y{i}b({ea}, {f}, gh, {KA}, {f}, {end}, behind({f}, p{i}, fc, ready, {i}, {{==}}), {body})'
    elif i==f: body=f'take.n{i}({ea}, {f}, gh, {KA}, 8, {end}, before(2, fc, ready, {i}, True{{}}, hf), {body})'
    else: body=f'skip.y{i}a({ea}, {f}, gh, {KA}, 8, {end}, before(p{i}, fc, ready, {i}, False{{}}, n{i}), {body})'
  hs=''.join(f'+n{i}: {{X.Is.late({ent(i,None)}, fc, ready, {i}) == False{{}} : Bool}}, ' for i in range(f))
  hf=f'+hf: {{X.Is.late({ent(f,f)}, fc, ready, {f}) == True{{}} : Bool}}'
  w(f'def found.n{f}({bind}, {hs}{hf}) -> {go("G.Late()","Nil{}",k,ps,z)}:\n  T.go.if(True{{}}, G.K(1), Loop(8n, 0), Ma.End(), G.When(Ma.Lt(G.V(G.KF()), G.K(8)), Goes.on()), X.Start(), {k["fs"]}, {ps}, {k["rs"]}, A.Num{{1}}, {end}, {z}, {{==}}, {{==}}, {body}, deliver.n{f}({arg}, K.and.r(U32.is_lt({f}, fc), U32.is_ne(X.Done(ready, {f}), 0), hf)))\n\n')
# lists
k=kinds['y']
w('# Any list of 8 entries\n# ---------------------\n\n')
goal=lambda es,f:f'{{R.Go(G.Late(), Nil{{}}, {k["fs"]}, X.Words({es}, {f}, gh, kl, kh, hd, f0, f1, f2, f3), {k["rs"]}) == Some{{R.State{{X.Sets({f}, kl, kh, gh, hd), X.Words({es}, {f}, gh, kl, kh, hd, kl, kh, A.Ptr{{5n, 0}}, gh)}}}} : Maybe<&2, R.State>}}'
me='X.Ent{A.Ptr{2n, 0}, 2}'
def lst(n,more=False,b=False):
  t='more' if more else 'Nil{}'
  for i in range(n-1,-1,-1): t=f'Con{{X.Ent{{{"+" if b else ""}r{i}, {"+" if b else ""}p{i}}}, {t}}}'
  return t.replace('more','+more') if b else t
for f in range(8):
  hole='['+', '.join('_' if i==f else ent(i,None) for i in range(8))+']'
  tup='(+n0, '*0
  pat='_'
  for i in range(f-1,-1,-1): pat=f'Tuple{{+n{i}, {pat}}}'
  w(f'def list.n{f}({EB(None)}, +gh: A.Val, {KB}, h: {{X.At({ES(None)}, {f}n) == Some{{{me}}} : Maybe<&2, X.Ent>}}, hn: X.None.late({ES(None)}, {f}n, fc, ready, 0), +hf: {{X.Is.late({me}, fc, ready, {f}) == True{{}} : Bool}}) -> {goal(ES(None),f)}:\n'
    f'  match hn:\n    case {pat}:\n      %Equal.sym(X.Ent, {ent(f,None)}, {me}, K.some.inj(X.Ent, {ent(f,None)}, {me}, h)) : {goal(hole,f)}\n      found.n{f}({EA(f)}, gh, {KA}, {"".join(f"n{i}, " for i in range(f))}hf)\n\n')
sig='+gh: A.Val, '+KB;sa='gh, '+KA
w(f'def lists(f: Nat, {EB(None)}, {sig}, h: {{X.At({ES(None)}, f) == Some{{{me}}} : Maybe<&2, X.Ent>}}, hn: X.None.late({ES(None)}, f, fc, ready, 0), hf: {{X.Is.late({me}, fc, ready, U32.from_nat(f)) == True{{}} : Bool}}) -> {goal(ES(None),"U32.from_nat(f)")}:\n  match f h hn hf:\n')
for f in range(8): w(f'    case {f}n h hn hf:\n      list.n{f}({EA(None)}, {sa}, h, hn, hf)\n')
w(f'    case 8n+(+p) h hn hf:\n      K.none.some(X.Ent, {goal(ES(None),"U32.from_nat(8n+p)")}, {me}, h)\n\n')
w(f'def goes(es: X.Ents(), +f: Nat, {sig}, ho: L.Yes(Nat.is_eq(List.length(&2, X.Ent, es), 8n)), h: {{X.At(es, f) == Some{{{me}}} : Maybe<&2, X.Ent>}}, hn: X.None.late(es, f, fc, ready, 0), +hf: {{X.Is.late({me}, fc, ready, U32.from_nat(f)) == True{{}} : Bool}}) -> {goal("es","U32.from_nat(f)")}:\n  match es ho h hn:\n')
for n in list(range(8))+[9,8]:
  w(f'    case {lst(n,n==9,True)} ho h hn:\n      '+(f'lists(f, {EA(None)}, {sa}, h, hn, hf)' if n==8 else f'K.ff({goal(lst(n,n==9),"U32.from_nat(f)")[1:-1].join(["({","})"])}, ho)')+'\n')
w(f'\ndef nones.es(es: X.Ents(), {KN}, ho: L.Yes(Nat.is_eq(List.length(&2, X.Ent, es), 8n)), hn: X.None.late(es, 8n, fc, ready, 0), {prem("es")}) -> {gnone}:\n  match es ho hn al:\n')
pat='_'
for i in range(7,-1,-1): pat=f'Tuple{{+n{i}, {pat}}}'
for n in list(range(8))+[9,8]:
  w(f'    case {lst(n,n==9,True)} ho {pat if n==8 else "hn"} al:\n      '+(f'none.of({EA(None)}, {KNA}, {", ".join(f"n{i}" for i in range(8))}, r, fi, ha, al)' if n==8 else f'K.ff(({gnone}), ho)')+'\n')
W='X.Words(es, U32.from_nat(f), gh, kl, kh, hd, f0, f1, f2, f3)'
Z='R.State{X.Sets(U32.from_nat(f), kl, kh, gh, hd), X.Words(es, U32.from_nat(f), gh, kl, kh, hd, kl, kh, A.Ptr{5n, 0}, gh)}'
w(f'''
def lates() -> X.Lates():
  +vs => +bs => +rs => +s => +n => +links => +rec => +ba => +fp => +g => +es => +f => +fc => +ready => +own => +gh => +hd => +kl => +kh => +f0 => +f1 => +f2 => +f3 => +b => +j => +ho => +h => +hn => +hf => +e => +fi => +r => +ha => +al => +mi =>
    R.go(G.Late(), n, Nil{{}}, vs, {k["fs"]}, {W}, bs, {Z}, rs, s, b, j, r, fi, (ha, ({{==}}, (V.known({k["fs"]}, vs, G.Base(), A.Num{{s}}, rs, ha, {{==}}), al))), mi,
      (%Equal.sym(A.Areas(), rs, {k["rs"]}, e) : {{R.Go(G.Late(), Nil{{}}, {k["fs"]}, {W}, _) == Some{{{Z}}} : Maybe<&2, R.State>}}; goes(es, f, {sa}, ho, h, hn, hf)))

def nones() -> X.Nones():
  +vs => +bs => +links => +s => +n => +es => +fc => +ready => +ho => +hn => +fi => +r => +ha => +al => nones.es(es, vs, bs, n, s, links, fc, ready, ho, hn, r, fi, ha, al)
''')
open(P+'late.bend','w').write(''.join(out))
