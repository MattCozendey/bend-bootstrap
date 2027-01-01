# Link: the words of a call
# =========================
#
# Row: the halves of some words. exps: the code of a list of expressions pushes its words.

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_exp.bend as Se
import ./world.bend as Wl

# The words
# ---------

# xs are the halves of the words us
def Row(+n: Nu.Nums, us: Sa.Wds(), xs: Pc.Els()) -> Data:
  match us xs:
    case Nil{} Nil{}:
      Unit
    case Con{+w, rest} Con{Fg.El.w{+hi, +lo}, xr}:
      K.P2(Re.Is(n, w, hi, lo), Row(n, rest, xr))
    case _ _:
      {False{} == True{} : Bool}

# their values, in the same order
def Values(xs: Pc.Els()) -> Pc.Values():
  Fg.Vals(xs, Nil{})

# on the stack the last one is on top, as in a call
def vals.rev(xs: Pc.Els(), +st: Pc.Els(), -base: Pc.Values()) -> {Fg.Vals(K.rev(Fg.El, xs, st), base) == Ca.Args(Values(xs), Fg.Vals(st, base)) : Pc.Values()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      vals.rev(rest, Con{x, st}, base)

def row.len(us: Sa.Wds(), xs: Pc.Els(), -n: Nu.Nums, h: Row(n, us, xs)) -> {K.len(Sx.Wasm.Value, Values(xs)) == Sa.Len(us) : Nat}:
  match us xs:
    case Nil{} Nil{}:
      {==}
    case Con{+w, +rest} Con{Fg.El.w{+hi, +lo}, +xr}:
      (_, b) = h
      Equal.cong(Nat, Nat, k => 1n+k, K.len(Sx.Wasm.Value, Values(xr)), Sa.Len(rest), row.len(rest, xr, n, b))
    case Nil{} Con{+x, +xr}:
      K.ff({K.len(Sx.Wasm.Value, Values(Con{x, xr})) == 0n : Nat}, h)
    case Con{+w, +rest} Nil{}:
      K.ff({0n == Sa.Len(Con{w, rest}) : Nat}, h)
    case Con{+w, +rest} Con{Fg.El.u{+x}, +xr}:
      K.ff({K.len(Sx.Wasm.Value, Values(Con{Fg.El.u{x}, xr})) == Sa.Len(Con{w, rest}) : Nat}, h)
    case Con{+w, +rest} Con{Fg.El.t{+x}, +xr}:
      K.ff({K.len(Sx.Wasm.Value, Values(Con{Fg.El.t{x}, xr})) == Sa.Len(Con{w, rest}) : Nat}, h)

# they are the first locals of a function that gets them
def row.locs(us: Sa.Wds(), xs: Pc.Els(), +zs: Pc.Values(), -n: Nu.Nums, h: Row(n, us, xs)) -> Sa.Locs(us, List.append(&2, Sx.Wasm.Value, Values(xs), zs), n):
  match us xs:
    case Nil{} +xs0:
      Unit{}
    case Con{+w, +rest} Con{Fg.El.w{+hi, +lo}, +xr}:
      (a, b) = h
      ((hi, (lo, ({==}, a))), row.locs(rest, xr, zs, n, b))
    case Con{+w, +rest} Nil{}:
      K.ff(Sa.Locs(Con{w, rest}, zs, n), h)
    case Con{+w, +rest} Con{Fg.El.u{+x}, +xr}:
      K.ff(Sa.Locs(Con{w, rest}, List.append(&2, Sx.Wasm.Value, Values(Con{Fg.El.u{x}, xr}), zs), n), h)
    case Con{+w, +rest} Con{Fg.El.t{+x}, +xr}:
      K.ff(Sa.Locs(Con{w, rest}, List.append(&2, Sx.Wasm.Value, Values(Con{Fg.El.t{x}, xr}), zs), n), h)

# The code
# --------

# the code xs pushes the words us
def Rows(+p: Pc.Pl, -xs: Pc.Is(), -st: Pc.Els(), -h: U32, -l: U32, -ys: Pc.Is(), +us: Sa.Wds()) -> Data:
  Sigma<&2, &2, Pc.Els(), vs => K.P2(Row(Pc.Pl.n(p), us, vs), Pc.Runs(p, xs, st, h, l, ys, K.rev(Fg.El, vs, st)))>

def cons.inv(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Sa.Wds()>, -us: Sa.Wds(), e: {Nt.Wds.cons(a, b) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({a == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({b == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>:
  match a b:
    case Some{+w} Some{+vs}:
      (w, (vs, ({==}, ({==}, K.some.inj(Sa.Wds(), Con{w, vs}, us, e)))))
    case Some{+w0} None{}:
      K.none.some(Sa.Wds(), Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({Some{w0} == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({None{} == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, us, e)
    case None{} +b0:
      K.none.some(Sa.Wds(), Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({None{} == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({b0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, us, e)

def exps.last(+w: Nt.Wd, +vs: Sa.Wds(), +p: Pc.Pl, +xs: Pc.Is(), +ys: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hi: U32, +lo: U32, +h2: U32, +l2: U32, ri: Re.Is(Pc.Pl.n(p), w, hi, lo), to: Pc.To(p, xs, st, h, l, ys, Con{Fg.El.w{hi, lo}, st}, h2, l2),
  b: Rows(p, ys, Con{Fg.El.w{hi, lo}, st}, h2, l2, ps, vs)) -> Rows(p, xs, st, h, l, ps, Con{w, vs}):
  (+xr, b1) = b
  (row, runs) = b1
  (Con{Fg.El.w{hi, lo}, xr}, ((ri, row), Pc.then.of(p, xs, st, h, l, ys, Con{Fg.El.w{hi, lo}, st}, h2, l2, ps, K.rev(Fg.El, xr, Con{Fg.El.w{hi, lo}, st}), to, runs)))

def exps.then(+w: Nt.Wd, +vs: Sa.Wds(), +p: Pc.Pl, +xs: Pc.Is(), +ys: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, g: Sr.Gets(p, xs, st, h, l, ys, st, w),
  ih: @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Rows(p, ys, st2, h2, l2, ps, vs)) -> Rows(p, xs, st, h, l, ps, Con{w, vs}):
  (+hi, g1) = g
  (+lo, g2) = g1
  (ri, g3) = g2
  (+h2, g4) = g3
  (+l2, to) = g4
  exps.last(w, vs, p, xs, ys, ps, st, h, l, hi, lo, h2, l2, ri, to, ih(Con{Fg.El.w{hi, lo}, st}, h2, l2))

def exps.con(+p: Pc.Pl, +xs: Pc.Is(), +ys: Pc.Is(), +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Sa.Wds()>, q: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({x0 == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({y0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, g: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(p, xs, st, h, l, ys, st, w),
  ih: @+vs: Sa.Wds() -> @ev: {y0 == Some{vs} : Maybe<&2, Sa.Wds()>} -> @+st2: Pc.Els() -> @+h2: U32 -> @+l2: U32 -> Rows(p, ys, st2, h2, l2, ps, vs)) -> Rows(p, xs, st, h, l, ps, us):
  (+w, q1) = q
  (+vs, q2) = q1
  (a, q3) = q2
  (b, c) = q3
  %c : Rows(p, xs, st, h, l, ps, _)
  exps.then(w, vs, p, xs, ys, ps, st, h, l, g(w, a), ih(vs, b))

# the code of the expressions es
def exps(es: List<&2, Nt.Exp>, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +g: Wl.Exps.labs(es, Pc.Pl.n(p)), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool},
  +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Rows(p, Em.Exp.puts(es, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, us):
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), Nil{}, us, eu) : Rows(p, ps, st, h, l, ps, _)
      (Nil{}, (Unit{}, Pc.none(p, ps, st, h, l)))
    case Con{+e, +rest}:
      exps.con(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps)), Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps), ps, st, h, l, us, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu),
        w => ew => Se.exp(e, p, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, w, r, md, hp, ws, m, gs, pages, few, s, K.p2.fst(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), ew),
        vs => ev => st2 => h2 => l2 => exps(rest, p, ps, st2, h2, l2, vs, r, md, hp, ws, m, gs, pages, few, s, K.p2.snd(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), ev))

def runs.con(+rest: List<&2, Nt.Exp>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Sa.Wds()>, -us: Sa.Wds(), q: Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({x0 == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({y0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, ih: @+vs: Sa.Wds() -> @ev: {y0 == Some{vs} : Maybe<&2, Sa.Wds()>} -> {List.length(&2, Nt.Exp, rest) == Sa.Len(vs) : Nat}) -> {1n+List.length(&2, Nt.Exp, rest) == Sa.Len(us) : Nat}:
  (+w, q1) = q
  (+vs, q2) = q1
  (_, q3) = q2
  (b, c) = q3
  %c : {1n+List.length(&2, Nt.Exp, rest) == Sa.Len(_) : Nat}
  Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Exp, rest), Sa.Len(vs), ih(vs, b))

# as many words as expressions
def runs.len(es: List<&2, Nt.Exp>, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +us: Sa.Wds(), eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}:
  match es:
    case Nil{}:
      Equal.cong(Sa.Wds(), Nat, x => Sa.Len(x), Nil{}, us, K.some.inj(Sa.Wds(), Nil{}, us, eu))
    case Con{+e, +rest}:
      runs.con(rest, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu), vs => ev => runs.len(rest, ws, m, gs, pages, vs, ev))
