# Link: the words of a call
# =========================
#
# Row: the halves of some words. exps: the code of a list of expressions pushes its words.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Native/impl.bend as Nt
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
    case Con{_, +rest} Con{Fg.El.w{_, _}, +xr}:
      (_, b) = h
      Equal.cong(Nat, Nat, k => 1n+k, K.len(Sx.Wasm.Value, Values(xr)), Sa.Len(rest), row.len(rest, xr, n, b))
    case Nil{} Con{_, _}:
      K.ff({K.len(Sx.Wasm.Value, Values(xs)) == 0n : Nat}, h)
    case Con{_, _} Nil{}:
      K.ff({0n == Sa.Len(us) : Nat}, h)
    case Con{_, _} Con{Fg.El.u{_}, _}:
      K.ff({K.len(Sx.Wasm.Value, Values(xs)) == Sa.Len(us) : Nat}, h)
    case Con{_, _} Con{Fg.El.t{_}, _}:
      K.ff({K.len(Sx.Wasm.Value, Values(xs)) == Sa.Len(us) : Nat}, h)

# they are the first locals of a function that gets them
def row.locs(us: Sa.Wds(), xs: Pc.Els(), +zs: Pc.Values(), -n: Nu.Nums, h: Row(n, us, xs)) -> Sa.Locs(us, List.append(&2, Sx.Wasm.Value, Values(xs), zs), n):
  match us xs:
    case Nil{} +xs0:
      Unit{}
    case Con{_, +rest} Con{Fg.El.w{+hi, +lo}, +xr}:
      (a, b) = h
      ((hi, (lo, ({==}, a))), row.locs(rest, xr, zs, n, b))
    case Con{_, _} Nil{}:
      K.ff(Sa.Locs(us, zs, n), h)
    case Con{_, _} Con{Fg.El.u{_}, _}:
      K.ff(Sa.Locs(us, List.append(&2, Sx.Wasm.Value, Values(xs), zs), n), h)
    case Con{_, _} Con{Fg.El.t{_}, _}:
      K.ff(Sa.Locs(us, List.append(&2, Sx.Wasm.Value, Values(xs), zs), n), h)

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
      K.none.some(Sa.Wds(), Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({a == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({b == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, us, e)
    case None{} +b0:
      K.none.some(Sa.Wds(), Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Sa.Wds(), vs => K.P2({a == Some{w} : Maybe<&2, Nt.Wd>}, K.P2({b0 == Some{vs} : Maybe<&2, Sa.Wds()>}, {Con{w, vs} == us : Sa.Wds()}))>>, us, e)

# the code of the expressions es
def exps(es: List<&2, Nt.Exp>, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +us: Sa.Wds(), +r: Pc.Ready(p), +md: Nu.Made(Pc.Pl.n(p)), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +g: Wl.Exps.labs(es, Pc.Pl.n(p)), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool},
  +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> Rows(p, Em.Exp.puts(es, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, ps, us):
  match es:
    case Nil{}:
      %K.some.inj(Sa.Wds(), es, us, eu) : Rows(p, ps, st, h, l, ps, _)
      (es, (Unit{}, Pc.none(p, ps, st, h, l)))
    case Con{+e, +rest}:
      {\{Tuple: +w2 => \{Tuple: +vs2 => \{Tuple: a => \{Tuple: b => c => (%c : Rows(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, _); {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: ri => \{Tuple: +h22 => \{Tuple: +l22 => to => {\{Tuple: +xr => \{Tuple: row => runs => (Con{Fg.El.w{hi, lo}, xr}, ((ri, row), Pc.then.of(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.w{hi, lo}, st}, h22, l22, ps, K.rev(Fg.El, xr, Con{Fg.El.w{hi, lo}, st}), to, runs))); \{}}; \{}} : @b2: Rows(p, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps), Con{Fg.El.w{hi, lo}, st}, h22, l22, ps, vs2) -> Rows(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, Con{w2, vs2})}(exps(rest, p, ps, Con{Fg.El.w{hi, lo}, st}, h22, l22, vs2, r, md, hp, ws, m, gs, pages, few, s, K.p2.snd(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.r(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), b)); \{}}; \{}}; \{}}; \{}}; \{}} : @g5: Sr.Gets(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps), st, w2) -> Rows(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, Con{w2, vs2})}(Se.exp(e, p, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps), st, h, l, w2, r, md, hp, ws, m, gs, pages, few, s, K.p2.fst(La.Labs(e, Pc.Pl.n(p)), Wl.Exps.labs(rest, Pc.Pl.n(p)), g), K.and.l(Nt.Exp.is_valid(e, Sa.Len(ws)), Nt.Exp.all_valid(rest, Sa.Len(ws)), v), a))); \{}}; \{}}; \{}}; \{}} : @q4: Sigma<&2, &2, Nt.Wd, w3 => Sigma<&2, &2, Sa.Wds(), vs3 => K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w3} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(rest, ws, m, gs, pages) == Some{vs3} : Maybe<&2, Sa.Wds()>}, {Con{w3, vs3} == us : Sa.Wds()}))>> -> Rows(p, Em.Exp.put(e, Em.At{Pc.Pl.t(p), hp}, Em.Exp.puts(rest, Em.At{Pc.Pl.t(p), hp}, ps)), st, h, l, ps, us)}(cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu))

# as many words as expressions
def runs.len(es: List<&2, Nt.Exp>, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +us: Sa.Wds(), eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}) -> {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}:
  match es:
    case Nil{}:
      Equal.cong(Sa.Wds(), Nat, x => Sa.Len(x), es, us, K.some.inj(Sa.Wds(), es, us, eu))
    case Con{+e, +rest}:
      {\{Tuple: +w => \{Tuple: +vs2 => \{Tuple: _ => \{Tuple: b => c => (%c : {1n+List.length(&2, Nt.Exp, rest) == Sa.Len(_) : Nat}; Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Exp, rest), Sa.Len(vs2), runs.len(rest, ws, m, gs, pages, vs2, b))); \{}}; \{}}; \{}}; \{}} : @q4: Sigma<&2, &2, Nt.Wd, w2 => Sigma<&2, &2, Sa.Wds(), vs3 => K.P2({Nt.Exp.run(e, ws, m, gs, pages) == Some{w2} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.runs(rest, ws, m, gs, pages) == Some{vs3} : Maybe<&2, Sa.Wds()>}, {Con{w2, vs3} == us : Sa.Wds()}))>> -> {1n+List.length(&2, Nt.Exp, rest) == Sa.Len(us) : Nat}}(cons.inv(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.runs(rest, ws, m, gs, pages), us, eu))
