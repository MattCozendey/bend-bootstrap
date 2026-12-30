# Prims: Eval through a swap of names
# ===================================
#
# Eval looks at a name only to compare it with another, and to read a quantity
# label. A swap tells names apart as they were, and keeps the quantity labels:
# so Eval takes the swap of a term, in the swap of a book, to the swap of what it
# gives.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../impl.bend as Pm
import ./kit.bend as K
import ./rn_name.bend as N
import ./rn_term.bend as T

# Small parts
# -----------

def fits.ren(+r: Pm.Ren, +p: Bk.Quan, +x: Bk.Term) -> {El.Quan.fits(p, Pm.Term.ren(r, x)) == El.Quan.fits(p, x) : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      T.is_data(r, x)

def binds.ren(+r: Pm.Ren, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term) -> {El.Quan.binds(p, q, Pm.Term.ren(r, x)) == El.Quan.binds(p, q, x) : Bool}:
  %Equal.sym(Bool, El.Quan.fits(p, Pm.Term.ren(r, x)), El.Quan.fits(p, x), fits.ren(r, p, x)) : {Bool.and(El.Quan.lives_as(p, q), _) == El.Quan.binds(p, q, x) : Bool}
  {==}

def walk.if.ren(b: Bool, +r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> {El.Eval.walk.if(b, T.Mmt.ren(r, m)) == T.Mmt.ren(r, El.Eval.walk.if(b, m)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def walk.pick.ren(b: Bool, +r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>, n: Maybe<Maybe<Bk.Term>>) -> {El.Eval.walk.pick(b, T.Mmt.ren(r, m), T.Mmt.ren(r, n)) == T.Mmt.ren(r, El.Eval.walk.pick(b, m, n)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def walk.app.ren(b: Bool, +r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>, u: Bk.Term) -> {El.Eval.walk.app(b, T.Mmt.ren(r, m), Pm.Term.ren(r, u)) == T.Mmt.ren(r, El.Eval.walk.app(b, m, u)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def walk.leaf.ren(b: Bool, +r: Pm.Ren, xs: List<&2, El.Arg>, u: Bk.Term) -> {El.Eval.walk.leaf(b, T.Args.ren(r, xs), Pm.Term.ren(r, u)) == T.Mmt.ren(r, El.Eval.walk.leaf(b, xs, u)) : Maybe<Maybe<Bk.Term>>}:
  match b xs:
    case True{} Nil{}:
      {==}
    case True{} Con{El.Arg{_, _}, _}:
      {==}
    case False{} _:
      {==}

# the walk of u on ys, when no earlier case of Eval.walk takes it
def other(+r: Pm.Ren, +u: Bk.Term, +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>) ->
  {El.Eval.walk.leaf(El.Term.takes(Pm.Term.ren(r, u)), T.Args.ren(r, ys), El.Term.spine(T.Args.ren(r, ys), El.Term.subst(Pm.Term.ren(r, u), T.Env.ren(r, e), 0n))) == T.Mmt.ren(r, El.Eval.walk.leaf(El.Term.takes(u), ys, El.Term.spine(ys, El.Term.subst(u, e, 0n)))) : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bool, El.Term.takes(Pm.Term.ren(r, u)), El.Term.takes(u), T.takes(r, u)) : {El.Eval.walk.leaf(_, T.Args.ren(r, ys), El.Term.spine(T.Args.ren(r, ys), El.Term.subst(Pm.Term.ren(r, u), T.Env.ren(r, e), 0n))) == T.Mmt.ren(r, El.Eval.walk.leaf(El.Term.takes(u), ys, El.Term.spine(ys, El.Term.subst(u, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
  %T.subst(r, u, e, 0n) : {El.Eval.walk.leaf(El.Term.takes(u), T.Args.ren(r, ys), El.Term.spine(T.Args.ren(r, ys), _)) == T.Mmt.ren(r, El.Eval.walk.leaf(El.Term.takes(u), ys, El.Term.spine(ys, El.Term.subst(u, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
  %T.spine(r, ys, El.Term.subst(u, e, 0n)) : {El.Eval.walk.leaf(El.Term.takes(u), T.Args.ren(r, ys), _) == T.Mmt.ren(r, El.Eval.walk.leaf(El.Term.takes(u), ys, El.Term.spine(ys, El.Term.subst(u, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
  walk.leaf.ren(El.Term.takes(u), r, ys, El.Term.spine(ys, El.Term.subst(u, e, 0n)))

def P2(A: Type) -> Type:
  Sigma<A, _ => A>

def Eq2(-A: Type, p: P2(A)) -> Type:
  match p:
    case Tuple{x, y}:
      {x == y : A}

def walk.leaf_p(+r: Pm.Ren, +u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> P2(Maybe<Maybe<Bk.Term>>):
  Tuple{El.Eval.walk.leaf(El.Term.takes(Pm.Term.ren(r, u)), T.Args.ren(r, xs), El.Term.spine(T.Args.ren(r, xs), El.Term.subst(Pm.Term.ren(r, u), T.Env.ren(r, e), 0n))), T.Mmt.ren(r, El.Eval.walk.leaf(El.Term.takes(u), xs, El.Term.spine(xs, El.Term.subst(u, e, 0n))))}

def walk.pair(+r: Pm.Ren, +u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) -> P2(Maybe<Maybe<Bk.Term>>):
  Tuple{El.Eval.walk(Pm.Term.ren(r, u), T.Env.ren(r, e), T.Args.ren(r, xs)), T.Mmt.ren(r, El.Eval.walk(u, e, xs))}

def walk.lam(+q: Bk.Quan, +f: Bk.Term,
  ih: @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, f, e0, xs0)),
  +r0: Pm.Ren, +ok0: N.Ok(r0), +e0: List<&2, Bk.Term>, xs0: List<&2, El.Arg>) -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, Bk.Term.Lam{q, f}, e0, xs0)):
  match xs0:
    case Nil{}:
      other(r0, Bk.Term.Lam{q, f}, e0, Nil{})
    case Con{El.Arg{+p, +x}, +rest}:
      %Equal.sym(Bool, El.Quan.binds(q, p, Pm.Term.ren(r0, x)), El.Quan.binds(q, p, x), binds.ren(r0, q, p, x)) : {El.Eval.walk.if(_, El.Eval.walk(Pm.Term.ren(r0, f), Con{Pm.Term.ren(r0, x), T.Env.ren(r0, e0)}, T.Args.ren(r0, rest))) == T.Mmt.ren(r0, El.Eval.walk.if(El.Quan.binds(q, p, x), El.Eval.walk(f, Con{x, e0}, rest))) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r0, f), Con{Pm.Term.ren(r0, x), T.Env.ren(r0, e0)}, T.Args.ren(r0, rest)), T.Mmt.ren(r0, El.Eval.walk(f, Con{x, e0}, rest)), ih(r0, ok0, Con{x, e0}, rest)) : {El.Eval.walk.if(El.Quan.binds(q, p, x), _) == T.Mmt.ren(r0, El.Eval.walk.if(El.Quan.binds(q, p, x), El.Eval.walk(f, Con{x, e0}, rest))) : Maybe<Maybe<Bk.Term>>}
      walk.if.ren(El.Quan.binds(q, p, x), r0, El.Eval.walk(f, Con{x, e0}, rest))

def walk.prj(+h: Bk.Term,
  ih: @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, h, e0, xs0)),
  +r0: Pm.Ren, +ok0: N.Ok(r0), +e0: List<&2, Bk.Term>, xs0: List<&2, El.Arg>) -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, Bk.Term.Prj{h}, e0, xs0)):
  match xs0:
    case Nil{}:
      other(r0, Bk.Term.Prj{h}, e0, Nil{})
    case Con{El.Arg{+p, +y}, +rest}:
      Vt.term.at.f(10n, P2(Maybe<Maybe<Bk.Term>>), y,
        u => walk.pair(r0, Bk.Term.Prj{h}, e0, Con{El.Arg{p, u}, rest}),
        u => walk.leaf_p(r0, Bk.Term.Prj{h}, e0, Con{El.Arg{p, u}, rest}),
        _ => pr => Eq2(Maybe<Maybe<Bk.Term>>, pr),
        +u => other(r0, Bk.Term.Prj{h}, e0, Con{El.Arg{p, u}, rest}),
        {==},
        +q2 => +a2 => +b2 =>
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r0, h), T.Env.ren(r0, e0), T.Args.ren(r0, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}})), T.Mmt.ren(r0, El.Eval.walk(h, e0, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}})), ih(r0, ok0, e0, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}})) : {El.Eval.walk.if(El.Quan.live(p), _) == T.Mmt.ren(r0, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk(h, e0, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}}))) : Maybe<Maybe<Bk.Term>>}
          walk.if.ren(El.Quan.live(p), r0, El.Eval.walk(h, e0, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}})))

def walk.mat(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ihh: @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, h, e0, xs0)),
  ihm: @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, m, e0, xs0)),
  +r0: Pm.Ren, +ok0: N.Ok(r0), +e0: List<&2, Bk.Term>, xs0: List<&2, El.Arg>) -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, Bk.Term.Mat{k, h, m}, e0, xs0)):
  match xs0:
    case Nil{}:
      other(r0, Bk.Term.Mat{k, h, m}, e0, Nil{})
    case Con{El.Arg{+p, +y}, +rest}:
      Vt.term.at.f(13n, P2(Maybe<Maybe<Bk.Term>>), y,
        u => walk.pair(r0, Bk.Term.Mat{k, h, m}, e0, Con{El.Arg{p, u}, rest}),
        u => walk.leaf_p(r0, Bk.Term.Mat{k, h, m}, e0, Con{El.Arg{p, u}, rest}),
        _ => pr => Eq2(Maybe<Maybe<Bk.Term>>, pr),
        +u => other(r0, Bk.Term.Mat{k, h, m}, e0, Con{El.Arg{p, u}, rest}),
        {==},
        +k2 =>
          %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r0, k2), Pm.Ren.name(r0, k)), Sd.Name.is_eq(k2, k), N.inj(r0, ok0, k2, k)) : {El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(_, El.Eval.walk(Pm.Term.ren(r0, h), T.Env.ren(r0, e0), T.Args.ren(r0, rest)), El.Eval.walk(Pm.Term.ren(r0, m), T.Env.ren(r0, e0), T.Args.ren(r0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) == T.Mmt.ren(r0, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e0, rest), El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r0, h), T.Env.ren(r0, e0), T.Args.ren(r0, rest)), T.Mmt.ren(r0, El.Eval.walk(h, e0, rest)), ihh(r0, ok0, e0, rest)) : {El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), _, El.Eval.walk(Pm.Term.ren(r0, m), T.Env.ren(r0, e0), T.Args.ren(r0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) == T.Mmt.ren(r0, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e0, rest), El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r0, m), T.Env.ren(r0, e0), T.Args.ren(r0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})), T.Mmt.ren(r0, El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})), ihm(r0, ok0, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})) : {El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), T.Mmt.ren(r0, El.Eval.walk(h, e0, rest)), _)) == T.Mmt.ren(r0, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e0, rest), El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk.pick(Sd.Name.is_eq(k2, k), T.Mmt.ren(r0, El.Eval.walk(h, e0, rest)), T.Mmt.ren(r0, El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest}))), T.Mmt.ren(r0, El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e0, rest), El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest}))), walk.pick.ren(Sd.Name.is_eq(k2, k), r0, El.Eval.walk(h, e0, rest), El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest}))) : {El.Eval.walk.if(El.Quan.live(p), _) == T.Mmt.ren(r0, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e0, rest), El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
          walk.if.ren(El.Quan.live(p), r0, El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e0, rest), El.Eval.walk(m, e0, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest}))))

def walk.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  ih: @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, f, e0, xs0)),
  +r0: Pm.Ren, +ok0: N.Ok(r0), +e0: List<&2, Bk.Term>, +xs0: List<&2, El.Arg>) -> Eq2(Maybe<Maybe<Bk.Term>>, walk.pair(r0, Bk.Term.App{q, f, x}, e0, xs0)):
  Vt.term.at.f(0n, P2(Maybe<Maybe<Bk.Term>>), x,
    u => walk.pair(r0, Bk.Term.App{q, f, u}, e0, xs0),
    u => walk.leaf_p(r0, Bk.Term.App{q, f, u}, e0, xs0),
    _ => p => Eq2(Maybe<Maybe<Bk.Term>>, p),
    +u => other(r0, Bk.Term.App{q, f, u}, e0, xs0),
    {==},
    +i2 =>
      %Equal.sym(Bk.Term, El.Term.head(Pm.Term.ren(r0, f)), Pm.Term.ren(r0, El.Term.head(f)), Equal.sym(Bk.Term, Pm.Term.ren(r0, El.Term.head(f)), El.Term.head(Pm.Term.ren(r0, f)), T.head(r0, f))) : {El.Eval.walk.app(El.Term.takes(_), El.Eval.walk(Pm.Term.ren(r0, f), T.Env.ren(r0, e0), Con{El.Arg{q, El.Env.sub(T.Env.ren(r0, e0), i2)}, T.Args.ren(r0, xs0)}), El.Term.spine(T.Args.ren(r0, xs0), El.Term.subst(Pm.Term.ren(r0, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r0, e0), 0n))) == T.Mmt.ren(r0, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0}), El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)))) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, El.Term.takes(Pm.Term.ren(r0, El.Term.head(f))), El.Term.takes(El.Term.head(f)), T.takes(r0, El.Term.head(f))) : {El.Eval.walk.app(_, El.Eval.walk(Pm.Term.ren(r0, f), T.Env.ren(r0, e0), Con{El.Arg{q, El.Env.sub(T.Env.ren(r0, e0), i2)}, T.Args.ren(r0, xs0)}), El.Term.spine(T.Args.ren(r0, xs0), El.Term.subst(Pm.Term.ren(r0, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r0, e0), 0n))) == T.Mmt.ren(r0, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0}), El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)))) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bk.Term, El.Env.sub(T.Env.ren(r0, e0), i2), Pm.Term.ren(r0, El.Env.sub(e0, i2)), Equal.sym(Bk.Term, Pm.Term.ren(r0, El.Env.sub(e0, i2)), El.Env.sub(T.Env.ren(r0, e0), i2), T.sub(r0, e0, i2))) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(Pm.Term.ren(r0, f), T.Env.ren(r0, e0), Con{El.Arg{q, _}, T.Args.ren(r0, xs0)}), El.Term.spine(T.Args.ren(r0, xs0), El.Term.subst(Pm.Term.ren(r0, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r0, e0), 0n))) == T.Mmt.ren(r0, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0}), El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)))) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r0, f), T.Env.ren(r0, e0), T.Args.ren(r0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0})), T.Mmt.ren(r0, El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0})), ih(r0, ok0, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0})) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), _, El.Term.spine(T.Args.ren(r0, xs0), El.Term.subst(Pm.Term.ren(r0, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r0, e0), 0n))) == T.Mmt.ren(r0, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0}), El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)))) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bk.Term, El.Term.subst(Pm.Term.ren(r0, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r0, e0), 0n), Pm.Term.ren(r0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)), Equal.sym(Bk.Term, Pm.Term.ren(r0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)), El.Term.subst(Pm.Term.ren(r0, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r0, e0), 0n), T.subst(r0, Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n))) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), T.Mmt.ren(r0, El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0})), El.Term.spine(T.Args.ren(r0, xs0), _)) == T.Mmt.ren(r0, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0}), El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)))) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bk.Term, El.Term.spine(T.Args.ren(r0, xs0), Pm.Term.ren(r0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n))), Pm.Term.ren(r0, El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n))), Equal.sym(Bk.Term, Pm.Term.ren(r0, El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n))), El.Term.spine(T.Args.ren(r0, xs0), Pm.Term.ren(r0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n))), T.spine(r0, xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)))) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), T.Mmt.ren(r0, El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0})), _) == T.Mmt.ren(r0, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0}), El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n)))) : Maybe<Maybe<Bk.Term>>}
      walk.app.ren(El.Term.takes(El.Term.head(f)), r0, El.Eval.walk(f, e0, Con{El.Arg{q, El.Env.sub(e0, i2)}, xs0}), El.Term.spine(xs0, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e0, 0n))))

# FACT
def walk(+r: Pm.Ren, +ok: N.Ok(r), t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Pm.Term.ren(r, t), T.Env.ren(r, e), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.walk(t, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  Vt.term.walk_ind(
    ~(@+r0: Pm.Ren -> @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> P2(Maybe<Maybe<Bk.Term>>)),
    ~(u => +r0 => +e0 => +xs0 => walk.pair(r0, u, e0, xs0)),
    ~(u => +r0 => +e0 => +xs0 => walk.leaf_p(r0, u, e0, xs0)),
    ~(_ => f0 => @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+e0: List<&2, Bk.Term> -> @+xs0: List<&2, El.Arg> -> Eq2(Maybe<Maybe<Bk.Term>>, f0(r0, e0, xs0))),
    ~(+u => +r0 => +_ => +e0 => +xs0 => other(r0, u, e0, xs0)),
    ~{==},
    ~(+q => +f => ih => +r0 => +ok0 => +e0 => +xs0 => walk.lam(q, f, ih, r0, ok0, e0, xs0)),
    ~walk.app,
    ~(+h => ih => +r0 => +ok0 => +e0 => +xs0 => walk.prj(h, ih, r0, ok0, e0, xs0)),
    ~(+k => +h => +m => ihh => ihm => +r0 => +ok0 => +e0 => +xs0 => walk.mat(k, h, m, ihh, ihm, r0, ok0, e0, xs0)),
    ~(+r0 => +_ => +e0 => +xs0 => other(r0, Bk.Term.Efq{}, e0, xs0)),
    t)(r, ok, e, xs)

def cw.def(+r: Pm.Ren, +ok: N.Ok(r), m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>) -> {El.Eval.callWalk.def(T.Mdef.ren(r, m), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.def(m, xs)) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{+n, +T0, +v, +o}}:
      walk(r, ok, v, Nil{}, xs)

def cw.head(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, h0: Bk.Term, +xs: List<&2, El.Arg>) -> {El.Eval.callWalk.head(T.Defs.ren(r, ds), Pm.Term.ren(r, h0), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.head(ds, h0, xs)) : Maybe<Maybe<Bk.Term>>}:
  Vt.term.at.f(1n, P2(Maybe<Maybe<Bk.Term>>), h0,
    u => Tuple{El.Eval.callWalk.head(T.Defs.ren(r, ds), Pm.Term.ren(r, u), T.Args.ren(r, xs)), T.Mmt.ren(r, El.Eval.callWalk.head(ds, u, xs))},
    _ => Tuple{None{}, None{}},
    _ => p => Eq2(Maybe<Maybe<Bk.Term>>, p),
    _ => {==},
    {==},
    +k =>
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(T.Defs.ren(r, ds), Pm.Ren.name(r, k)), T.Mdef.ren(r, El.Book.get(ds, k)), T.get(r, ok, ds, k)) : {El.Eval.callWalk.def(_, T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.def(El.Book.get(ds, k), xs)) : Maybe<Maybe<Bk.Term>>}
      cw.def(r, ok, El.Book.get(ds, k), xs))

# FACT
def callWalk(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {El.Eval.callWalk(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mmt.ren(r, El.Eval.callWalk(ds, t)) : Maybe<Maybe<Bk.Term>>}:
  %T.head(r, t) : {El.Eval.callWalk.head(T.Defs.ren(r, ds), _, El.Term.args(Pm.Term.ren(r, t), Nil{})) == T.Mmt.ren(r, El.Eval.callWalk(ds, t)) : Maybe<Maybe<Bk.Term>>}
  %T.args(r, t, Nil{}) : {El.Eval.callWalk.head(T.Defs.ren(r, ds), Pm.Term.ren(r, El.Term.head(t)), _) == T.Mmt.ren(r, El.Eval.callWalk(ds, t)) : Maybe<Maybe<Bk.Term>>}
  cw.head(r, ok, ds, El.Term.head(t), El.Term.args(t, Nil{}))

def waits.ren(+r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> {El.Eval.waits(T.Mmt.ren(r, m)) == El.Eval.waits(m) : Bool}:
  match m:
    case Some{None{}}:
      {==}
    case Some{Some{_}}:
      {==}
    case None{}:
      {==}

def vals.app.ren(b: Bool, +r: Pm.Ren, +c: Bool, m: Maybe<Maybe<Bk.Term>>) -> {El.Eval.vals.app(b, c, T.Mmt.ren(r, m)) == El.Eval.vals.app(b, c, m) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, El.Eval.waits(T.Mmt.ren(r, m)), El.Eval.waits(m), waits.ren(r, m)) : {Bool.and(c, _) == Bool.and(c, El.Eval.waits(m)) : Bool}
      {==}

def vals.ref.ren(b: Bool, +r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> {El.Eval.vals.ref(b, T.Mmt.ren(r, m)) == El.Eval.vals.ref(b, m) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      waits.ren(r, m)

def vals.tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  iha: @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+ds0: List<&2, Bk.Def> -> @+a0: Bool -> {El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a), a0) == El.Eval.vals(ds0, a, a0) : Bool},
  ihb: @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+ds0: List<&2, Bk.Def> -> @+a0: Bool -> {El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b), a0) == El.Eval.vals(ds0, b, a0) : Bool},
  +r0: Pm.Ren, +ok0: N.Ok(r0), +ds0: List<&2, Bk.Def>, a0: Bool) ->
  {El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, Bk.Term.Tup{q, a, b}), a0) == El.Eval.vals(ds0, Bk.Term.Tup{q, a, b}, a0) : Bool}:
  match a0:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a), False{}), El.Eval.vals(ds0, a, False{}), iha(r0, ok0, ds0, False{})) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b), False{})) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, a, False{})), El.Eval.vals(ds0, b, False{})) : Bool}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b), False{}), El.Eval.vals(ds0, b, False{}), ihb(r0, ok0, ds0, False{})) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, a, False{})), _) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, a, False{})), El.Eval.vals(ds0, b, False{})) : Bool}
      {==}

# FACT
def vals(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term, +as_args: Bool) ->
  {El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, t), as_args) == El.Eval.vals(ds, t, as_args) : Bool}:
  Vt.term.vals_ind(
    ~(@+r0: Pm.Ren -> @+ds0: List<&2, Bk.Def> -> @+a0: Bool -> P2(Bool)),
    ~(u => +r0 => +ds0 => +a0 => Tuple{El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, u), a0), El.Eval.vals(ds0, u, a0)}),
    ~(u => +r0 => +_ => +a0 => Tuple{El.Eval.vals.other(a0, El.Term.is_former(Pm.Term.ren(r0, u))), El.Eval.vals.other(a0, El.Term.is_former(u))}),
    ~(_ => f0 => @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+ds0: List<&2, Bk.Def> -> @+a0: Bool -> Eq2(Bool, f0(r0, ds0, a0))),
    ~(+u => +r0 => +_ => +_ => +a0 => Equal.cong(Bool, Bool, b => El.Eval.vals.other(a0, b), El.Term.is_former(Pm.Term.ren(r0, u)), El.Term.is_former(u), T.is_former(r0, u))),
    ~{==},
    ~(+k => +r0 => +ok0 => +ds0 => +a0 =>
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T.Defs.ren(r0, ds0), Bk.Term.Ref{Pm.Ren.name(r0, k)}), T.Mmt.ren(r0, El.Eval.callWalk(ds0, Bk.Term.Ref{k})), callWalk(r0, ok0, ds0, Bk.Term.Ref{k})) : {El.Eval.vals.ref(a0, _) == El.Eval.vals.ref(a0, El.Eval.callWalk(ds0, Bk.Term.Ref{k})) : Bool}
      vals.ref.ren(a0, r0, El.Eval.callWalk(ds0, Bk.Term.Ref{k}))),
    ~(+q => +f => +x => ihf => ihx => +r0 => +ok0 => +ds0 => +a0 =>
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, f), True{}), El.Eval.vals(ds0, f, True{}), ihf(r0, ok0, ds0, True{})) : {El.Eval.vals.app(a0, Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x), False{}))), El.Eval.callWalk(T.Defs.ren(r0, ds0), Bk.Term.App{q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x)})) == El.Eval.vals.app(a0, Bool.and(El.Eval.vals(ds0, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, x, False{}))), El.Eval.callWalk(ds0, Bk.Term.App{q, f, x})) : Bool}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x), False{}), El.Eval.vals(ds0, x, False{}), ihx(r0, ok0, ds0, False{})) : {El.Eval.vals.app(a0, Bool.and(El.Eval.vals(ds0, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), El.Eval.callWalk(T.Defs.ren(r0, ds0), Bk.Term.App{q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x)})) == El.Eval.vals.app(a0, Bool.and(El.Eval.vals(ds0, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, x, False{}))), El.Eval.callWalk(ds0, Bk.Term.App{q, f, x})) : Bool}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T.Defs.ren(r0, ds0), Bk.Term.App{q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x)}), T.Mmt.ren(r0, El.Eval.callWalk(ds0, Bk.Term.App{q, f, x})), callWalk(r0, ok0, ds0, Bk.Term.App{q, f, x})) : {El.Eval.vals.app(a0, Bool.and(El.Eval.vals(ds0, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, x, False{}))), _) == El.Eval.vals.app(a0, Bool.and(El.Eval.vals(ds0, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, x, False{}))), El.Eval.callWalk(ds0, Bk.Term.App{q, f, x})) : Bool}
      vals.app.ren(a0, r0, Bool.and(El.Eval.vals(ds0, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds0, x, False{}))), El.Eval.callWalk(ds0, Bk.Term.App{q, f, x}))),
    ~(+q => +a => +b => iha => ihb => +r0 => +ok0 => +ds0 => +a0 => vals.tup(q, a, b, iha, ihb, r0, ok0, ds0, a0)),
    t)(r, ok, ds, as_args)

def call.if.ren(c: Bool, +r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> {El.Eval.call.if(c, T.Mmt.ren(r, m)) == T.Mt.ren(r, El.Eval.call.if(c, m)) : Maybe<Bk.Term>}:
  match c m:
    case True{} Some{Some{_}}:
      {==}
    case True{} Some{None{}}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

# FACT
def call(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {El.Eval.call(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mt.ren(r, El.Eval.call(ds, t)) : Maybe<Bk.Term>}:
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, t), True{}), El.Eval.vals(ds, t, True{}), vals(r, ok, ds, t, True{})) : {El.Eval.call.if(_, El.Eval.callWalk(T.Defs.ren(r, ds), Pm.Term.ren(r, t))) == T.Mt.ren(r, El.Eval.call(ds, t)) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T.Defs.ren(r, ds), Pm.Term.ren(r, t)), T.Mmt.ren(r, El.Eval.callWalk(ds, t)), callWalk(r, ok, ds, t)) : {El.Eval.call.if(El.Eval.vals(ds, t, True{}), _) == T.Mt.ren(r, El.Eval.call(ds, t)) : Maybe<Bk.Term>}
  call.if.ren(El.Eval.vals(ds, t, True{}), r, El.Eval.callWalk(ds, t))

def redex.if.ren(c: Bool, +r: Pm.Ren, u: Bk.Term) -> {El.Eval.redex.if(c, Pm.Term.ren(r, u)) == T.Mt.ren(r, El.Eval.redex.if(c, u)) : Maybe<Bk.Term>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.ren(c: Bool, +r: Pm.Ren, a: Bk.Term, b: Bk.Term) -> {El.Eval.redex.pick(c, Pm.Term.ren(r, a), Pm.Term.ren(r, b)) == Pm.Term.ren(r, El.Eval.redex.pick(c, a, b)) : Bk.Term}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT
def redex(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term) ->
  {El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, f), Pm.Term.ren(r, x)) == T.Mt.ren(r, El.Eval.redex(ds, q, f, x)) : Maybe<Bk.Term>}:
  Vt.term.at.redex(P2(Maybe<Bk.Term>), f,
    u => Tuple{El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, u), Pm.Term.ren(r, x)), T.Mt.ren(r, El.Eval.redex(ds, q, u, x))},
    u => Tuple{El.Eval.call(T.Defs.ren(r, ds), Pm.Term.ren(r, Bk.Term.App{q, u, x})), T.Mt.ren(r, El.Eval.call(ds, Bk.Term.App{q, u, x}))},
    _ => p => Eq2(Maybe<Bk.Term>, p),
    +u => call(r, ok, ds, Bk.Term.App{q, u, x}),
    {==},
    +q1 => +f1 =>
      %Equal.sym(Bool, El.Quan.binds(q1, q, Pm.Term.ren(r, x)), El.Quan.binds(q1, q, x), binds.ren(r, q1, q, x)) : {El.Eval.redex.if(_, El.Term.inst(Pm.Term.ren(r, f1), Pm.Term.ren(r, x))) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.binds(q1, q, x), El.Term.inst(f1, x))) : Maybe<Bk.Term>}
      %T.inst(r, f1, x) : {El.Eval.redex.if(El.Quan.binds(q1, q, x), _) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.binds(q1, q, x), El.Term.inst(f1, x))) : Maybe<Bk.Term>}
      redex.if.ren(El.Quan.binds(q1, q, x), r, El.Term.inst(f1, x)),
    +h1 =>
      Vt.term.at.f(10n, P2(Maybe<Bk.Term>), x,
        u => Tuple{El.Eval.redex(T.Defs.ren(r, ds), q, Bk.Term.Prj{Pm.Term.ren(r, h1)}, Pm.Term.ren(r, u)), T.Mt.ren(r, El.Eval.redex(ds, q, Bk.Term.Prj{h1}, u))},
        u => Tuple{El.Eval.call(T.Defs.ren(r, ds), Pm.Term.ren(r, Bk.Term.App{q, Bk.Term.Prj{h1}, u})), T.Mt.ren(r, El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Prj{h1}, u}))},
        _ => p => Eq2(Maybe<Bk.Term>, p),
        +u => call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, u}),
        {==},
        +q2 => +a2 => +b2 =>
          redex.if.ren(El.Quan.live(q), r, Bk.Term.App{q, Bk.Term.App{El.Quan.fld(q2, q), h1, a2}, b2})),
    +k1 => +h1 => +m1 =>
      Vt.term.at.f(13n, P2(Maybe<Bk.Term>), x,
        u => Tuple{El.Eval.redex(T.Defs.ren(r, ds), q, Bk.Term.Mat{Pm.Ren.name(r, k1), Pm.Term.ren(r, h1), Pm.Term.ren(r, m1)}, Pm.Term.ren(r, u)), T.Mt.ren(r, El.Eval.redex(ds, q, Bk.Term.Mat{k1, h1, m1}, u))},
        u => Tuple{El.Eval.call(T.Defs.ren(r, ds), Pm.Term.ren(r, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, u})), T.Mt.ren(r, El.Eval.call(ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, u}))},
        _ => p => Eq2(Maybe<Bk.Term>, p),
        +u => call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, u}),
        {==},
        +k2 =>
          %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k2), Pm.Ren.name(r, k1)), Sd.Name.is_eq(k2, k1), N.inj(r, ok, k2, k1)) : {El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(_, Pm.Term.ren(r, h1), Pm.Term.ren(r, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))) : Maybe<Bk.Term>}
          %Equal.sym(Bk.Term, El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), Pm.Term.ren(r, h1), Pm.Term.ren(r, Bk.Term.App{q, m1, Bk.Term.Lab{k2}})), Pm.Term.ren(r, El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}})), pick.ren(Sd.Name.is_eq(k2, k1), r, h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}})) : {El.Eval.redex.if(El.Quan.live(q), _) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))) : Maybe<Bk.Term>}
          redex.if.ren(El.Quan.live(q), r, El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))))

def qeq(+r: Pm.Ren, +ok: N.Ok(r), +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +hn: {Pm.Names.has(Pm.Ren.kept(), n) == True{} : Bool}) ->
  {Sd.Name.is_eq(Pm.Ren.name(r, k), n) == Sd.Name.is_eq(k, n) : Bool}:
  %N.kept(r, ok, n, hn) : {Sd.Name.is_eq(Pm.Ren.name(r, k), _) == Sd.Name.is_eq(k, n) : Bool}
  N.inj(r, ok, k, n)

def read.ren(+r: Pm.Ren, +ok: N.Ok(r), +k: List<&2, Word(8n)>) -> {El.Quan.read(Pm.Ren.name(r, k)) == El.Quan.read(k) : Maybe<Bk.Quan>}:
  %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k), El.Quan.name(Bk.Quan.Q0{})), Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q0{})), qeq(r, ok, k, El.Quan.name(Bk.Quan.Q0{}), {==})) : {El.Quan.read.if(_, Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(Pm.Ren.name(r, k), El.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{}, El.Quan.read.if(Sd.Name.is_eq(Pm.Ren.name(r, k), El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{}))) == El.Quan.read(k) : Maybe<Bk.Quan>}
  %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k), El.Quan.name(Bk.Quan.Q1{})), Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q1{})), qeq(r, ok, k, El.Quan.name(Bk.Quan.Q1{}), {==})) : {El.Quan.read.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q0{})), Bk.Quan.Q0{}, El.Quan.read.if(_, Bk.Quan.Q1{}, El.Quan.read.if(Sd.Name.is_eq(Pm.Ren.name(r, k), El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{}))) == El.Quan.read(k) : Maybe<Bk.Quan>}
  %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k), El.Quan.name(Bk.Quan.Q2{})), Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q2{})), qeq(r, ok, k, El.Quan.name(Bk.Quan.Q2{}), {==})) : {El.Quan.read.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q0{})), Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(k, El.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{}, El.Quan.read.if(_, Bk.Quan.Q2{}, None{}))) == El.Quan.read(k) : Maybe<Bk.Quan>}
  {==}

def qname.kept(q: Bk.Quan) -> {Pm.Names.has(Pm.Ren.kept(), El.Quan.name(q)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def meet.of.ren(+r: Pm.Ren, +ok: N.Ok(r), i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>) -> {El.Eval.meet.of(i, j) == T.Mt.ren(r, El.Eval.meet.of(i, j)) : Maybe<Bk.Term>}:
  match i j:
    case Some{+p} Some{+q}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, El.Quan.name(El.Quan.min(p, q))), El.Quan.name(El.Quan.min(p, q)), N.kept(r, ok, El.Quan.name(El.Quan.min(p, q)), qname.kept(El.Quan.min(p, q)))) : {Some{Bk.Term.Lab{El.Quan.name(El.Quan.min(p, q))}} == Some{Bk.Term.Lab{_}} : Maybe<Bk.Term>}
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

# FACT
def meet(+r: Pm.Ren, +ok: N.Ok(r), a: Bk.Term, b: Bk.Term) ->
  {El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b)) == T.Mt.ren(r, El.Eval.meet(a, b)) : Maybe<Bk.Term>}:
  Vt.term.at.f(13n, P2(Maybe<Bk.Term>), a,
    u => Tuple{El.Eval.meet(Pm.Term.ren(r, u), Pm.Term.ren(r, b)), T.Mt.ren(r, El.Eval.meet(u, b))},
    _ => Tuple{None{}, None{}},
    _ => p => Eq2(Maybe<Bk.Term>, p),
    _ => {==},
    {==},
    +k1 =>
      Vt.term.at.f(13n, P2(Maybe<Bk.Term>), b,
        u => Tuple{El.Eval.meet(Bk.Term.Lab{Pm.Ren.name(r, k1)}, Pm.Term.ren(r, u)), T.Mt.ren(r, El.Eval.meet(Bk.Term.Lab{k1}, u))},
        _ => Tuple{None{}, None{}},
        _ => p => Eq2(Maybe<Bk.Term>, p),
        _ => {==},
        {==},
        +k2 =>
          %Equal.sym(Maybe<Bk.Quan>, El.Quan.read(Pm.Ren.name(r, k1)), El.Quan.read(k1), read.ren(r, ok, k1)) : {El.Eval.meet.of(_, El.Quan.read(Pm.Ren.name(r, k2))) == T.Mt.ren(r, El.Eval.meet.of(El.Quan.read(k1), El.Quan.read(k2))) : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Quan>, El.Quan.read(Pm.Ren.name(r, k2)), El.Quan.read(k2), read.ren(r, ok, k2)) : {El.Eval.meet.of(El.Quan.read(k1), _) == T.Mt.ren(r, El.Eval.meet.of(El.Quan.read(k1), El.Quan.read(k2))) : Maybe<Bk.Term>}
          meet.of.ren(r, ok, El.Quan.read(k1), El.Quan.read(k2))))

def step.app.ren(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, lv: Bool, sx: Maybe<Bk.Term>, vx: Bool, rd: Maybe<Bk.Term>, +r: Pm.Ren) ->
  {El.Eval.step.app(q, Pm.Term.ren(r, f), Pm.Term.ren(r, x), T.Mt.ren(r, sf), vf, lv, T.Mt.ren(r, sx), vx, T.Mt.ren(r, rd)) == T.Mt.ren(r, El.Eval.step.app(q, f, x, sf, vf, lv, sx, vx, rd)) : Maybe<Bk.Term>}:
  match sf:
    case Some{_}:
      {==}
    case None{}:
      match vf:
        case False{}:
          {==}
        case True{}:
          match lv:
            case False{}:
              {==}
            case True{}:
              match sx:
                case Some{_}:
                  {==}
                case None{}:
                  match vx:
                    case True{}:
                      {==}
                    case False{}:
                      {==}

def unlet.ren(c: Bool, +r: Pm.Ren, f: Bk.Term, v: Bk.Term) -> {El.Eval.step.unlet(c, Pm.Term.ren(r, f), Pm.Term.ren(r, v)) == T.Mt.ren(r, El.Eval.step.unlet(c, f, v)) : Maybe<Bk.Term>}:
  match c:
    case True{}:
      %T.inst(r, f, v) : {Some{_} == T.Mt.ren(r, Some{El.Term.inst(f, v)}) : Maybe<Bk.Term>}
      {==}
    case False{}:
      {==}

def step.let.ren(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, lv: Bool, sv: Maybe<Bk.Term>, vv: Bool, +c: Bool, +r: Pm.Ren) ->
  {El.Eval.step.let(q, Pm.Term.ren(r, v), Pm.Term.ren(r, f), lv, T.Mt.ren(r, sv), vv, c) == T.Mt.ren(r, El.Eval.step.let(q, v, f, lv, sv, vv, c)) : Maybe<Bk.Term>}:
  match lv:
    case False{}:
      unlet.ren(c, r, f, v)
    case True{}:
      match sv:
        case Some{_}:
          {==}
        case None{}:
          match vv:
            case True{}:
              unlet.ren(c, r, f, v)
            case False{}:
              {==}

def tup_b.ren(+q: Bk.Quan, +a: Bk.Term, sb: Maybe<Bk.Term>, +r: Pm.Ren) -> {El.Eval.step.tup_b(q, Pm.Term.ren(r, a), T.Mt.ren(r, sb)) == T.Mt.ren(r, El.Eval.step.tup_b(q, a, sb)) : Maybe<Bk.Term>}:
  match sb:
    case Some{_}:
      {==}
    case None{}:
      {==}

def step.tup.ren(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, lv: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, +r: Pm.Ren) ->
  {El.Eval.step.tup(q, Pm.Term.ren(r, a), Pm.Term.ren(r, b), lv, T.Mt.ren(r, sa), va, T.Mt.ren(r, sb)) == T.Mt.ren(r, El.Eval.step.tup(q, a, b, lv, sa, va, sb)) : Maybe<Bk.Term>}:
  match lv:
    case False{}:
      tup_b.ren(q, a, sb, r)
    case True{}:
      match sa:
        case Some{_}:
          {==}
        case None{}:
          match va:
            case True{}:
              tup_b.ren(q, a, sb, r)
            case False{}:
              {==}

def cast.ren(+r: Pm.Ren, e: Bk.Term, +f: Bk.Term) -> {El.Eval.step.cast(Pm.Term.ren(r, e), Pm.Term.ren(r, f)) == T.Mt.ren(r, El.Eval.step.cast(e, f)) : Maybe<Bk.Term>}:
  Vt.term.at.f(17n, P2(Maybe<Bk.Term>), e,
    u => Tuple{El.Eval.step.cast(Pm.Term.ren(r, u), Pm.Term.ren(r, f)), T.Mt.ren(r, El.Eval.step.cast(u, f))},
    _ => Tuple{None{}, None{}},
    _ => p => Eq2(Maybe<Bk.Term>, p),
    _ => {==},
    {==},
    {==})

def step.rwt.ren(+e: Bk.Term, +P: Bk.Term, +f: Bk.Term, se: Maybe<Bk.Term>, ve: Bool, +r: Pm.Ren) ->
  {El.Eval.step.rwt(Pm.Term.ren(r, e), Pm.Term.ren(r, P), Pm.Term.ren(r, f), T.Mt.ren(r, se), ve) == T.Mt.ren(r, El.Eval.step.rwt(e, P, f, se, ve)) : Maybe<Bk.Term>}:
  match se:
    case Some{_}:
      {==}
    case None{}:
      match ve:
        case True{}:
          cast.ren(r, e, f)
        case False{}:
          {==}

def step.min.ren(+a: Bk.Term, +b: Bk.Term, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool, m: Maybe<Bk.Term>, +r: Pm.Ren) ->
  {El.Eval.step.min(Pm.Term.ren(r, a), Pm.Term.ren(r, b), T.Mt.ren(r, sa), va, T.Mt.ren(r, sb), vb, T.Mt.ren(r, m)) == T.Mt.ren(r, El.Eval.step.min(a, b, sa, va, sb, vb, m)) : Maybe<Bk.Term>}:
  match sa:
    case Some{_}:
      {==}
    case None{}:
      match va:
        case False{}:
          {==}
        case True{}:
          match sb:
            case Some{_}:
              {==}
            case None{}:
              match vb:
                case True{}:
                  {==}
                case False{}:
                  {==}

def StepG(u: Bk.Term) -> Type:
  @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+ds0: List<&2, Bk.Def> -> {El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, u)) == T.Mt.ren(r0, El.Eval.step(ds0, u)) : Maybe<Bk.Term>}

def step.c_let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, ihv: StepG(v), +r0: Pm.Ren, +ok0: N.Ok(r0), +ds0: List<&2, Bk.Def>) ->
  {El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, Bk.Term.Let{q, v, f})) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Let{q, v, f})) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, v)), T.Mt.ren(r0, El.Eval.step(ds0, v)), ihv(r0, ok0, ds0)) : {El.Eval.step.let(q, Pm.Term.ren(r0, v), Pm.Term.ren(r0, f), El.Quan.live(q), _, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, v), False{}), El.Quan.fits(q, Pm.Term.ren(r0, v))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Let{q, v, f})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, v), False{}), El.Eval.vals(ds0, v, False{}), vals(r0, ok0, ds0, v, False{})) : {El.Eval.step.let(q, Pm.Term.ren(r0, v), Pm.Term.ren(r0, f), El.Quan.live(q), T.Mt.ren(r0, El.Eval.step(ds0, v)), _, El.Quan.fits(q, Pm.Term.ren(r0, v))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Let{q, v, f})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.fits(q, Pm.Term.ren(r0, v)), El.Quan.fits(q, v), fits.ren(r0, q, v)) : {El.Eval.step.let(q, Pm.Term.ren(r0, v), Pm.Term.ren(r0, f), El.Quan.live(q), T.Mt.ren(r0, El.Eval.step(ds0, v)), El.Eval.vals(ds0, v, False{}), _) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Let{q, v, f})) : Maybe<Bk.Term>}
  step.let.ren(q, v, f, El.Quan.live(q), El.Eval.step(ds0, v), El.Eval.vals(ds0, v, False{}), El.Quan.fits(q, v), r0)

def step.c_min(+a: Bk.Term, +b: Bk.Term, iha: StepG(a), ihb: StepG(b), +r0: Pm.Ren, +ok0: N.Ok(r0), +ds0: List<&2, Bk.Def>) ->
  {El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, Bk.Term.Min{a, b})) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a)), T.Mt.ren(r0, El.Eval.step(ds0, a)), iha(r0, ok0, ds0)) : {El.Eval.step.min(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), _, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a), False{}), El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b)), El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b), False{}), El.Eval.meet(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a), False{}), El.Eval.vals(ds0, a, False{}), vals(r0, ok0, ds0, a, False{})) : {El.Eval.step.min(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), T.Mt.ren(r0, El.Eval.step(ds0, a)), _, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b)), El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b), False{}), El.Eval.meet(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b)), T.Mt.ren(r0, El.Eval.step(ds0, b)), ihb(r0, ok0, ds0)) : {El.Eval.step.min(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), T.Mt.ren(r0, El.Eval.step(ds0, a)), El.Eval.vals(ds0, a, False{}), _, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b), False{}), El.Eval.meet(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b), False{}), El.Eval.vals(ds0, b, False{}), vals(r0, ok0, ds0, b, False{})) : {El.Eval.step.min(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), T.Mt.ren(r0, El.Eval.step(ds0, a)), El.Eval.vals(ds0, a, False{}), T.Mt.ren(r0, El.Eval.step(ds0, b)), _, El.Eval.meet(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.meet(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b)), T.Mt.ren(r0, El.Eval.meet(a, b)), meet(r0, ok0, a, b)) : {El.Eval.step.min(Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), T.Mt.ren(r0, El.Eval.step(ds0, a)), El.Eval.vals(ds0, a, False{}), T.Mt.ren(r0, El.Eval.step(ds0, b)), El.Eval.vals(ds0, b, False{}), _) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
  step.min.ren(a, b, El.Eval.step(ds0, a), El.Eval.vals(ds0, a, False{}), El.Eval.step(ds0, b), El.Eval.vals(ds0, b, False{}), El.Eval.meet(a, b), r0)

def step.c_app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, ihf: StepG(f), ihx: StepG(x), +r0: Pm.Ren, +ok0: N.Ok(r0), +ds0: List<&2, Bk.Def>) ->
  {El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, Bk.Term.App{q, f, x})) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, f)), T.Mt.ren(r0, El.Eval.step(ds0, f)), ihf(r0, ok0, ds0)) : {El.Eval.step.app(q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x), _, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, f), False{}), El.Quan.live(q), El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x)), El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x), False{}), El.Eval.redex(T.Defs.ren(r0, ds0), q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, f), False{}), El.Eval.vals(ds0, f, False{}), vals(r0, ok0, ds0, f, False{})) : {El.Eval.step.app(q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x), T.Mt.ren(r0, El.Eval.step(ds0, f)), _, El.Quan.live(q), El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x)), El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x), False{}), El.Eval.redex(T.Defs.ren(r0, ds0), q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x)), T.Mt.ren(r0, El.Eval.step(ds0, x)), ihx(r0, ok0, ds0)) : {El.Eval.step.app(q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x), T.Mt.ren(r0, El.Eval.step(ds0, f)), El.Eval.vals(ds0, f, False{}), El.Quan.live(q), _, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x), False{}), El.Eval.redex(T.Defs.ren(r0, ds0), q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, x), False{}), El.Eval.vals(ds0, x, False{}), vals(r0, ok0, ds0, x, False{})) : {El.Eval.step.app(q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x), T.Mt.ren(r0, El.Eval.step(ds0, f)), El.Eval.vals(ds0, f, False{}), El.Quan.live(q), T.Mt.ren(r0, El.Eval.step(ds0, x)), _, El.Eval.redex(T.Defs.ren(r0, ds0), q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.redex(T.Defs.ren(r0, ds0), q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x)), T.Mt.ren(r0, El.Eval.redex(ds0, q, f, x)), redex(r0, ok0, ds0, q, f, x)) : {El.Eval.step.app(q, Pm.Term.ren(r0, f), Pm.Term.ren(r0, x), T.Mt.ren(r0, El.Eval.step(ds0, f)), El.Eval.vals(ds0, f, False{}), El.Quan.live(q), T.Mt.ren(r0, El.Eval.step(ds0, x)), El.Eval.vals(ds0, x, False{}), _) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
  step.app.ren(q, f, x, El.Eval.step(ds0, f), El.Eval.vals(ds0, f, False{}), El.Quan.live(q), El.Eval.step(ds0, x), El.Eval.vals(ds0, x, False{}), El.Eval.redex(ds0, q, f, x), r0)

def step.c_tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, iha: StepG(a), ihb: StepG(b), +r0: Pm.Ren, +ok0: N.Ok(r0), +ds0: List<&2, Bk.Def>) ->
  {El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, Bk.Term.Tup{q, a, b})) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Tup{q, a, b})) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a)), T.Mt.ren(r0, El.Eval.step(ds0, a)), iha(r0, ok0, ds0)) : {El.Eval.step.tup(q, Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), El.Quan.live(q), _, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a), False{}), El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Tup{q, a, b})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, a), False{}), El.Eval.vals(ds0, a, False{}), vals(r0, ok0, ds0, a, False{})) : {El.Eval.step.tup(q, Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), El.Quan.live(q), T.Mt.ren(r0, El.Eval.step(ds0, a)), _, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b))) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Tup{q, a, b})) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, b)), T.Mt.ren(r0, El.Eval.step(ds0, b)), ihb(r0, ok0, ds0)) : {El.Eval.step.tup(q, Pm.Term.ren(r0, a), Pm.Term.ren(r0, b), El.Quan.live(q), T.Mt.ren(r0, El.Eval.step(ds0, a)), El.Eval.vals(ds0, a, False{}), _) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Tup{q, a, b})) : Maybe<Bk.Term>}
  step.tup.ren(q, a, b, El.Quan.live(q), El.Eval.step(ds0, a), El.Eval.vals(ds0, a, False{}), El.Eval.step(ds0, b), r0)

def step.c_rwt(+w: Bk.Term, +P: Bk.Term, +f: Bk.Term, ihw: StepG(w), +r0: Pm.Ren, +ok0: N.Ok(r0), +ds0: List<&2, Bk.Def>) ->
  {El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, Bk.Term.Rwt{w, P, f})) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Rwt{w, P, f})) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, w)), T.Mt.ren(r0, El.Eval.step(ds0, w)), ihw(r0, ok0, ds0)) : {El.Eval.step.rwt(Pm.Term.ren(r0, w), Pm.Term.ren(r0, P), Pm.Term.ren(r0, f), _, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, w), False{})) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Rwt{w, P, f})) : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, w), False{}), El.Eval.vals(ds0, w, False{}), vals(r0, ok0, ds0, w, False{})) : {El.Eval.step.rwt(Pm.Term.ren(r0, w), Pm.Term.ren(r0, P), Pm.Term.ren(r0, f), T.Mt.ren(r0, El.Eval.step(ds0, w)), _) == T.Mt.ren(r0, El.Eval.step(ds0, Bk.Term.Rwt{w, P, f})) : Maybe<Bk.Term>}
  step.rwt.ren(w, P, f, El.Eval.step(ds0, w), El.Eval.vals(ds0, w, False{}), r0)

# FACT
def step(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term) ->
  {El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mt.ren(r, El.Eval.step(ds, t)) : Maybe<Bk.Term>}:
  Vt.term.step_ind(
    ~(@+r0: Pm.Ren -> @+ds0: List<&2, Bk.Def> -> P2(Maybe<Bk.Term>)),
    ~(u => +r0 => +ds0 => Tuple{El.Eval.step(T.Defs.ren(r0, ds0), Pm.Term.ren(r0, u)), T.Mt.ren(r0, El.Eval.step(ds0, u))}),
    ~(_ => +_ => +_ => Tuple{None{}, None{}}),
    ~(_ => f0 => @+r0: Pm.Ren -> @+ok0: N.Ok(r0) -> @+ds0: List<&2, Bk.Def> -> Eq2(Maybe<Bk.Term>, f0(r0, ds0))),
    ~(_ => +_ => +_ => +_ => {==}),
    ~{==},
    ~(_ => +_ => +_ => +_ => {==}),
    ~(+k => +r0 => +ok0 => +ds0 => call(r0, ok0, ds0, Bk.Term.Ref{k})),
    ~(_ => _ => +_ => +_ => +_ => {==}),
    ~step.c_let,
    ~step.c_min,
    ~step.c_app,
    ~step.c_tup,
    ~step.c_rwt,
    t)(r, ok, ds)

# FACT: n steps of the swap are the swap of n steps
def run(n: Nat, +r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, x: Maybe<Bk.Term>) ->
  {El.Eval.run(n, T.Defs.ren(r, ds), T.Mt.ren(r, x)) == T.Mt.ren(r, El.Eval.run(n, ds, x)) : Maybe<Bk.Term>}:
  match n x:
    case 0n _:
      {==}
    case 1n+_ None{}:
      {==}
    case 1n+m Some{+t}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, t)), T.Mt.ren(r, El.Eval.step(ds, t)), step(r, ok, ds, t)) : {El.Eval.run(m, T.Defs.ren(r, ds), _) == T.Mt.ren(r, El.Eval.run(m, ds, El.Eval.step(ds, t))) : Maybe<Bk.Term>}
      run(m, r, ok, ds, El.Eval.step(ds, t))
