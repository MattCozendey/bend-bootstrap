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

# FACT
def walk(+r: Pm.Ren, +ok: N.Ok(r), t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Pm.Term.ren(r, t), T.Env.ren(r, e), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.walk(t, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  match t:
    case Bk.Term.Var{+i}:
      other(r, Bk.Term.Var{i}, e, xs)
    case Bk.Term.Ref{+k}:
      other(r, Bk.Term.Ref{k}, e, xs)
    case Bk.Term.Ann{+x, +T}:
      other(r, Bk.Term.Ann{x, T}, e, xs)
    case Bk.Term.Let{+q, +v, +f}:
      other(r, Bk.Term.Let{q, v, f}, e, xs)
    case Bk.Term.Typ{+q}:
      other(r, Bk.Term.Typ{q}, e, xs)
    case Bk.Term.Min{+a, +b}:
      other(r, Bk.Term.Min{a, b}, e, xs)
    case Bk.Term.All{+q, +A, +B}:
      other(r, Bk.Term.All{q, A, B}, e, xs)
    case Bk.Term.Lam{+q, +f}:
      match xs:
        case Nil{}:
          other(r, Bk.Term.Lam{q, f}, e, Nil{})
        case Con{El.Arg{+p, +x}, +rest}:
          %Equal.sym(Bool, El.Quan.binds(q, p, Pm.Term.ren(r, x)), El.Quan.binds(q, p, x), binds.ren(r, q, p, x)) : {El.Eval.walk.if(_, El.Eval.walk(Pm.Term.ren(r, f), Con{Pm.Term.ren(r, x), T.Env.ren(r, e)}, T.Args.ren(r, rest))) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.binds(q, p, x), El.Eval.walk(f, Con{x, e}, rest))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, f), Con{Pm.Term.ren(r, x), T.Env.ren(r, e)}, T.Args.ren(r, rest)), T.Mmt.ren(r, El.Eval.walk(f, Con{x, e}, rest)), walk(r, ok, f, Con{x, e}, rest)) : {El.Eval.walk.if(El.Quan.binds(q, p, x), _) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.binds(q, p, x), El.Eval.walk(f, Con{x, e}, rest))) : Maybe<Maybe<Bk.Term>>}
          walk.if.ren(El.Quan.binds(q, p, x), r, El.Eval.walk(f, Con{x, e}, rest))
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+i2}:
          %Equal.sym(Bk.Term, El.Term.head(Pm.Term.ren(r, f)), Pm.Term.ren(r, El.Term.head(f)), Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.head(f)), El.Term.head(Pm.Term.ren(r, f)), T.head(r, f))) : {El.Eval.walk.app(El.Term.takes(_), El.Eval.walk(Pm.Term.ren(r, f), T.Env.ren(r, e), Con{El.Arg{q, El.Env.sub(T.Env.ren(r, e), i2)}, T.Args.ren(r, xs)}), El.Term.spine(T.Args.ren(r, xs), El.Term.subst(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r, e), 0n))) == T.Mmt.ren(r, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bool, El.Term.takes(Pm.Term.ren(r, El.Term.head(f))), El.Term.takes(El.Term.head(f)), T.takes(r, El.Term.head(f))) : {El.Eval.walk.app(_, El.Eval.walk(Pm.Term.ren(r, f), T.Env.ren(r, e), Con{El.Arg{q, El.Env.sub(T.Env.ren(r, e), i2)}, T.Args.ren(r, xs)}), El.Term.spine(T.Args.ren(r, xs), El.Term.subst(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r, e), 0n))) == T.Mmt.ren(r, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bk.Term, El.Env.sub(T.Env.ren(r, e), i2), Pm.Term.ren(r, El.Env.sub(e, i2)), Equal.sym(Bk.Term, Pm.Term.ren(r, El.Env.sub(e, i2)), El.Env.sub(T.Env.ren(r, e), i2), T.sub(r, e, i2))) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(Pm.Term.ren(r, f), T.Env.ren(r, e), Con{El.Arg{q, _}, T.Args.ren(r, xs)}), El.Term.spine(T.Args.ren(r, xs), El.Term.subst(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r, e), 0n))) == T.Mmt.ren(r, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, f), T.Env.ren(r, e), T.Args.ren(r, Con{El.Arg{q, El.Env.sub(e, i2)}, xs})), T.Mmt.ren(r, El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs})), walk(r, ok, f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs})) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), _, El.Term.spine(T.Args.ren(r, xs), El.Term.subst(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r, e), 0n))) == T.Mmt.ren(r, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bk.Term, El.Term.subst(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r, e), 0n), Pm.Term.ren(r, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)), Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)), El.Term.subst(Pm.Term.ren(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}), T.Env.ren(r, e), 0n), T.subst(r, Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n))) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), T.Mmt.ren(r, El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs})), El.Term.spine(T.Args.ren(r, xs), _)) == T.Mmt.ren(r, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bk.Term, El.Term.spine(T.Args.ren(r, xs), Pm.Term.ren(r, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n))), Pm.Term.ren(r, El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n))), Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n))), El.Term.spine(T.Args.ren(r, xs), Pm.Term.ren(r, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n))), T.spine(r, xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))) : {El.Eval.walk.app(El.Term.takes(El.Term.head(f)), T.Mmt.ren(r, El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs})), _) == T.Mmt.ren(r, El.Eval.walk.app(El.Term.takes(El.Term.head(f)), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))) : Maybe<Maybe<Bk.Term>>}
          walk.app.ren(El.Term.takes(El.Term.head(f)), r, El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i2}}, e, 0n)))
        case Bk.Term.Ref{+k2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Ref{k2}}, e, xs)
        case Bk.Term.Ann{+x2, +T2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Ann{x2, T2}}, e, xs)
        case Bk.Term.Let{+q2, +v2, +f2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Let{q2, v2, f2}}, e, xs)
        case Bk.Term.Typ{+q2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Typ{q2}}, e, xs)
        case Bk.Term.Min{+a2, +b2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Min{a2, b2}}, e, xs)
        case Bk.Term.All{+q2, +A2, +B2}:
          other(r, Bk.Term.App{q, f, Bk.Term.All{q2, A2, B2}}, e, xs)
        case Bk.Term.Lam{+q2, +f2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Lam{q2, f2}}, e, xs)
        case Bk.Term.App{+q2, +f2, +x2}:
          other(r, Bk.Term.App{q, f, Bk.Term.App{q2, f2, x2}}, e, xs)
        case Bk.Term.Sig{+q2, +A2, +B2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Sig{q2, A2, B2}}, e, xs)
        case Bk.Term.Tup{+q2, +a2, +b2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Tup{q2, a2, b2}}, e, xs)
        case Bk.Term.Prj{+h2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Prj{h2}}, e, xs)
        case Bk.Term.Enu{+ks2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Enu{ks2}}, e, xs)
        case Bk.Term.Lab{+k2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Lab{k2}}, e, xs)
        case Bk.Term.Mat{+k2, +h2, +m2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Mat{k2, h2, m2}}, e, xs)
        case Bk.Term.Efq{}:
          other(r, Bk.Term.App{q, f, Bk.Term.Efq{}}, e, xs)
        case Bk.Term.Eql{+a2, +b2, +T2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Eql{a2, b2, T2}}, e, xs)
        case Bk.Term.Rfl{}:
          other(r, Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, xs)
        case Bk.Term.Rwt{+e2, +P2, +f2}:
          other(r, Bk.Term.App{q, f, Bk.Term.Rwt{e2, P2, f2}}, e, xs)
    case Bk.Term.Sig{+q, +A, +B}:
      other(r, Bk.Term.Sig{q, A, B}, e, xs)
    case Bk.Term.Tup{+q, +a, +b}:
      other(r, Bk.Term.Tup{q, a, b}, e, xs)
    case Bk.Term.Prj{+h}:
      match xs:
        case Nil{}:
          other(r, Bk.Term.Prj{h}, e, Nil{})
        case Con{El.Arg{+p, +y}, +rest}:
          match y:
            case Bk.Term.Var{+i2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Var{i2}}, rest})
            case Bk.Term.Ref{+k2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Ref{k2}}, rest})
            case Bk.Term.Ann{+x2, +T2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Ann{x2, T2}}, rest})
            case Bk.Term.Let{+q2, +v2, +f2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Let{q2, v2, f2}}, rest})
            case Bk.Term.Typ{+q2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Typ{q2}}, rest})
            case Bk.Term.Min{+a2, +b2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Min{a2, b2}}, rest})
            case Bk.Term.All{+q2, +A2, +B2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.All{q2, A2, B2}}, rest})
            case Bk.Term.Lam{+q2, +f2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Lam{q2, f2}}, rest})
            case Bk.Term.App{+q2, +f2, +x2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.App{q2, f2, x2}}, rest})
            case Bk.Term.Sig{+q2, +A2, +B2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Sig{q2, A2, B2}}, rest})
            case Bk.Term.Tup{+q2, +a2, +b2}:
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, h), T.Env.ren(r, e), T.Args.ren(r, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}})), T.Mmt.ren(r, El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}})), walk(r, ok, h, e, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}})) : {El.Eval.walk.if(El.Quan.live(p), _) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}}))) : Maybe<Maybe<Bk.Term>>}
              walk.if.ren(El.Quan.live(p), r, El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(q2, p), a2}, Con{El.Arg{p, b2}, rest}}))
            case Bk.Term.Prj{+h2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Prj{h2}}, rest})
            case Bk.Term.Enu{+ks2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Enu{ks2}}, rest})
            case Bk.Term.Lab{+k2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})
            case Bk.Term.Mat{+k2, +h2, +m2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Mat{k2, h2, m2}}, rest})
            case Bk.Term.Efq{}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Efq{}}, rest})
            case Bk.Term.Eql{+a2, +b2, +T2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Eql{a2, b2, T2}}, rest})
            case Bk.Term.Rfl{}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Rfl{}}, rest})
            case Bk.Term.Rwt{+e2, +P2, +f2}:
              other(r, Bk.Term.Prj{h}, e, Con{El.Arg{p, Bk.Term.Rwt{e2, P2, f2}}, rest})
    case Bk.Term.Enu{+ks}:
      other(r, Bk.Term.Enu{ks}, e, xs)
    case Bk.Term.Lab{+k}:
      other(r, Bk.Term.Lab{k}, e, xs)
    case Bk.Term.Mat{+k, +h, +m}:
      match xs:
        case Nil{}:
          other(r, Bk.Term.Mat{k, h, m}, e, Nil{})
        case Con{El.Arg{+p, +y}, +rest}:
          match y:
            case Bk.Term.Var{+i2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Var{i2}}, rest})
            case Bk.Term.Ref{+k2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Ref{k2}}, rest})
            case Bk.Term.Ann{+x2, +T2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Ann{x2, T2}}, rest})
            case Bk.Term.Let{+q2, +v2, +f2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Let{q2, v2, f2}}, rest})
            case Bk.Term.Typ{+q2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Typ{q2}}, rest})
            case Bk.Term.Min{+a2, +b2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Min{a2, b2}}, rest})
            case Bk.Term.All{+q2, +A2, +B2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.All{q2, A2, B2}}, rest})
            case Bk.Term.Lam{+q2, +f2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Lam{q2, f2}}, rest})
            case Bk.Term.App{+q2, +f2, +x2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.App{q2, f2, x2}}, rest})
            case Bk.Term.Sig{+q2, +A2, +B2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Sig{q2, A2, B2}}, rest})
            case Bk.Term.Tup{+q2, +a2, +b2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Tup{q2, a2, b2}}, rest})
            case Bk.Term.Prj{+h2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Prj{h2}}, rest})
            case Bk.Term.Enu{+ks2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Enu{ks2}}, rest})
            case Bk.Term.Lab{+k2}:
              %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k2), Pm.Ren.name(r, k)), Sd.Name.is_eq(k2, k), N.inj(r, ok, k2, k)) : {El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(_, El.Eval.walk(Pm.Term.ren(r, h), T.Env.ren(r, e), T.Args.ren(r, rest)), El.Eval.walk(Pm.Term.ren(r, m), T.Env.ren(r, e), T.Args.ren(r, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e, rest), El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, h), T.Env.ren(r, e), T.Args.ren(r, rest)), T.Mmt.ren(r, El.Eval.walk(h, e, rest)), walk(r, ok, h, e, rest)) : {El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), _, El.Eval.walk(Pm.Term.ren(r, m), T.Env.ren(r, e), T.Args.ren(r, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e, rest), El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, m), T.Env.ren(r, e), T.Args.ren(r, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})), T.Mmt.ren(r, El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})), walk(r, ok, m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})) : {El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), T.Mmt.ren(r, El.Eval.walk(h, e, rest)), _)) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e, rest), El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk.pick(Sd.Name.is_eq(k2, k), T.Mmt.ren(r, El.Eval.walk(h, e, rest)), T.Mmt.ren(r, El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest}))), T.Mmt.ren(r, El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e, rest), El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest}))), walk.pick.ren(Sd.Name.is_eq(k2, k), r, El.Eval.walk(h, e, rest), El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest}))) : {El.Eval.walk.if(El.Quan.live(p), _) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e, rest), El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))) : Maybe<Maybe<Bk.Term>>}
              walk.if.ren(El.Quan.live(p), r, El.Eval.walk.pick(Sd.Name.is_eq(k2, k), El.Eval.walk(h, e, rest), El.Eval.walk(m, e, Con{El.Arg{p, Bk.Term.Lab{k2}}, rest})))
            case Bk.Term.Mat{+k2, +h2, +m2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Mat{k2, h2, m2}}, rest})
            case Bk.Term.Efq{}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Efq{}}, rest})
            case Bk.Term.Eql{+a2, +b2, +T2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Eql{a2, b2, T2}}, rest})
            case Bk.Term.Rfl{}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Rfl{}}, rest})
            case Bk.Term.Rwt{+e2, +P2, +f2}:
              other(r, Bk.Term.Mat{k, h, m}, e, Con{El.Arg{p, Bk.Term.Rwt{e2, P2, f2}}, rest})
    case Bk.Term.Efq{}:
      other(r, Bk.Term.Efq{}, e, xs)
    case Bk.Term.Eql{+a, +b, +T}:
      other(r, Bk.Term.Eql{a, b, T}, e, xs)
    case Bk.Term.Rfl{}:
      other(r, Bk.Term.Rfl{}, e, xs)
    case Bk.Term.Rwt{+w, +P, +f}:
      other(r, Bk.Term.Rwt{w, P, f}, e, xs)

def cw.def(+r: Pm.Ren, +ok: N.Ok(r), m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>) -> {El.Eval.callWalk.def(T.Mdef.ren(r, m), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.def(m, xs)) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{+n, +T0, +v, +o}}:
      walk(r, ok, v, Nil{}, xs)

def cw.head(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, h0: Bk.Term, +xs: List<&2, El.Arg>) -> {El.Eval.callWalk.head(T.Defs.ren(r, ds), Pm.Term.ren(r, h0), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.head(ds, h0, xs)) : Maybe<Maybe<Bk.Term>>}:
  match h0:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(T.Defs.ren(r, ds), Pm.Ren.name(r, k)), T.Mdef.ren(r, El.Book.get(ds, k)), T.get(r, ok, ds, k)) : {El.Eval.callWalk.def(_, T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.def(El.Book.get(ds, k), xs)) : Maybe<Maybe<Bk.Term>>}
      cw.def(r, ok, El.Book.get(ds, k), xs)
    case Bk.Term.Ann{+x, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      {==}
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      {==}
    case Bk.Term.App{+q, +f, +x}:
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+h}:
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      {==}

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

# FACT
def vals(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term, +as_args: Bool) ->
  {El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, t), as_args) == El.Eval.vals(ds, t, as_args) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Var{i})), El.Term.is_former(Bk.Term.Var{i}), T.is_former(r, Bk.Term.Var{i})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Var{i})) : Bool}
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T.Defs.ren(r, ds), Bk.Term.Ref{Pm.Ren.name(r, k)}), T.Mmt.ren(r, El.Eval.callWalk(ds, Bk.Term.Ref{k})), callWalk(r, ok, ds, Bk.Term.Ref{k})) : {El.Eval.vals.ref(as_args, _) == El.Eval.vals.ref(as_args, El.Eval.callWalk(ds, Bk.Term.Ref{k})) : Bool}
      vals.ref.ren(as_args, r, El.Eval.callWalk(ds, Bk.Term.Ref{k}))
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Ann{x, T})), El.Term.is_former(Bk.Term.Ann{x, T}), T.is_former(r, Bk.Term.Ann{x, T})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Ann{x, T})) : Bool}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Let{q, v, f})), El.Term.is_former(Bk.Term.Let{q, v, f}), T.is_former(r, Bk.Term.Let{q, v, f})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Let{q, v, f})) : Bool}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Typ{q})), El.Term.is_former(Bk.Term.Typ{q}), T.is_former(r, Bk.Term.Typ{q})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Typ{q})) : Bool}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Min{a, b})), El.Term.is_former(Bk.Term.Min{a, b}), T.is_former(r, Bk.Term.Min{a, b})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Min{a, b})) : Bool}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.All{q, A, B})), El.Term.is_former(Bk.Term.All{q, A, B}), T.is_former(r, Bk.Term.All{q, A, B})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.All{q, A, B})) : Bool}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Lam{q, f})), El.Term.is_former(Bk.Term.Lam{q, f}), T.is_former(r, Bk.Term.Lam{q, f})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Lam{q, f})) : Bool}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, f), True{}), El.Eval.vals(ds, f, True{}), vals(r, ok, ds, f, True{})) : {El.Eval.vals.app(as_args, Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, x), False{}))), El.Eval.callWalk(T.Defs.ren(r, ds), Bk.Term.App{q, Pm.Term.ren(r, f), Pm.Term.ren(r, x)})) == El.Eval.vals.app(as_args, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Bool}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, x), False{}), El.Eval.vals(ds, x, False{}), vals(r, ok, ds, x, False{})) : {El.Eval.vals.app(as_args, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), El.Eval.callWalk(T.Defs.ren(r, ds), Bk.Term.App{q, Pm.Term.ren(r, f), Pm.Term.ren(r, x)})) == El.Eval.vals.app(as_args, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Bool}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T.Defs.ren(r, ds), Bk.Term.App{q, Pm.Term.ren(r, f), Pm.Term.ren(r, x)}), T.Mmt.ren(r, El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), callWalk(r, ok, ds, Bk.Term.App{q, f, x})) : {El.Eval.vals.app(as_args, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), _) == El.Eval.vals.app(as_args, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) : Bool}
      vals.app.ren(as_args, r, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))), El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Sig{q, A, B})), El.Term.is_former(Bk.Term.Sig{q, A, B}), T.is_former(r, Bk.Term.Sig{q, A, B})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Sig{q, A, B})) : Bool}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      match as_args:
        case True{}:
          {==}
        case False{}:
          %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, a), False{}), El.Eval.vals(ds, a, False{}), vals(r, ok, ds, a, False{})) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, b), False{})) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, b, False{})) : Bool}
          %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, b), False{}), El.Eval.vals(ds, b, False{}), vals(r, ok, ds, b, False{})) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), _) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, a, False{})), El.Eval.vals(ds, b, False{})) : Bool}
          {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Prj{h})), El.Term.is_former(Bk.Term.Prj{h}), T.is_former(r, Bk.Term.Prj{h})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Prj{h})) : Bool}
      {==}
    case Bk.Term.Enu{+ks}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Enu{ks})), El.Term.is_former(Bk.Term.Enu{ks}), T.is_former(r, Bk.Term.Enu{ks})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Enu{ks})) : Bool}
      {==}
    case Bk.Term.Lab{+k}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Lab{k})), El.Term.is_former(Bk.Term.Lab{k}), T.is_former(r, Bk.Term.Lab{k})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Lab{k})) : Bool}
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Mat{k, h, m})), El.Term.is_former(Bk.Term.Mat{k, h, m}), T.is_former(r, Bk.Term.Mat{k, h, m})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Mat{k, h, m})) : Bool}
      {==}
    case Bk.Term.Efq{}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Efq{})), El.Term.is_former(Bk.Term.Efq{}), T.is_former(r, Bk.Term.Efq{})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Efq{})) : Bool}
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Eql{a, b, T})), El.Term.is_former(Bk.Term.Eql{a, b, T}), T.is_former(r, Bk.Term.Eql{a, b, T})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Eql{a, b, T})) : Bool}
      {==}
    case Bk.Term.Rfl{}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Rfl{})), El.Term.is_former(Bk.Term.Rfl{}), T.is_former(r, Bk.Term.Rfl{})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Rfl{})) : Bool}
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      %Equal.sym(Bool, El.Term.is_former(Pm.Term.ren(r, Bk.Term.Rwt{w, P, f})), El.Term.is_former(Bk.Term.Rwt{w, P, f}), T.is_former(r, Bk.Term.Rwt{w, P, f})) : {El.Eval.vals.other(as_args, _) == El.Eval.vals.other(as_args, El.Term.is_former(Bk.Term.Rwt{w, P, f})) : Bool}
      {==}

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
  match f:
    case Bk.Term.Var{+i1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Var{i1}, x})
    case Bk.Term.Ref{+k1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Ref{k1}, x})
    case Bk.Term.Ann{+x1, +T1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Ann{x1, T1}, x})
    case Bk.Term.Let{+q1, +v1, +f1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Let{q1, v1, f1}, x})
    case Bk.Term.Typ{+q1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Typ{q1}, x})
    case Bk.Term.Min{+a1, +b1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Min{a1, b1}, x})
    case Bk.Term.All{+q1, +A1, +B1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.All{q1, A1, B1}, x})
    case Bk.Term.Lam{+q1, +f1}:
      %Equal.sym(Bool, El.Quan.binds(q1, q, Pm.Term.ren(r, x)), El.Quan.binds(q1, q, x), binds.ren(r, q1, q, x)) : {El.Eval.redex.if(_, El.Term.inst(Pm.Term.ren(r, f1), Pm.Term.ren(r, x))) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.binds(q1, q, x), El.Term.inst(f1, x))) : Maybe<Bk.Term>}
      %T.inst(r, f1, x) : {El.Eval.redex.if(El.Quan.binds(q1, q, x), _) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.binds(q1, q, x), El.Term.inst(f1, x))) : Maybe<Bk.Term>}
      redex.if.ren(El.Quan.binds(q1, q, x), r, El.Term.inst(f1, x))
    case Bk.Term.App{+q1, +f1, +x1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.App{q1, f1, x1}, x})
    case Bk.Term.Sig{+q1, +A1, +B1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Sig{q1, A1, B1}, x})
    case Bk.Term.Tup{+q1, +a1, +b1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Tup{q1, a1, b1}, x})
    case Bk.Term.Prj{+h1}:
      match x:
        case Bk.Term.Var{+i2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Var{i2}})
        case Bk.Term.Ref{+k2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Ref{k2}})
        case Bk.Term.Ann{+x2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Ann{x2, T2}})
        case Bk.Term.Let{+q2, +v2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Let{q2, v2, f2}})
        case Bk.Term.Typ{+q2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Typ{q2}})
        case Bk.Term.Min{+a2, +b2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Min{a2, b2}})
        case Bk.Term.All{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.All{q2, A2, B2}})
        case Bk.Term.Lam{+q2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Lam{q2, f2}})
        case Bk.Term.App{+q2, +f2, +x2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.App{q2, f2, x2}})
        case Bk.Term.Sig{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Sig{q2, A2, B2}})
        case Bk.Term.Tup{+q2, +a2, +b2}:
          redex.if.ren(El.Quan.live(q), r, Bk.Term.App{q, Bk.Term.App{El.Quan.fld(q2, q), h1, a2}, b2})
        case Bk.Term.Prj{+h2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Prj{h2}})
        case Bk.Term.Enu{+ks2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Enu{ks2}})
        case Bk.Term.Lab{+k2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Lab{k2}})
        case Bk.Term.Mat{+k2, +h2, +m2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Mat{k2, h2, m2}})
        case Bk.Term.Efq{}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Efq{}})
        case Bk.Term.Eql{+a2, +b2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Eql{a2, b2, T2}})
        case Bk.Term.Rfl{}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Rfl{}})
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Rwt{w2, P2, f2}})
    case Bk.Term.Enu{+ks1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Enu{ks1}, x})
    case Bk.Term.Lab{+k1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Lab{k1}, x})
    case Bk.Term.Mat{+k1, +h1, +m1}:
      match x:
        case Bk.Term.Var{+i2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Var{i2}})
        case Bk.Term.Ref{+k2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Ref{k2}})
        case Bk.Term.Ann{+x2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Ann{x2, T2}})
        case Bk.Term.Let{+q2, +v2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Let{q2, v2, f2}})
        case Bk.Term.Typ{+q2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Typ{q2}})
        case Bk.Term.Min{+a2, +b2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Min{a2, b2}})
        case Bk.Term.All{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.All{q2, A2, B2}})
        case Bk.Term.Lam{+q2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Lam{q2, f2}})
        case Bk.Term.App{+q2, +f2, +x2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.App{q2, f2, x2}})
        case Bk.Term.Sig{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Sig{q2, A2, B2}})
        case Bk.Term.Tup{+q2, +a2, +b2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Tup{q2, a2, b2}})
        case Bk.Term.Prj{+h2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Prj{h2}})
        case Bk.Term.Enu{+ks2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Enu{ks2}})
        case Bk.Term.Lab{+k2}:
          %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k2), Pm.Ren.name(r, k1)), Sd.Name.is_eq(k2, k1), N.inj(r, ok, k2, k1)) : {El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(_, Pm.Term.ren(r, h1), Pm.Term.ren(r, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))) : Maybe<Bk.Term>}
          %Equal.sym(Bk.Term, El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), Pm.Term.ren(r, h1), Pm.Term.ren(r, Bk.Term.App{q, m1, Bk.Term.Lab{k2}})), Pm.Term.ren(r, El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}})), pick.ren(Sd.Name.is_eq(k2, k1), r, h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}})) : {El.Eval.redex.if(El.Quan.live(q), _) == T.Mt.ren(r, El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))) : Maybe<Bk.Term>}
          redex.if.ren(El.Quan.live(q), r, El.Eval.redex.pick(Sd.Name.is_eq(k2, k1), h1, Bk.Term.App{q, m1, Bk.Term.Lab{k2}}))
        case Bk.Term.Mat{+k2, +h2, +m2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Mat{k2, h2, m2}})
        case Bk.Term.Efq{}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Efq{}})
        case Bk.Term.Eql{+a2, +b2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Eql{a2, b2, T2}})
        case Bk.Term.Rfl{}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Rfl{}})
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, Bk.Term.Mat{k1, h1, m1}, Bk.Term.Rwt{w2, P2, f2}})
    case Bk.Term.Efq{}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Efq{}, x})
    case Bk.Term.Eql{+a1, +b1, +T1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Eql{a1, b1, T1}, x})
    case Bk.Term.Rfl{}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Rfl{}, x})
    case Bk.Term.Rwt{+w1, +P1, +f1}:
      call(r, ok, ds, Bk.Term.App{q, Bk.Term.Rwt{w1, P1, f1}, x})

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
  match a:
    case Bk.Term.Var{+i1}:
      {==}
    case Bk.Term.Ref{+k1}:
      {==}
    case Bk.Term.Ann{+x1, +T1}:
      {==}
    case Bk.Term.Let{+q1, +v1, +f1}:
      {==}
    case Bk.Term.Typ{+q1}:
      {==}
    case Bk.Term.Min{+a1, +b1}:
      {==}
    case Bk.Term.All{+q1, +A1, +B1}:
      {==}
    case Bk.Term.Lam{+q1, +f1}:
      {==}
    case Bk.Term.App{+q1, +f1, +x1}:
      {==}
    case Bk.Term.Sig{+q1, +A1, +B1}:
      {==}
    case Bk.Term.Tup{+q1, +a1, +b1}:
      {==}
    case Bk.Term.Prj{+h1}:
      {==}
    case Bk.Term.Enu{+ks1}:
      {==}
    case Bk.Term.Lab{+k1}:
      match b:
        case Bk.Term.Var{+i2}:
          {==}
        case Bk.Term.Ref{+k2}:
          {==}
        case Bk.Term.Ann{+x2, +T2}:
          {==}
        case Bk.Term.Let{+q2, +v2, +f2}:
          {==}
        case Bk.Term.Typ{+q2}:
          {==}
        case Bk.Term.Min{+a2, +b2}:
          {==}
        case Bk.Term.All{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Lam{+q2, +f2}:
          {==}
        case Bk.Term.App{+q2, +f2, +x2}:
          {==}
        case Bk.Term.Sig{+q2, +A2, +B2}:
          {==}
        case Bk.Term.Tup{+q2, +a2, +b2}:
          {==}
        case Bk.Term.Prj{+h2}:
          {==}
        case Bk.Term.Enu{+ks2}:
          {==}
        case Bk.Term.Lab{+k2}:
          %Equal.sym(Maybe<Bk.Quan>, El.Quan.read(Pm.Ren.name(r, k1)), El.Quan.read(k1), read.ren(r, ok, k1)) : {El.Eval.meet.of(_, El.Quan.read(Pm.Ren.name(r, k2))) == T.Mt.ren(r, El.Eval.meet.of(El.Quan.read(k1), El.Quan.read(k2))) : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Quan>, El.Quan.read(Pm.Ren.name(r, k2)), El.Quan.read(k2), read.ren(r, ok, k2)) : {El.Eval.meet.of(El.Quan.read(k1), _) == T.Mt.ren(r, El.Eval.meet.of(El.Quan.read(k1), El.Quan.read(k2))) : Maybe<Bk.Term>}
          meet.of.ren(r, ok, El.Quan.read(k1), El.Quan.read(k2))
        case Bk.Term.Mat{+k2, +h2, +m2}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{+a2, +b2, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          {==}
    case Bk.Term.Mat{+k1, +h1, +m1}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a1, +b1, +T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w1, +P1, +f1}:
      {==}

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
  match e:
    case Bk.Term.Var{+i1}:
      {==}
    case Bk.Term.Ref{+k1}:
      {==}
    case Bk.Term.Ann{+x1, +T1}:
      {==}
    case Bk.Term.Let{+q1, +v1, +f1}:
      {==}
    case Bk.Term.Typ{+q1}:
      {==}
    case Bk.Term.Min{+a1, +b1}:
      {==}
    case Bk.Term.All{+q1, +A1, +B1}:
      {==}
    case Bk.Term.Lam{+q1, +f1}:
      {==}
    case Bk.Term.App{+q1, +f1, +x1}:
      {==}
    case Bk.Term.Sig{+q1, +A1, +B1}:
      {==}
    case Bk.Term.Tup{+q1, +a1, +b1}:
      {==}
    case Bk.Term.Prj{+h1}:
      {==}
    case Bk.Term.Enu{+ks1}:
      {==}
    case Bk.Term.Lab{+k1}:
      {==}
    case Bk.Term.Mat{+k1, +h1, +m1}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a1, +b1, +T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w1, +P1, +f1}:
      {==}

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

# FACT
def step(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term) ->
  {El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mt.ren(r, El.Eval.step(ds, t)) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      call(r, ok, ds, Bk.Term.Ref{k})
    case Bk.Term.Ann{+x, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, v)), T.Mt.ren(r, El.Eval.step(ds, v)), step(r, ok, ds, v)) : {El.Eval.step.let(q, Pm.Term.ren(r, v), Pm.Term.ren(r, f), El.Quan.live(q), _, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, v), False{}), El.Quan.fits(q, Pm.Term.ren(r, v))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Let{q, v, f})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, v), False{}), El.Eval.vals(ds, v, False{}), vals(r, ok, ds, v, False{})) : {El.Eval.step.let(q, Pm.Term.ren(r, v), Pm.Term.ren(r, f), El.Quan.live(q), T.Mt.ren(r, El.Eval.step(ds, v)), _, El.Quan.fits(q, Pm.Term.ren(r, v))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Let{q, v, f})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.fits(q, Pm.Term.ren(r, v)), El.Quan.fits(q, v), fits.ren(r, q, v)) : {El.Eval.step.let(q, Pm.Term.ren(r, v), Pm.Term.ren(r, f), El.Quan.live(q), T.Mt.ren(r, El.Eval.step(ds, v)), El.Eval.vals(ds, v, False{}), _) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Let{q, v, f})) : Maybe<Bk.Term>}
      step.let.ren(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v), r)
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, a)), T.Mt.ren(r, El.Eval.step(ds, a)), step(r, ok, ds, a)) : {El.Eval.step.min(Pm.Term.ren(r, a), Pm.Term.ren(r, b), _, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, a), False{}), El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, b)), El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, b), False{}), El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, a), False{}), El.Eval.vals(ds, a, False{}), vals(r, ok, ds, a, False{})) : {El.Eval.step.min(Pm.Term.ren(r, a), Pm.Term.ren(r, b), T.Mt.ren(r, El.Eval.step(ds, a)), _, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, b)), El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, b), False{}), El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, b)), T.Mt.ren(r, El.Eval.step(ds, b)), step(r, ok, ds, b)) : {El.Eval.step.min(Pm.Term.ren(r, a), Pm.Term.ren(r, b), T.Mt.ren(r, El.Eval.step(ds, a)), El.Eval.vals(ds, a, False{}), _, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, b), False{}), El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, b), False{}), El.Eval.vals(ds, b, False{}), vals(r, ok, ds, b, False{})) : {El.Eval.step.min(Pm.Term.ren(r, a), Pm.Term.ren(r, b), T.Mt.ren(r, El.Eval.step(ds, a)), El.Eval.vals(ds, a, False{}), T.Mt.ren(r, El.Eval.step(ds, b)), _, El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b)), T.Mt.ren(r, El.Eval.meet(a, b)), meet(r, ok, a, b)) : {El.Eval.step.min(Pm.Term.ren(r, a), Pm.Term.ren(r, b), T.Mt.ren(r, El.Eval.step(ds, a)), El.Eval.vals(ds, a, False{}), T.Mt.ren(r, El.Eval.step(ds, b)), El.Eval.vals(ds, b, False{}), _) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Min{a, b})) : Maybe<Bk.Term>}
      step.min.ren(a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b), r)
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, f)), T.Mt.ren(r, El.Eval.step(ds, f)), step(r, ok, ds, f)) : {El.Eval.step.app(q, Pm.Term.ren(r, f), Pm.Term.ren(r, x), _, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, f), False{}), El.Quan.live(q), El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, x)), El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, x), False{}), El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, f), Pm.Term.ren(r, x))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, f), False{}), El.Eval.vals(ds, f, False{}), vals(r, ok, ds, f, False{})) : {El.Eval.step.app(q, Pm.Term.ren(r, f), Pm.Term.ren(r, x), T.Mt.ren(r, El.Eval.step(ds, f)), _, El.Quan.live(q), El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, x)), El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, x), False{}), El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, f), Pm.Term.ren(r, x))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, x)), T.Mt.ren(r, El.Eval.step(ds, x)), step(r, ok, ds, x)) : {El.Eval.step.app(q, Pm.Term.ren(r, f), Pm.Term.ren(r, x), T.Mt.ren(r, El.Eval.step(ds, f)), El.Eval.vals(ds, f, False{}), El.Quan.live(q), _, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, x), False{}), El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, f), Pm.Term.ren(r, x))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, x), False{}), El.Eval.vals(ds, x, False{}), vals(r, ok, ds, x, False{})) : {El.Eval.step.app(q, Pm.Term.ren(r, f), Pm.Term.ren(r, x), T.Mt.ren(r, El.Eval.step(ds, f)), El.Eval.vals(ds, f, False{}), El.Quan.live(q), T.Mt.ren(r, El.Eval.step(ds, x)), _, El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, f), Pm.Term.ren(r, x))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.redex(T.Defs.ren(r, ds), q, Pm.Term.ren(r, f), Pm.Term.ren(r, x)), T.Mt.ren(r, El.Eval.redex(ds, q, f, x)), redex(r, ok, ds, q, f, x)) : {El.Eval.step.app(q, Pm.Term.ren(r, f), Pm.Term.ren(r, x), T.Mt.ren(r, El.Eval.step(ds, f)), El.Eval.vals(ds, f, False{}), El.Quan.live(q), T.Mt.ren(r, El.Eval.step(ds, x)), El.Eval.vals(ds, x, False{}), _) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.App{q, f, x})) : Maybe<Bk.Term>}
      step.app.ren(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x), r)
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, a)), T.Mt.ren(r, El.Eval.step(ds, a)), step(r, ok, ds, a)) : {El.Eval.step.tup(q, Pm.Term.ren(r, a), Pm.Term.ren(r, b), El.Quan.live(q), _, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, a), False{}), El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, b))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Tup{q, a, b})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, a), False{}), El.Eval.vals(ds, a, False{}), vals(r, ok, ds, a, False{})) : {El.Eval.step.tup(q, Pm.Term.ren(r, a), Pm.Term.ren(r, b), El.Quan.live(q), T.Mt.ren(r, El.Eval.step(ds, a)), _, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, b))) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Tup{q, a, b})) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, b)), T.Mt.ren(r, El.Eval.step(ds, b)), step(r, ok, ds, b)) : {El.Eval.step.tup(q, Pm.Term.ren(r, a), Pm.Term.ren(r, b), El.Quan.live(q), T.Mt.ren(r, El.Eval.step(ds, a)), El.Eval.vals(ds, a, False{}), _) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Tup{q, a, b})) : Maybe<Bk.Term>}
      step.tup.ren(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), r)
    case Bk.Term.Prj{+h}:
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, w)), T.Mt.ren(r, El.Eval.step(ds, w)), step(r, ok, ds, w)) : {El.Eval.step.rwt(Pm.Term.ren(r, w), Pm.Term.ren(r, P), Pm.Term.ren(r, f), _, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, w), False{})) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Rwt{w, P, f})) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, w), False{}), El.Eval.vals(ds, w, False{}), vals(r, ok, ds, w, False{})) : {El.Eval.step.rwt(Pm.Term.ren(r, w), Pm.Term.ren(r, P), Pm.Term.ren(r, f), T.Mt.ren(r, El.Eval.step(ds, w)), _) == T.Mt.ren(r, El.Eval.step(ds, Bk.Term.Rwt{w, P, f})) : Maybe<Bk.Term>}
      step.rwt.ren(w, P, f, El.Eval.step(ds, w), El.Eval.vals(ds, w, False{}), r)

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

