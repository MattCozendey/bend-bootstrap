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
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/terms.bend as Te
import ../../Naive/proofs/terms.bend as Te2
import ./terms.bend as Te3

# Small parts
# -----------


def other.is_former(as_args: Bool, t: Bk.Term) -> Bool:
  El.Eval.vals.other(as_args, El.Term.is_former(t))

def step.ren(+r: Pm.Ren, ds: List<&2, Bk.Def>, t: Bk.Term) -> Maybe<Bk.Term>:
  El.Eval.step(T.Defs.ren(r, ds), Pm.Term.ren(r, t))

def ren.step(r: Pm.Ren, ds: List<&2, Bk.Def>, t: Bk.Term) -> Maybe<Bk.Term>:
  T.Mt.ren(r, El.Eval.step(ds, t))

def vals.ren(+r: Pm.Ren, ds: List<&2, Bk.Def>, x: Bk.Term) -> Bool:
  El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, x), False{})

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

# the walk of u on ys, when no earlier case of Eval.walk takes it
def other(+r: Pm.Ren, +u: Bk.Term, +e: List<&2, Bk.Term>, +ys: List<&2, El.Arg>) ->
  {El.Eval.walk.leaf(El.Term.takes(Pm.Term.ren(r, u)), T.Args.ren(r, ys), El.Term.spine(T.Args.ren(r, ys), El.Term.subst(Pm.Term.ren(r, u), T.Env.ren(r, e), 0n))) == T.Mmt.ren(r, El.Eval.walk.leaf(El.Term.takes(u), ys, Te.spine.subst(ys, u, e))) : Maybe<Maybe<Bk.Term>>}:
  -t4 = Te.spine.subst(ys, u, e)
  +t3 = El.Term.takes(u)
  -t2 = T.Args.ren(r, ys)
  -t1 = T.Mmt.ren(r, El.Eval.walk.leaf(t3, ys, t4))
  %Equal.sym(Bool, El.Term.takes(Pm.Term.ren(r, u)), t3, T.takes(r, u)) : {El.Eval.walk.leaf(_, t2, El.Term.spine(t2, El.Term.subst(Pm.Term.ren(r, u), T.Env.ren(r, e), 0n))) == t1 : Maybe<Maybe<Bk.Term>>}
  %T.subst(r, u, e, 0n) : {El.Eval.walk.leaf(t3, t2, El.Term.spine(t2, _)) == t1 : Maybe<Maybe<Bk.Term>>}
  %T.spine(r, ys, El.Term.subst(u, e, 0n)) : {El.Eval.walk.leaf(t3, t2, _) == t1 : Maybe<Maybe<Bk.Term>>}
  {\{True: \{Nil: {==}; \{Con: \{El.Arg: _ => _ => _ => {==}; \{}}; \{}}}; \{False: _ => {==}; \{}}} : @b2: Bool -> @xs2: List<&2, El.Arg> -> {El.Eval.walk.leaf(b2, T.Args.ren(r, xs2), Pm.Term.ren(r, t4)) == T.Mmt.ren(r, El.Eval.walk.leaf(b2, xs2, t4)) : Maybe<Maybe<Bk.Term>>}}(t3, ys)

# FACT
def walk(+r: Pm.Ren, +ok: N.Ok(r), +t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, El.Arg>) ->
  {El.Eval.walk(Pm.Term.ren(r, t), T.Env.ren(r, e), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.walk(t, e, xs)) : Maybe<Maybe<Bk.Term>>}:
  match t:
    case Bk.Term.Var{+i}:
      other(r, t, e, xs)
    case Bk.Term.Ref{+k}:
      other(r, t, e, xs)
    case Bk.Term.Ann{+x, +T}:
      other(r, t, e, xs)
    case Bk.Term.Let{+q, +v, +f}:
      other(r, t, e, xs)
    case Bk.Term.Typ{+q}:
      other(r, t, e, xs)
    case Bk.Term.Min{+a, +b}:
      other(r, t, e, xs)
    case Bk.Term.All{+q, +A, +B}:
      other(r, t, e, xs)
    case Bk.Term.Lam{+q, +f}:
      match xs:
        case Nil{}:
          other(r, t, e, xs)
        case Con{El.Arg{+p, +x}, +rest}:
          +t3 = El.Quan.binds(q, p, x)
          -t2 = T.Mmt.ren(r, El.Eval.walk.if(t3, El.Eval.walk(f, Con{x, e}, rest)))
          -t1 = El.Eval.walk(Pm.Term.ren(r, f), Con{Pm.Term.ren(r, x), T.Env.ren(r, e)}, T.Args.ren(r, rest))
          %Equal.sym(Bool, El.Quan.binds(q, p, Pm.Term.ren(r, x)), t3, binds.ren(r, q, p, x)) : {El.Eval.walk.if(_, t1) == t2 : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, t1, T.Mmt.ren(r, El.Eval.walk(f, Con{x, e}, rest)), walk(r, ok, f, Con{x, e}, rest)) : {El.Eval.walk.if(t3, _) == t2 : Maybe<Maybe<Bk.Term>>}
          walk.if.ren(t3, r, El.Eval.walk(f, Con{x, e}, rest))
    case Bk.Term.App{+q, +f, +x}:
      match x:
        case Bk.Term.Var{+i2}:
          -t16 = Pm.Term.ren(r, El.Term.head(f))
          +t15 = El.Env.sub(e, i2)
          -t14 = Pm.Term.ren(r, f)
          +t13 = Te2.takes.head(f)
          -t12 = T.Args.ren(r, xs)
          -t11 = Pm.Term.ren(r, Te.spine.subst(xs, t, e))
          -t8 = Pm.Term.ren(r, El.Term.subst(t, e, 0n))
          -t7 = T.Env.ren(r, e)
          -t10 = El.Term.subst(Pm.Term.ren(r, t), t7, 0n)
          -t9 = El.Eval.walk(t14, t7, Con{El.Arg{q, El.Env.sub(t7, i2)}, t12})
          -t6 = T.Mmt.ren(r, El.Eval.walk.app(Te2.takes.head(f), El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i2)}, xs}), Te.spine.subst(xs, t, e)))
          -t5 = El.Eval.walk(f, e, Con{El.Arg{q, t15}, xs})
          -t17 = T.Mmt.ren(r, t5)
          -t4 = El.Term.spine(t12, t10)
          %Equal.sym(Bk.Term, El.Term.head(t14), t16, Equal.sym(Bk.Term, t16, El.Term.head(t14), T.head(r, f))) : {El.Eval.walk.app(El.Term.takes(_), t9, t4) == t6 : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bool, El.Term.takes(t16), t13, T.takes(r, El.Term.head(f))) : {El.Eval.walk.app(_, t9, t4) == t6 : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bk.Term, El.Env.sub(t7, i2), Pm.Term.ren(r, t15), Equal.sym(Bk.Term, Pm.Term.ren(r, t15), El.Env.sub(t7, i2), T.sub(r, e, i2))) : {El.Eval.walk.app(t13, El.Eval.walk(t14, t7, Con{El.Arg{q, _}, t12}), t4) == t6 : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(t14, t7, T.Args.ren(r, Con{El.Arg{q, t15}, xs})), t17, walk(r, ok, f, e, Con{El.Arg{q, t15}, xs})) : {El.Eval.walk.app(t13, _, t4) == t6 : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bk.Term, t10, t8, Equal.sym(Bk.Term, t8, t10, T.subst(r, t, e, 0n))) : {El.Eval.walk.app(t13, t17, El.Term.spine(t12, _)) == t6 : Maybe<Maybe<Bk.Term>>}
          %Equal.sym(Bk.Term, El.Term.spine(t12, t8), t11, Equal.sym(Bk.Term, t11, El.Term.spine(t12, t8), T.spine(r, xs, El.Term.subst(t, e, 0n)))) : {El.Eval.walk.app(t13, t17, _) == t6 : Maybe<Maybe<Bk.Term>>}
          By.bool(t13, b4 => {El.Eval.walk.app(b4, t17, t11) == T.Mmt.ren(r, El.Eval.walk.app(b4, t5, Te.spine.subst(xs, t, e))) : Maybe<Maybe<Bk.Term>>}, {==}, {==})
        case Bk.Term.Ref{+k2}:
          other(r, t, e, xs)
        case Bk.Term.Ann{+x2, +T2}:
          other(r, t, e, xs)
        case Bk.Term.Let{+q2, +v2, +f2}:
          other(r, t, e, xs)
        case Bk.Term.Typ{+q2}:
          other(r, t, e, xs)
        case Bk.Term.Min{+a2, +b2}:
          other(r, t, e, xs)
        case Bk.Term.All{+q2, +A2, +B2}:
          other(r, t, e, xs)
        case Bk.Term.Lam{+q2, +f2}:
          other(r, t, e, xs)
        case Bk.Term.App{+q2, +f2, +x2}:
          other(r, t, e, xs)
        case Bk.Term.Sig{+q2, +A2, +B2}:
          other(r, t, e, xs)
        case Bk.Term.Tup{+q2, +a2, +b2}:
          other(r, t, e, xs)
        case Bk.Term.Prj{+h2}:
          other(r, t, e, xs)
        case Bk.Term.Enu{+ks2}:
          other(r, t, e, xs)
        case Bk.Term.Lab{+k2}:
          other(r, t, e, xs)
        case Bk.Term.Mat{+k2, +h2, +m2}:
          other(r, t, e, xs)
        case Bk.Term.Efq{}:
          other(r, t, e, xs)
        case Bk.Term.Eql{+a2, +b2, +T2}:
          other(r, t, e, xs)
        case Bk.Term.Rfl{}:
          other(r, t, e, xs)
        case Bk.Term.Rwt{+e2, +P2, +f2}:
          other(r, t, e, xs)
    case Bk.Term.Sig{+q, +A, +B}:
      other(r, t, e, xs)
    case Bk.Term.Tup{+q, +a, +b}:
      other(r, t, e, xs)
    case Bk.Term.Prj{+h}:
      match xs:
        case Nil{}:
          other(r, t, e, xs)
        case Con{El.Arg{+p, +y}, +rest}:
          match y:
            case Bk.Term.Var{+i2}:
              other(r, t, e, xs)
            case Bk.Term.Ref{+k2}:
              other(r, t, e, xs)
            case Bk.Term.Ann{+x2, +T2}:
              other(r, t, e, xs)
            case Bk.Term.Let{+q2, +v2, +f2}:
              other(r, t, e, xs)
            case Bk.Term.Typ{+q2}:
              other(r, t, e, xs)
            case Bk.Term.Min{+a2, +b2}:
              other(r, t, e, xs)
            case Bk.Term.All{+q2, +A2, +B2}:
              other(r, t, e, xs)
            case Bk.Term.Lam{+q2, +f2}:
              other(r, t, e, xs)
            case Bk.Term.App{+q2, +f2, +x2}:
              other(r, t, e, xs)
            case Bk.Term.Sig{+q2, +A2, +B2}:
              other(r, t, e, xs)
            case Bk.Term.Tup{+q2, +a2, +b2}:
              +t18: El.Arg = El.Arg{El.Quan.fld(q2, p), a2}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pm.Term.ren(r, h), T.Env.ren(r, e), T.Args.ren(r, Con{t18, Con{El.Arg{p, b2}, rest}})), T.Mmt.ren(r, El.Eval.walk(h, e, Con{t18, Con{El.Arg{p, b2}, rest}})), walk(r, ok, h, e, Con{t18, Con{El.Arg{p, b2}, rest}})) : {El.Eval.walk.if(El.Quan.live(p), _) == T.Mmt.ren(r, El.Eval.walk.if(El.Quan.live(p), El.Eval.walk(h, e, Con{t18, Con{El.Arg{p, b2}, rest}}))) : Maybe<Maybe<Bk.Term>>}
              walk.if.ren(El.Quan.live(p), r, El.Eval.walk(h, e, Con{t18, Con{El.Arg{p, b2}, rest}}))
            case Bk.Term.Prj{+h2}:
              other(r, t, e, xs)
            case Bk.Term.Enu{+ks2}:
              other(r, t, e, xs)
            case Bk.Term.Lab{+k2}:
              other(r, t, e, xs)
            case Bk.Term.Mat{+k2, +h2, +m2}:
              other(r, t, e, xs)
            case Bk.Term.Efq{}:
              other(r, t, e, xs)
            case Bk.Term.Eql{+a2, +b2, +T2}:
              other(r, t, e, xs)
            case Bk.Term.Rfl{}:
              other(r, t, e, xs)
            case Bk.Term.Rwt{+e2, +P2, +f2}:
              other(r, t, e, xs)
    case Bk.Term.Enu{+ks}:
      other(r, t, e, xs)
    case Bk.Term.Lab{+k}:
      other(r, t, e, xs)
    case Bk.Term.Mat{+k, +h, +m}:
      match xs:
        case Nil{}:
          other(r, t, e, xs)
        case Con{El.Arg{+p, +y}, +rest}:
          match y:
            case Bk.Term.Var{+i2}:
              other(r, t, e, xs)
            case Bk.Term.Ref{+k2}:
              other(r, t, e, xs)
            case Bk.Term.Ann{+x2, +T2}:
              other(r, t, e, xs)
            case Bk.Term.Let{+q2, +v2, +f2}:
              other(r, t, e, xs)
            case Bk.Term.Typ{+q2}:
              other(r, t, e, xs)
            case Bk.Term.Min{+a2, +b2}:
              other(r, t, e, xs)
            case Bk.Term.All{+q2, +A2, +B2}:
              other(r, t, e, xs)
            case Bk.Term.Lam{+q2, +f2}:
              other(r, t, e, xs)
            case Bk.Term.App{+q2, +f2, +x2}:
              other(r, t, e, xs)
            case Bk.Term.Sig{+q2, +A2, +B2}:
              other(r, t, e, xs)
            case Bk.Term.Tup{+q2, +a2, +b2}:
              other(r, t, e, xs)
            case Bk.Term.Prj{+h2}:
              other(r, t, e, xs)
            case Bk.Term.Enu{+ks2}:
              other(r, t, e, xs)
            case Bk.Term.Lab{+k2}:
              +t25 = El.Quan.live(p)
              -t24 = El.Eval.walk(Pm.Term.ren(r, h), T.Env.ren(r, e), T.Args.ren(r, rest))
              -t23 = T.Mmt.ren(r, El.Eval.walk(m, e, xs))
              -t22 = T.Mmt.ren(r, El.Eval.walk(h, e, rest))
              +t21 = Sd.Name.is_eq(k2, k)
              -t20 = El.Eval.walk(Pm.Term.ren(r, m), T.Env.ren(r, e), T.Args.ren(r, xs))
              -t19 = T.Mmt.ren(r, El.Eval.walk.if(t25, El.Eval.walk.pick(t21, El.Eval.walk(h, e, rest), El.Eval.walk(m, e, xs))))
              %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k2), Pm.Ren.name(r, k)), t21, N.inj(r, ok, k2, k)) : {El.Eval.walk.if(t25, El.Eval.walk.pick(_, t24, t20)) == t19 : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, t24, t22, walk(r, ok, h, e, rest)) : {El.Eval.walk.if(t25, El.Eval.walk.pick(t21, _, t20)) == t19 : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, t20, t23, walk(r, ok, m, e, xs)) : {El.Eval.walk.if(t25, El.Eval.walk.pick(t21, t22, _)) == t19 : Maybe<Maybe<Bk.Term>>}
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk.pick(t21, t22, t23), T.Mmt.ren(r, El.Eval.walk.pick(t21, El.Eval.walk(h, e, rest), El.Eval.walk(m, e, xs))), By.bool(t21, b3 => {El.Eval.walk.pick(b3, t22, t23) == T.Mmt.ren(r, El.Eval.walk.pick(b3, El.Eval.walk(h, e, rest), El.Eval.walk(m, e, xs))) : Maybe<Maybe<Bk.Term>>}, {==}, {==})) : {El.Eval.walk.if(t25, _) == t19 : Maybe<Maybe<Bk.Term>>}
              walk.if.ren(t25, r, El.Eval.walk.pick(t21, El.Eval.walk(h, e, rest), El.Eval.walk(m, e, xs)))
            case Bk.Term.Mat{+k2, +h2, +m2}:
              other(r, t, e, xs)
            case Bk.Term.Efq{}:
              other(r, t, e, xs)
            case Bk.Term.Eql{+a2, +b2, +T2}:
              other(r, t, e, xs)
            case Bk.Term.Rfl{}:
              other(r, t, e, xs)
            case Bk.Term.Rwt{+e2, +P2, +f2}:
              other(r, t, e, xs)
    case Bk.Term.Efq{}:
      other(r, t, e, xs)
    case Bk.Term.Eql{+a, +b, +T}:
      other(r, t, e, xs)
    case Bk.Term.Rfl{}:
      other(r, t, e, xs)
    case Bk.Term.Rwt{+w, +P, +f}:
      other(r, t, e, xs)

def cw.def(+r: Pm.Ren, +ok: N.Ok(r), m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>) -> {El.Eval.callWalk.def(T.Mdef.ren(r, m), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.def(m, xs)) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, +T0, +v, _}}:
      walk(r, ok, v, Nil{}, xs)

def cw.head(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, h0: Bk.Term, +xs: List<&2, El.Arg>) -> {El.Eval.callWalk.head(T.Defs.ren(r, ds), Pm.Term.ren(r, h0), T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.head(ds, h0, xs)) : Maybe<Maybe<Bk.Term>>}:
  match h0:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(T.Defs.ren(r, ds), Pm.Ren.name(r, k)), T.Mdef.ren(r, El.Book.get(ds, k)), T.get(r, ok, ds, k)) : {El.Eval.callWalk.def(_, T.Args.ren(r, xs)) == T.Mmt.ren(r, El.Eval.callWalk.def(El.Book.get(ds, k), xs)) : Maybe<Maybe<Bk.Term>>}
      cw.def(r, ok, El.Book.get(ds, k), xs)
    case Bk.Term.Ann{_, +T}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A, +B}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, +A, +B}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P, _}:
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

# FACT
def vals(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, +t: Bk.Term, +as_args: Bool) ->
  {El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, t), as_args) == El.Eval.vals(ds, t, as_args) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(T.Defs.ren(r, ds), Bk.Term.Ref{Pm.Ren.name(r, k)}), T.Mmt.ren(r, El.Eval.callWalk(ds, t)), callWalk(r, ok, ds, t)) : {El.Eval.vals.ref(as_args, _) == El.Eval.vals.ref(as_args, El.Eval.callWalk(ds, t)) : Bool}
      By.bool(as_args, b2 => {El.Eval.vals.ref(b2, T.Mmt.ren(r, El.Eval.callWalk(ds, t))) == El.Eval.vals.ref(b2, El.Eval.callWalk(ds, t)) : Bool}, {==}, waits.ren(r, El.Eval.callWalk(ds, t)))
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      +t3 = Te3.and.vals(ds, f, q, x)
      -t2 = El.Eval.vals.app(as_args, t3, El.Eval.callWalk(ds, t))
      -t1 = El.Eval.callWalk(T.Defs.ren(r, ds), Bk.Term.App{q, Pm.Term.ren(r, f), Pm.Term.ren(r, x)})
      %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, f), True{}), El.Eval.vals(ds, f, True{}), vals(r, ok, ds, f, True{})) : {El.Eval.vals.app(as_args, Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), vals.ren(r, ds, x))), t1) == t2 : Bool}
      %Equal.sym(Bool, vals.ren(r, ds, x), El.Eval.vals(ds, x, False{}), vals(r, ok, ds, x, False{})) : {El.Eval.vals.app(as_args, Bool.and(El.Eval.vals(ds, f, True{}), Bool.or(Bool.not(El.Quan.live(q)), _)), t1) == t2 : Bool}
      %Equal.sym(Maybe<Maybe<Bk.Term>>, t1, T.Mmt.ren(r, El.Eval.callWalk(ds, t)), callWalk(r, ok, ds, t)) : {El.Eval.vals.app(as_args, t3, _) == t2 : Bool}
      vals.app.ren(as_args, r, t3, El.Eval.callWalk(ds, t))
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      match as_args:
        case True{}:
          {==}
        case False{}:
          -t4 = Bool.and(Te3.or.vals(q, ds, a), El.Eval.vals(ds, b, False{}))
          %Equal.sym(Bool, vals.ren(r, ds, a), El.Eval.vals(ds, a, False{}), vals(r, ok, ds, a, False{})) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), vals.ren(r, ds, b)) == t4 : Bool}
          %Equal.sym(Bool, vals.ren(r, ds, b), El.Eval.vals(ds, b, False{}), vals(r, ok, ds, b, False{})) : {Bool.and(Te3.or.vals(q, ds, a), _) == t4 : Bool}
          {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Enu{+ks}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Lab{+k}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Efq{}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Rfl{}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      %Equal.sym(Bool, Te3.is_former.ren(r, t), El.Term.is_former(t), T.is_former(r, t)) : {El.Eval.vals.other(as_args, _) == other.is_former(as_args, t) : Bool}
      {==}

# FACT
def call(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {El.Eval.call(T.Defs.ren(r, ds), Pm.Term.ren(r, t)) == T.Mt.ren(r, El.Eval.call(ds, t)) : Maybe<Bk.Term>}:
  +t2 = El.Eval.vals(ds, t, True{})
  -t1 = El.Eval.callWalk(T.Defs.ren(r, ds), Pm.Term.ren(r, t))
  %Equal.sym(Bool, El.Eval.vals(T.Defs.ren(r, ds), Pm.Term.ren(r, t), True{}), t2, vals(r, ok, ds, t, True{})) : {El.Eval.call.if(_, t1) == T.Mt.ren(r, El.Eval.call(ds, t)) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Maybe<Bk.Term>>, t1, T.Mmt.ren(r, El.Eval.callWalk(ds, t)), callWalk(r, ok, ds, t)) : {El.Eval.call.if(t2, _) == T.Mt.ren(r, El.Eval.call(ds, t)) : Maybe<Bk.Term>}
  {\{True: \{Some: \{Some: _ => {==}; \{None: {==}; \{}}}; \{None: {==}; \{}}}; \{False: _ => {==}; \{}}} : @c2: Bool -> @m2: Maybe<Maybe<Bk.Term>> -> {El.Eval.call.if(c2, T.Mmt.ren(r, m2)) == T.Mt.ren(r, El.Eval.call.if(c2, m2)) : Maybe<Bk.Term>}}(t2, El.Eval.callWalk(ds, t))

def redex.if.ren(c: Bool, +r: Pm.Ren, u: Bk.Term) -> {El.Eval.redex.if(c, Pm.Term.ren(r, u)) == T.Mt.ren(r, El.Eval.redex.if(c, u)) : Maybe<Bk.Term>}:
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
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Ref{+k1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Ann{+x1, +T1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Let{+q1, +v1, +f1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Typ{+q1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Min{+a1, +b1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.All{+q1, +A1, +B1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Lam{+q1, +f1}:
      +t1 = El.Quan.binds(q1, q, x)
      -t2 = T.Mt.ren(r, El.Eval.redex.if(t1, El.Term.inst(f1, x)))
      %Equal.sym(Bool, El.Quan.binds(q1, q, Pm.Term.ren(r, x)), t1, binds.ren(r, q1, q, x)) : {El.Eval.redex.if(_, El.Term.inst(Pm.Term.ren(r, f1), Pm.Term.ren(r, x))) == t2 : Maybe<Bk.Term>}
      %T.inst(r, f1, x) : {El.Eval.redex.if(t1, _) == t2 : Maybe<Bk.Term>}
      redex.if.ren(t1, r, El.Term.inst(f1, x))
    case Bk.Term.App{+q1, +f1, +x1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Sig{+q1, +A1, +B1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Tup{+q1, +a1, +b1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Prj{+h1}:
      match x:
        case Bk.Term.Var{+i2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ref{+k2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ann{+x2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Let{+q2, +v2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Typ{+q2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Min{+a2, +b2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.All{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lam{+q2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.App{+q2, +f2, +x2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Sig{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Tup{+q2, +a2, +b2}:
          redex.if.ren(El.Quan.live(q), r, Te.App.App(q, q2, h1, a2, b2))
        case Bk.Term.Prj{+h2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Enu{+ks2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lab{+k2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Mat{+k2, +h2, +m2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Efq{}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Eql{+a2, +b2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rfl{}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Enu{+ks1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Lab{+k1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Mat{+k1, +h1, +m1}:
      match x:
        case Bk.Term.Var{+i2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ref{+k2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ann{+x2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Let{+q2, +v2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Typ{+q2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Min{+a2, +b2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.All{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lam{+q2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.App{+q2, +f2, +x2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Sig{+q2, +A2, +B2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Tup{+q2, +a2, +b2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Prj{+h2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Enu{+ks2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lab{+k2}:
          +t5 = Sd.Name.is_eq(k2, k1)
          -t4 = Pm.Term.ren(r, Bk.Term.App{q, m1, x})
          +t3 = El.Eval.redex.pick(t5, h1, Bk.Term.App{q, m1, x})
          -t6 = T.Mt.ren(r, El.Eval.redex.if(El.Quan.live(q), t3))
          %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, k2), Pm.Ren.name(r, k1)), t5, N.inj(r, ok, k2, k1)) : {El.Eval.redex.if(El.Quan.live(q), El.Eval.redex.pick(_, Pm.Term.ren(r, h1), t4)) == t6 : Maybe<Bk.Term>}
          %Equal.sym(Bk.Term, El.Eval.redex.pick(t5, Pm.Term.ren(r, h1), t4), Pm.Term.ren(r, t3), By.bool(t5, c => {El.Eval.redex.pick(c, Pm.Term.ren(r, h1), t4) == Pm.Term.ren(r, El.Eval.redex.pick(c, h1, Bk.Term.App{q, m1, x})) : Bk.Term}, {==}, {==})) : {El.Eval.redex.if(El.Quan.live(q), _) == t6 : Maybe<Bk.Term>}
          redex.if.ren(El.Quan.live(q), r, t3)
        case Bk.Term.Mat{+k2, +h2, +m2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Efq{}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Eql{+a2, +b2, +T2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rfl{}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rwt{+w2, +P2, +f2}:
          call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Efq{}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Eql{+a1, +b1, +T1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Rfl{}:
      call(r, ok, ds, Bk.Term.App{q, f, x})
    case Bk.Term.Rwt{+w1, +P1, +f1}:
      call(r, ok, ds, Bk.Term.App{q, f, x})

def qeq(+r: Pm.Ren, +ok: N.Ok(r), +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +hn: {Sd.Names.has(Pm.Ren.kept(), n) == True{} : Bool}) ->
  {Sd.Name.is_eq(Pm.Ren.name(r, k), n) == Sd.Name.is_eq(k, n) : Bool}:
  %N.kept(r, ok, n, hn) : {Sd.Name.is_eq(Pm.Ren.name(r, k), _) == Sd.Name.is_eq(k, n) : Bool}
  N.inj(r, ok, k, n)

def read.ren(+r: Pm.Ren, +ok: N.Ok(r), +k: List<&2, Word(8n)>) -> {El.Quan.read(Pm.Ren.name(r, k)) == El.Quan.read(k) : Maybe<Bk.Quan>}:
  -t5 = Pm.Ren.name(r, k)
  +t4 = El.Quan.name(Bk.Quan.Q2{})
  +t3 = El.Quan.name(Bk.Quan.Q1{})
  +t2 = El.Quan.name(Bk.Quan.Q0{})
  -t1 = Sd.Name.is_eq(t5, t4)
  -t6 = El.Quan.read.if(t1, Bk.Quan.Q2{}, None{})
  %Equal.sym(Bool, Sd.Name.is_eq(t5, t2), Sd.Name.is_eq(k, t2), qeq(r, ok, k, t2, {==})) : {El.Quan.read.if(_, Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(t5, t3), Bk.Quan.Q1{}, t6)) == El.Quan.read(k) : Maybe<Bk.Quan>}
  %Equal.sym(Bool, Sd.Name.is_eq(t5, t3), Sd.Name.is_eq(k, t3), qeq(r, ok, k, t3, {==})) : {El.Quan.read.if(Sd.Name.is_eq(k, t2), Bk.Quan.Q0{}, El.Quan.read.if(_, Bk.Quan.Q1{}, t6)) == El.Quan.read(k) : Maybe<Bk.Quan>}
  %Equal.sym(Bool, t1, Sd.Name.is_eq(k, t4), qeq(r, ok, k, t4, {==})) : {El.Quan.read.if(Sd.Name.is_eq(k, t2), Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(k, t3), Bk.Quan.Q1{}, El.Quan.read.if(_, Bk.Quan.Q2{}, None{}))) == El.Quan.read(k) : Maybe<Bk.Quan>}
  {==}

def meet.of.ren(+r: Pm.Ren, +ok: N.Ok(r), i: Maybe<Bk.Quan>, j: Maybe<Bk.Quan>) -> {El.Eval.meet.of(i, j) == T.Mt.ren(r, El.Eval.meet.of(i, j)) : Maybe<Bk.Term>}:
  match i j:
    case Some{+p} Some{+q}:
      +t1 = El.Quan.name(El.Quan.min(p, q))
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, t1), t1, N.kept(r, ok, t1, {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}} : @q2: Bk.Quan -> {Sd.Names.has(Pm.Ren.kept(), El.Quan.name(q2)) == True{} : Bool}}(El.Quan.min(p, q)))) : {Some{Te.Lab.name(p, q)} == Some{Bk.Term.Lab{_}} : Maybe<Bk.Term>}
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

# FACT
def meet(+r: Pm.Ren, +ok: N.Ok(r), a: Bk.Term, b: Bk.Term) ->
  {El.Eval.meet(Pm.Term.ren(r, a), Pm.Term.ren(r, b)) == T.Mt.ren(r, El.Eval.meet(a, b)) : Maybe<Bk.Term>}:
  match a:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, +T1}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A1, +B1}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, +A1, +B1}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{+k1}:
      match b:
        case Bk.Term.Var{_}:
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, +T2}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, +A2, +B2}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, +A2, +B2}:
          {==}
        case Bk.Term.Tup{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Lab{+k2}:
          -t1 = T.Mt.ren(r, El.Eval.meet.of(El.Quan.read(k1), El.Quan.read(k2)))
          %Equal.sym(Maybe<Bk.Quan>, El.Quan.read(Pm.Ren.name(r, k1)), El.Quan.read(k1), read.ren(r, ok, k1)) : {El.Eval.meet.of(_, El.Quan.read(Pm.Ren.name(r, k2))) == t1 : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Quan>, El.Quan.read(Pm.Ren.name(r, k2)), El.Quan.read(k2), read.ren(r, ok, k2)) : {El.Eval.meet.of(El.Quan.read(k1), _) == t1 : Maybe<Bk.Term>}
          meet.of.ren(r, ok, El.Quan.read(k1), El.Quan.read(k2))
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, +T2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, +P2, _}:
          {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P1, _}:
      {==}

def unlet.ren(c: Bool, +r: Pm.Ren, f: Bk.Term, v: Bk.Term) -> {El.Eval.step.unlet(c, Pm.Term.ren(r, f), Pm.Term.ren(r, v)) == T.Mt.ren(r, El.Eval.step.unlet(c, f, v)) : Maybe<Bk.Term>}:
  match c:
    case True{}:
      %T.inst(r, f, v) : {Some{_} == T.Mt.ren(r, Some{El.Term.inst(f, v)}) : Maybe<Bk.Term>}
      {==}
    case False{}:
      {==}

def tup_b.ren(+q: Bk.Quan, +a: Bk.Term, sb: Maybe<Bk.Term>, +r: Pm.Ren) -> {El.Eval.step.tup_b(q, Pm.Term.ren(r, a), T.Mt.ren(r, sb)) == T.Mt.ren(r, El.Eval.step.tup_b(q, a, sb)) : Maybe<Bk.Term>}:
  match sb:
    case Some{_}:
      {==}
    case None{}:
      {==}

def cast.ren(+r: Pm.Ren, e: Bk.Term, +f: Bk.Term) -> {El.Eval.step.cast(Pm.Term.ren(r, e), Pm.Term.ren(r, f)) == T.Mt.ren(r, El.Eval.step.cast(e, f)) : Maybe<Bk.Term>}:
  match e:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, +T1}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, +A1, +B1}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, +A1, +B1}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T1}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, +P1, _}:
      {==}

# FACT
def step(+r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, t: Bk.Term) ->
  {step.ren(r, ds, t) == ren.step(r, ds, t) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      call(r, ok, ds, t)
    case Bk.Term.Ann{_, +T}:
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      -t4 = Pm.Term.ren(r, f)
      +t3 = El.Eval.vals(ds, v, False{})
      +t2 = El.Quan.fits(q, v)
      -t1 = Pm.Term.ren(r, v)
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, v), ren.step(r, ds, v), step(r, ok, ds, v)) : {El.Eval.step.let(q, t1, t4, El.Quan.live(q), _, vals.ren(r, ds, v), El.Quan.fits(q, t1)) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      %Equal.sym(Bool, vals.ren(r, ds, v), t3, vals(r, ok, ds, v, False{})) : {El.Eval.step.let(q, t1, t4, El.Quan.live(q), ren.step(r, ds, v), _, El.Quan.fits(q, t1)) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.fits(q, t1), t2, fits.ren(r, q, v)) : {El.Eval.step.let(q, t1, t4, El.Quan.live(q), ren.step(r, ds, v), t3, _) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      {\{False: sv2 => vv2 => unlet.ren(t2, r, f, v); \{True: \{Some: _ => vv2 => {==}; \{None: \{True: unlet.ren(t2, r, f, v); \{False: {==}; \{}}}; \{}}}; \{}}} : @lv3: Bool -> @sv2: Maybe<Bk.Term> -> @vv2: Bool -> {El.Eval.step.let(q, t1, t4, lv3, T.Mt.ren(r, sv2), vv2, t2) == T.Mt.ren(r, El.Eval.step.let(q, v, f, lv3, sv2, vv2, t2)) : Maybe<Bk.Term>}}(El.Quan.live(q), El.Eval.step(ds, v), t3)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+a, +b}:
      -t12 = vals.ren(r, ds, b)
      +t11 = El.Eval.vals(ds, b, False{})
      -t10 = ren.step(r, ds, t)
      -t9 = ren.step(r, ds, a)
      -t8 = Pm.Term.ren(r, b)
      -t7 = Pm.Term.ren(r, a)
      +t6 = El.Eval.vals(ds, a, False{})
      -t5 = El.Eval.meet(t7, t8)
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, a), t9, step(r, ok, ds, a)) : {El.Eval.step.min(t7, t8, _, vals.ren(r, ds, a), step.ren(r, ds, b), t12, t5) == t10 : Maybe<Bk.Term>}
      %Equal.sym(Bool, vals.ren(r, ds, a), t6, vals(r, ok, ds, a, False{})) : {El.Eval.step.min(t7, t8, t9, _, step.ren(r, ds, b), t12, t5) == t10 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, b), ren.step(r, ds, b), step(r, ok, ds, b)) : {El.Eval.step.min(t7, t8, t9, t6, _, t12, t5) == t10 : Maybe<Bk.Term>}
      %Equal.sym(Bool, t12, t11, vals(r, ok, ds, b, False{})) : {El.Eval.step.min(t7, t8, t9, t6, ren.step(r, ds, b), _, t5) == t10 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t5, T.Mt.ren(r, El.Eval.meet(a, b)), meet(r, ok, a, b)) : {El.Eval.step.min(t7, t8, t9, t6, ren.step(r, ds, b), t11, _) == t10 : Maybe<Bk.Term>}
      {\{Some: _ => va3 => sb2 => vb2 => {==}; \{None: \{False: sb2 => vb2 => {==}; \{True: \{Some: _ => vb2 => {==}; \{None: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}} : @sa3: Maybe<Bk.Term> -> @va3: Bool -> @sb2: Maybe<Bk.Term> -> @vb2: Bool -> {El.Eval.step.min(t7, t8, T.Mt.ren(r, sa3), va3, T.Mt.ren(r, sb2), vb2, T.Mt.ren(r, El.Eval.meet(a, b))) == T.Mt.ren(r, El.Eval.step.min(a, b, sa3, va3, sb2, vb2, El.Eval.meet(a, b))) : Maybe<Bk.Term>}}(El.Eval.step(ds, a), t6, El.Eval.step(ds, b), t11)
    case Bk.Term.All{_, +A, +B}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+q, +f, +x}:
      -t22 = El.Eval.redex(ds, q, f, x)
      -t21 = vals.ren(r, ds, x)
      +t20 = El.Eval.vals(ds, x, False{})
      -t19 = ren.step(r, ds, t)
      -t18 = ren.step(r, ds, f)
      +t17 = El.Quan.live(q)
      -t16 = Pm.Term.ren(r, x)
      -t15 = Pm.Term.ren(r, f)
      +t14 = El.Eval.vals(ds, f, False{})
      -t13 = El.Eval.redex(T.Defs.ren(r, ds), q, t15, t16)
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, f), t18, step(r, ok, ds, f)) : {El.Eval.step.app(q, t15, t16, _, vals.ren(r, ds, f), t17, step.ren(r, ds, x), t21, t13) == t19 : Maybe<Bk.Term>}
      %Equal.sym(Bool, vals.ren(r, ds, f), t14, vals(r, ok, ds, f, False{})) : {El.Eval.step.app(q, t15, t16, t18, _, t17, step.ren(r, ds, x), t21, t13) == t19 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, x), ren.step(r, ds, x), step(r, ok, ds, x)) : {El.Eval.step.app(q, t15, t16, t18, t14, t17, _, t21, t13) == t19 : Maybe<Bk.Term>}
      %Equal.sym(Bool, t21, t20, vals(r, ok, ds, x, False{})) : {El.Eval.step.app(q, t15, t16, t18, t14, t17, ren.step(r, ds, x), _, t13) == t19 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t13, T.Mt.ren(r, t22), redex(r, ok, ds, q, f, x)) : {El.Eval.step.app(q, t15, t16, t18, t14, t17, ren.step(r, ds, x), t20, _) == t19 : Maybe<Bk.Term>}
      {\{Some: _ => vf2 => lv2 => sx2 => vx2 => {==}; \{None: \{False: lv2 => sx2 => vx2 => {==}; \{True: \{False: sx2 => vx2 => {==}; \{True: \{Some: _ => vx2 => {==}; \{None: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}}; \{}}} : @sf2: Maybe<Bk.Term> -> @vf2: Bool -> @lv2: Bool -> @sx2: Maybe<Bk.Term> -> @vx2: Bool -> {El.Eval.step.app(q, t15, t16, T.Mt.ren(r, sf2), vf2, lv2, T.Mt.ren(r, sx2), vx2, T.Mt.ren(r, t22)) == T.Mt.ren(r, El.Eval.step.app(q, f, x, sf2, vf2, lv2, sx2, vx2, t22)) : Maybe<Bk.Term>}}(El.Eval.step(ds, f), t14, t17, El.Eval.step(ds, x), t20)
    case Bk.Term.Sig{_, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      -t25 = Pm.Term.ren(r, b)
      -t24 = Pm.Term.ren(r, a)
      +t23 = El.Eval.vals(ds, a, False{})
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, a), ren.step(r, ds, a), step(r, ok, ds, a)) : {El.Eval.step.tup(q, t24, t25, El.Quan.live(q), _, vals.ren(r, ds, a), step.ren(r, ds, b)) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      %Equal.sym(Bool, vals.ren(r, ds, a), t23, vals(r, ok, ds, a, False{})) : {El.Eval.step.tup(q, t24, t25, El.Quan.live(q), ren.step(r, ds, a), _, step.ren(r, ds, b)) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, b), ren.step(r, ds, b), step(r, ok, ds, b)) : {El.Eval.step.tup(q, t24, t25, El.Quan.live(q), ren.step(r, ds, a), t23, _) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      {\{False: sa2 => va2 => tup_b.ren(q, a, El.Eval.step(ds, b), r); \{True: \{Some: _ => va2 => {==}; \{None: \{True: tup_b.ren(q, a, El.Eval.step(ds, b), r); \{False: {==}; \{}}}; \{}}}; \{}}} : @lv4: Bool -> @sa2: Maybe<Bk.Term> -> @va2: Bool -> {El.Eval.step.tup(q, t24, t25, lv4, T.Mt.ren(r, sa2), va2, ren.step(r, ds, b)) == T.Mt.ren(r, El.Eval.step.tup(q, a, b, lv4, sa2, va2, El.Eval.step(ds, b))) : Maybe<Bk.Term>}}(El.Quan.live(q), El.Eval.step(ds, a), t23)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, w), ren.step(r, ds, w), step(r, ok, ds, w)) : {El.Eval.step.rwt(Pm.Term.ren(r, w), Pm.Term.ren(r, P), Pm.Term.ren(r, f), _, vals.ren(r, ds, w)) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      %Equal.sym(Bool, vals.ren(r, ds, w), El.Eval.vals(ds, w, False{}), vals(r, ok, ds, w, False{})) : {El.Eval.step.rwt(Pm.Term.ren(r, w), Pm.Term.ren(r, P), Pm.Term.ren(r, f), ren.step(r, ds, w), _) == ren.step(r, ds, t) : Maybe<Bk.Term>}
      {\{Some: _ => ve2 => {==}; \{None: \{True: cast.ren(r, w, f); \{False: {==}; \{}}}; \{}}} : @se2: Maybe<Bk.Term> -> @ve2: Bool -> {El.Eval.step.rwt(Pm.Term.ren(r, w), Pm.Term.ren(r, P), Pm.Term.ren(r, f), T.Mt.ren(r, se2), ve2) == T.Mt.ren(r, El.Eval.step.rwt(w, P, f, se2, ve2)) : Maybe<Bk.Term>}}(El.Eval.step(ds, w), El.Eval.vals(ds, w, False{}))

# FACT: n steps of the swap are the swap of n steps
def run(n: Nat, +r: Pm.Ren, +ok: N.Ok(r), +ds: List<&2, Bk.Def>, x: Maybe<Bk.Term>) ->
  {El.Eval.run(n, T.Defs.ren(r, ds), T.Mt.ren(r, x)) == T.Mt.ren(r, El.Eval.run(n, ds, x)) : Maybe<Bk.Term>}:
  match n x:
    case 0n _:
      {==}
    case 1n+_ None{}:
      {==}
    case 1n+m Some{+t}:
      %Equal.sym(Maybe<Bk.Term>, step.ren(r, ds, t), ren.step(r, ds, t), step(r, ok, ds, t)) : {El.Eval.run(m, T.Defs.ren(r, ds), _) == T.Mt.ren(r, El.Eval.run(m, ds, El.Eval.step(ds, t))) : Maybe<Bk.Term>}
      run(m, r, ok, ds, El.Eval.step(ds, t))

