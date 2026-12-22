# Prims: the case tree of a def on plain arguments
# ================================================
#
# walk is Eval.walk for arguments that are plain or dead. It does not look at
# the quantity of a live one, and it gives a leaf only when no argument is left.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ./ctx.bend as C

# an argument: dead, or live
type A is Data:
  A.d{x: Bk.Term}
  A.l{x: Bk.Term}

def A.term(a: A) -> Bk.Term:
  match a:
    case A.d{x}:
      x
    case A.l{x}:
      x

def terms(as: List<&2, A>) -> List<&2, Bk.Term>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{A.term(a), terms(rest)}

def A.of(q: Bk.Quan, x: Bk.Term) -> A:
  match q:
    case Bk.Quan.Q0{}:
      A.d{x}
    case Bk.Quan.Q1{}:
      A.l{x}
    case Bk.Quan.Q2{}:
      A.l{x}

# the arguments xs without the quantities of the live ones
def flat(xs: List<&2, El.Arg>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{A.of(q, x), flat(rest)}

def A.ok(a: A) -> Data:
  match a:
    case A.d{_}:
      Unit
    case A.l{x}:
      C.Pl(x)

# the live ones are plain
def Oks(as: List<&2, A>) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(A.ok(a), Oks(rest))

# The walk
# --------

def binds(p: Bk.Quan, a: A) -> Bool:
  match p a:
    case Bk.Quan.Q0{} A.d{_}:
      True{}
    case Bk.Quan.Q1{} A.l{_}:
      True{}
    case Bk.Quan.Q2{} A.l{_}:
      True{}
    case _ _:
      False{}

def leaf(takes: Bool, xs: List<&2, A>, u: Bk.Term) -> Maybe<Maybe<Bk.Term>>:
  match takes xs:
    case True{} Nil{}:
      Some{None{}}
    case False{} Nil{}:
      Some{Some{u}}
    case _ Con{_, _}:
      None{}

# the live variable i of e
def at(e: List<&2, A>, i: Nat) -> Maybe<&2, A>:
  match e i:
    case Con{A.l{x}, _} 0n:
      Some{A.l{x}}
    case Con{_, rest} 1n+p:
      at(rest, p)
    case _ _:
      None{}

def app(node: Bool, live: Bool, a: Maybe<&2, A>, r: A -> Maybe<Maybe<Bk.Term>>, s: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match node live a:
    case True{} True{} Some{x}:
      r(x)
    case True{} True{} None{}:
      None{}
    case True{} False{} _:
      None{}
    case False{} _ _:
      s

def walk(+t: Bk.Term, +e: List<&2, A>, +xs: List<&2, A>) -> Maybe<Maybe<Bk.Term>>:
  match t xs:
    case Bk.Term.Lam{p, f} Con{+a, rest}:
      El.Eval.walk.if(binds(p, a), walk(f, Con{a, e}, rest))
    case Bk.Term.Prj{h} Con{A.l{Bk.Term.Tup{Bk.Quan.Q1{}, a, b}}, rest}:
      walk(h, e, Con{A.l{a}, Con{A.l{b}, rest}})
    case Bk.Term.Mat{k, h, m} Con{A.l{Bk.Term.Lab{j}}, rest}:
      El.Eval.walk.pick(Sd.Name.is_eq(j, k), walk(h, e, rest), walk(m, e, Con{A.l{Bk.Term.Lab{j}}, rest}))
    case Bk.Term.App{q, f, Bk.Term.Var{v}} ys:
      app(El.Term.takes(El.Term.head(f)), El.Quan.live(q), at(e, v), a => walk(f, e, Con{a, ys}), leaf(False{}, ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, terms(e), 0n)))
    case u ys:
      leaf(El.Term.takes(u), ys, El.Term.subst(u, terms(e), 0n))
