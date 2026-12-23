import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/pars.bend as Ps
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ../conv.bend as C
import ./subst.bend as Sp

# Conversion: a yes is a conversion of the theory
# ===============================================
#
# When C.Val.same says yes for two values, the terms of the two values (../values.bend)
# convert in the theory (../../../Theory/impl.bend): same_conv. The proof takes its
# hypotheses as template parameters (~), since it uses each one many times:
# - Sc, an invariant of the values under l binders (what "each variable of the value is
#   below l, and each term of the value has a value for each variable" gives). Without one
#   the theorem is false: see same_wrong;
# - Forces, the evaluator's theorem, with the invariant kept;
# - Parts, what the comparison of two weak heads asks next is enough: Open, at the end.

# Statements
# ----------

def Got.yes(g: C.Got) -> Bool:
  match g:
    case C.Got{C.Ans.yes{}, _}:
      True{}
    case C.Got{C.Ans.no{}, _}:
      False{}
    case C.Got{C.Ans.stop{}, _}:
      False{}

# what M.Val.force gives for the value v under l binders, when its result is w: nothing when
# the fuel ended (stop); else the term of v reduces to the term of w, and the invariant holds
# for w
def Forced.if(~Sc: Nat -> M.Val -> Type, stop: Bool, ds: List<&2, Bk.Def>, ns: Sh.Names, +l: Nat, v: M.Val, +w: M.Val) -> Type:
  match stop:
    case True{}:
      Unit
    case False{}:
      Sigma<Th.Pars<ds, V.Val.back(ns, l, v), V.Val.back(ns, l, w)>, _ => Sc(l, w)>

# the hypothesis on forcing, for the table tb, the book ds and the names ns: what the
# evaluator's theorem gives (force_pars of ./machine.bend, for a table that agrees with the
# book and names that are apart), and that a run keeps the invariant
def Forces(~Sc: Nat -> M.Val -> Type, ds: List<&2, Bk.Def>, ns: Sh.Names, tb: M.Table<T.Tm>) -> Type:
  @m: Nat -> @l: Nat -> @v: M.Val -> @log: List<&2, Nat> -> Sc(l, v) -> Forced.if(Sc, C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, v, log))), ds, ns, l, v, M.Ran.val(M.Val.force(m, tb, v, log)))

# the invariant holds for each value of what is left to compare
def Todo.Scoped(~Sc: Nat -> M.Val -> Type, todo: List<&2, C.Todo>) -> Type:
  match todo:
    case Nil{}:
      Unit
    case Con{C.Todo.pair{+l, a, b}, rest}:
      Sigma<Sc(l, a), _ => Sigma<Sc(l, b), _ => Todo.Scoped(Sc, rest)>>
    case Con{C.Todo.fail{}, rest}:
      Unit
    case Con{C.Todo.stop{}, rest}:
      Unit

# the terms of each pair that is left convert, each pair at its own level. A list with a
# failure or a stop stands for no fact
def Todo.Conv(+ds: List<&2, Bk.Def>, +ns: Sh.Names, todo: List<&2, C.Todo>) -> Type:
  match todo:
    case Nil{}:
      Unit
    case Con{C.Todo.pair{+l, a, b}, rest}:
      Sigma<Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>, _ => Todo.Conv(ds, ns, rest)>
    case Con{C.Todo.fail{}, rest}:
      Empty
    case Con{C.Todo.stop{}, rest}:
      Empty

# the terms of a and b convert under l binders, and so does each pair of rest
def Done(+ds: List<&2, Bk.Def>, +ns: Sh.Names, l: Nat, a: M.Val, b: M.Val, rest: List<&2, C.Todo>) -> Type:
  Sigma<Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>, _ => Todo.Conv(ds, ns, rest)>

# todo is enough for a and b, in front of rest: the invariant holds for todo, and when each
# pair of todo converts, a and b convert, and each pair of rest
def Step(~Sc: Nat -> M.Val -> Type, +ds: List<&2, Bk.Def>, +ns: Sh.Names, l: Nat, a: M.Val, b: M.Val, rest: List<&2, C.Todo>, +todo: List<&2, C.Todo>) -> Type:
  Sigma<Todo.Scoped(Sc, todo), _ => Todo.Conv(ds, ns, todo) -> Done(ds, ns, l, a, b, rest)>

# OPEN as a whole (see the end): the parts that C.Todo.parts gives for two weak heads are
# enough for the two
def Parts(~Sc: Nat -> M.Val -> Type, ds: List<&2, Bk.Def>, ns: Sh.Names) -> Type:
  @l: Nat -> @a: M.Val -> @b: M.Val -> @rest: List<&2, C.Todo> -> Sc(l, a) -> Sc(l, b) -> Todo.Scoped(Sc, rest) -> Step(Sc, ds, ns, l, a, b, rest, C.Todo.parts(l, a, b, rest))

# The invariant is needed
# -----------------------
#
# Without a hypothesis on the values the theorem is FALSE. Under 5 binders, λ.x with x the
# variable of the level 5 (a level that no binder has) and λ.y with y the λ's own variable:
# C.Val.same compares the bodies on the new variable of the level 5, and both are it. The
# terms are λ.Var{1} and λ.Var{0}: two normal forms that differ.
def same_wrong() -> {Got.yes(C.Val.same(9n, M.Table.none{}, 5n, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(5n), Nil{}}}, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{0n}, Nil{}}, Nil{})) == True{} : Bool}:
  {==}

def same_wrong_a(ns: Sh.Names) -> {V.Val.back(ns, 5n, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{1n}, Con{C.Val.var(5n), Nil{}}}) == Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{1n}} : Bk.Term}:
  {==}

def same_wrong_b(ns: Sh.Names) -> {V.Val.back(ns, 5n, M.Val.Lam{Bk.Quan.Q1{}, T.Tm.Var{0n}, Nil{}}) == Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.Var{0n}} : Bk.Term}:
  {==}

