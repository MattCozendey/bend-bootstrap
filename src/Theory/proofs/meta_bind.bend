import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ./subst.bend as S
import ./meta_subst.bend as MS

# The kernel's substitution: a list of terms under one more binder
# ================================================================
#
# What a substitution of terms that were moved up is (shift_subst), and so what a body under
# a binder is when the binder's own variable is put in for itself (subst_var). The cases of
# the term forms are made by a script from a table of the forms.

# Lists of terms
# --------------

def Env.len(es: List<&2, Bk.Term>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Env.len(rest)

# each term of es with each variable from c on moved up by k
def Env.shift(es: List<&2, Bk.Term>, +k: Nat, +c: Nat) -> List<&2, Bk.Term>:
  match es:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Ev.Term.shift(x, k, c), Env.shift(rest, k, c)}

# moved terms are as many
def len_shift(es: List<&2, Bk.Term>, +k: Nat, +c: Nat) -> {Env.len(es) == Env.len(Env.shift(es, k, c)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Env.len(rest), Env.len(Env.shift(rest, k, c)), len_shift(rest, k, c))

# Variables
# ---------

# i is below d + n and not below d: what is left of i without d is below n
def sub_lt(i: Nat, d: Nat, -n: Nat, h: {False{} == Nat.is_lt(i, d) : Bool}, g: {True{} == Nat.is_lt(i, Nat.add(d, n)) : Bool}) -> {True{} == Nat.is_lt(Nat.sub(i, d), n) : Bool}:
  match i d:
    case 0n 0n:
      g
    case 0n 1n+dp:
      K.ff({True{} == Nat.is_lt(Nat.sub(0n, 1n+dp), n) : Bool}, h)
    case 1n+ip 0n:
      g
    case 1n+ip 1n+dp:
      sub_lt(ip, dp, n, h, g)

# the term of a variable that es has a term for, in the terms moved up
def sub_shift(es: List<&2, Bk.Term>, j: Nat, +k: Nat, +c: Nat, h: {True{} == Nat.is_lt(j, Env.len(es)) : Bool}) -> {Ev.Term.shift(Ev.Env.sub(es, j), k, c) == Ev.Env.sub(Env.shift(es, k, c), j) : Bk.Term}:
  match es j:
    case Nil{} 0n:
      K.ft({Ev.Term.shift(Ev.Env.sub(Nil{}, 0n), k, c) == Ev.Env.sub(Env.shift(Nil{}, k, c), 0n) : Bk.Term}, h)
    case Nil{} 1n+p:
      K.ft({Ev.Term.shift(Ev.Env.sub(Nil{}, 1n+p), k, c) == Ev.Env.sub(Env.shift(Nil{}, k, c), 1n+p) : Bk.Term}, h)
    case Con{x, rest} 0n:
      {==}
    case Con{x, rest} 1n+p:
      sub_shift(rest, p, k, c, h)

def shift_subst.var(lt: Bool, +es: List<&2, Bk.Term>, +d: Nat, +i: Nat, +k: Nat, +hl: {lt == Nat.is_lt(i, d) : Bool}, hc: {True{} == Nat.is_lt(i, Nat.add(d, Env.len(es))) : Bool}) -> {Ev.Term.shift(Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(es, Nat.sub(i, d)), d, 0n)), k, d) == Ev.Term.lift.at(lt, i, Ev.Term.shift(Ev.Env.sub(Env.shift(es, k, 0n), Nat.sub(i, d)), d, 0n)) : Bk.Term}:
  match lt:
    case True{}:
      %hl :
        {Bk.Term.Var{Ev.Term.shift.at(_, i, k)} == Bk.Term.Var{i} : Bk.Term}
      {==}
    case False{}:
      %sub_shift(es, Nat.sub(i, d), k, 0n, sub_lt(i, d, Env.len(es), hl, hc)) :
        {Ev.Term.shift(Ev.Term.shift(Ev.Env.sub(es, Nat.sub(i, d)), d, 0n), k, d) == Ev.Term.shift(_, d, 0n) : Bk.Term}
      MS.shift_shift(Ev.Env.sub(es, Nat.sub(i, d)), d, 0n, k, 0n)

# Laws
# ----

# the shift, from under its d binders on, of a substitution that leaves no variable of the
# term free is the substitution of the shifted terms (Lean: ren_sub, for a closed term)
def shift_subst(+t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +k: Nat, +h: {Th.Term.is_closed(t, Nat.add(d, Env.len(es))) == True{} : Bool}) -> {Ev.Term.shift(Ev.Term.subst(t, es, d), k, d) == Ev.Term.subst(t, Env.shift(es, k, 0n), d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+p0}:
      %MS.lift_eq(es, d, p0) :
        {Ev.Term.shift(_, k, d) == Ev.Term.lift(Env.shift(es, k, 0n), d, p0) : Bk.Term}
      %MS.lift_eq(Env.shift(es, k, 0n), d, p0) :
        {Ev.Term.shift(Ev.Term.lift.at(Nat.is_lt(p0, d), p0, Ev.Term.shift(Ev.Env.sub(es, Nat.sub(p0, d)), d, 0n)), k, d) == _ : Bk.Term}
      shift_subst.var(Nat.is_lt(p0, d), es, d, p0, k, {==}, Equal.sym(Bool, Nat.is_lt(p0, Nat.add(d, Env.len(es))), True{}, h))
    case Bk.Term.Ref{+p0}:
      {==}
    case Bk.Term.Ann{+p0, +p1}:
      MS.Cg.Ann(Ev.Term.shift(Ev.Term.subst(p0, es, d), k, d), Ev.Term.subst(p0, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), shift_subst(p0, es, d, k, K.and.l(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), h)), shift_subst(p1, es, d, k, K.and.r(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Let{+p0, +p1, +p2}:
      MS.Cg.Let(p0, Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p2, es, 1n+d), k, 1n+d), Ev.Term.subst(p2, Env.shift(es, k, 0n), 1n+d), shift_subst(p1, es, d, k, K.and.l(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, 1n+Nat.add(d, Env.len(es))), h)), shift_subst(p2, es, 1n+d, k, K.and.r(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, 1n+Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Typ{+p0}:
      MS.Cg.Typ(Ev.Term.shift(Ev.Term.subst(p0, es, d), k, d), Ev.Term.subst(p0, Env.shift(es, k, 0n), d), shift_subst(p0, es, d, k, h))
    case Bk.Term.Min{+p0, +p1}:
      MS.Cg.Min(Ev.Term.shift(Ev.Term.subst(p0, es, d), k, d), Ev.Term.subst(p0, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), shift_subst(p0, es, d, k, K.and.l(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), h)), shift_subst(p1, es, d, k, K.and.r(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), h)))
    case Bk.Term.All{+p0, +p1, +p2}:
      MS.Cg.All(p0, Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p2, es, 1n+d), k, 1n+d), Ev.Term.subst(p2, Env.shift(es, k, 0n), 1n+d), shift_subst(p1, es, d, k, K.and.l(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, 1n+Nat.add(d, Env.len(es))), h)), shift_subst(p2, es, 1n+d, k, K.and.r(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, 1n+Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Lam{+p0, +p1}:
      MS.Cg.Lam(p0, Ev.Term.shift(Ev.Term.subst(p1, es, 1n+d), k, 1n+d), Ev.Term.subst(p1, Env.shift(es, k, 0n), 1n+d), shift_subst(p1, es, 1n+d, k, h))
    case Bk.Term.App{+p0, +p1, +p2}:
      MS.Cg.App(p0, Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p2, es, d), k, d), Ev.Term.subst(p2, Env.shift(es, k, 0n), d), shift_subst(p1, es, d, k, K.and.l(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)), shift_subst(p2, es, d, k, K.and.r(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Sig{+p0, +p1, +p2}:
      MS.Cg.Sig(p0, Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p2, es, 1n+d), k, 1n+d), Ev.Term.subst(p2, Env.shift(es, k, 0n), 1n+d), shift_subst(p1, es, d, k, K.and.l(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, 1n+Nat.add(d, Env.len(es))), h)), shift_subst(p2, es, 1n+d, k, K.and.r(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, 1n+Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Tup{+p0, +p1, +p2}:
      MS.Cg.Tup(p0, Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p2, es, d), k, d), Ev.Term.subst(p2, Env.shift(es, k, 0n), d), shift_subst(p1, es, d, k, K.and.l(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)), shift_subst(p2, es, d, k, K.and.r(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Prj{+p0}:
      MS.Cg.Prj(Ev.Term.shift(Ev.Term.subst(p0, es, d), k, d), Ev.Term.subst(p0, Env.shift(es, k, 0n), d), shift_subst(p0, es, d, k, h))
    case Bk.Term.Enu{+p0}:
      {==}
    case Bk.Term.Lab{+p0}:
      {==}
    case Bk.Term.Mat{+p0, +p1, +p2}:
      MS.Cg.Mat(p0, Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p2, es, d), k, d), Ev.Term.subst(p2, Env.shift(es, k, 0n), d), shift_subst(p1, es, d, k, K.and.l(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)), shift_subst(p2, es, d, k, K.and.r(Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      MS.Cg.Eql(Ev.Term.shift(Ev.Term.subst(p0, es, d), k, d), Ev.Term.subst(p0, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p1, es, d), k, d), Ev.Term.subst(p1, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p2, es, d), k, d), Ev.Term.subst(p2, Env.shift(es, k, 0n), d), shift_subst(p0, es, d, k, K.and.l(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), K.and.l(Bool.and(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es)))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h))), shift_subst(p1, es, d, k, K.and.r(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es))), K.and.l(Bool.and(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es)))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h))), shift_subst(p2, es, d, k, K.and.r(Bool.and(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, Nat.add(d, Env.len(es)))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      MS.Cg.Rwt(Ev.Term.shift(Ev.Term.subst(p0, es, d), k, d), Ev.Term.subst(p0, Env.shift(es, k, 0n), d), Ev.Term.shift(Ev.Term.subst(p1, es, 2n+d), k, 2n+d), Ev.Term.subst(p1, Env.shift(es, k, 0n), 2n+d), Ev.Term.shift(Ev.Term.subst(p2, es, d), k, d), Ev.Term.subst(p2, Env.shift(es, k, 0n), d), shift_subst(p0, es, d, k, K.and.l(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, 2n+Nat.add(d, Env.len(es))), K.and.l(Bool.and(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, 2n+Nat.add(d, Env.len(es)))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h))), shift_subst(p1, es, 2n+d, k, K.and.r(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, 2n+Nat.add(d, Env.len(es))), K.and.l(Bool.and(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, 2n+Nat.add(d, Env.len(es)))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h))), shift_subst(p2, es, d, k, K.and.r(Bool.and(Th.Term.is_closed(p0, Nat.add(d, Env.len(es))), Th.Term.is_closed(p1, 2n+Nat.add(d, Env.len(es)))), Th.Term.is_closed(p2, Nat.add(d, Env.len(es))), h)))

# a term with the terms es put in under 1 + d binders is the term with the variable 0 put in
# for itself, and es moved up by one, under d binders: for a term that es leaves no variable
# of free
def subst_var(+t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +h: {Th.Term.is_closed(t, Nat.add(1n+d, Env.len(es))) == True{} : Bool}) -> {Ev.Term.subst(t, es, 1n+d) == Ev.Term.subst(t, Con{Bk.Term.Var{0n}, Env.shift(es, 1n, 0n)}, d) : Bk.Term}:
  %Equal.sym(Bk.Term, Ev.Term.subst(t, Con{Bk.Term.Var{0n}, Env.shift(es, 1n, 0n)}, d), Ev.Term.subst(Ev.Term.subst(t, Env.shift(es, 1n, 0n), 1n+d), Con{Bk.Term.Var{0n}, Nil{}}, d), S.subst_inst.at(t, Env.shift(es, 1n, 0n), Bk.Term.Var{0n}, d)) :
    {Ev.Term.subst(t, es, 1n+d) == _ : Bk.Term}
  %shift_subst(t, es, 1n+d, 1n, h) :
    {Ev.Term.subst(t, es, 1n+d) == Ev.Term.subst(_, Con{Bk.Term.Var{0n}, Nil{}}, d) : Bk.Term}
  MS.pick_inst.at(Ev.Term.subst(t, es, 1n+d), d)
