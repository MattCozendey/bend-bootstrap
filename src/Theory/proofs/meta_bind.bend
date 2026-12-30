import Base
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ./meta_subst.bend as MS

# The kernel's substitution: a list of terms under one more binder
# ================================================================
#
# What a substitution of terms that were moved up is (shift_subst). The cases of the term forms
# are made by a script from a table of the forms.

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

def shift_subst.v(+es: List<&2, Bk.Term>, +d: Nat, +k: Nat, +i: Nat, +h: {Nat.is_lt(i, Nat.add(d, Env.len(es))) == True{} : Bool}) -> {Ev.Term.shift(Ev.Term.lift(es, d, i), k, d) == Ev.Term.lift(Env.shift(es, k, 0n), d, i) : Bk.Term}:
  %MS.lift_eq(es, d, i) : {Ev.Term.shift(_, k, d) == Ev.Term.lift(Env.shift(es, k, 0n), d, i) : Bk.Term}
  %MS.lift_eq(Env.shift(es, k, 0n), d, i) : {Ev.Term.shift(Ev.Term.lift.at(Nat.is_lt(i, d), i, Ev.Term.shift(Ev.Env.sub(es, Nat.sub(i, d)), d, 0n)), k, d) == _ : Bk.Term}
  shift_subst.var(Nat.is_lt(i, d), es, d, i, k, {==}, Equal.sym(Bool, Nat.is_lt(i, Nat.add(d, Env.len(es))), True{}, h))

# Laws
# ----

# the shift, from under its d binders on, of a substitution that leaves no variable of the
# term free is the substitution of the shifted terms (Lean: ren_sub, for a closed term)
def shift_subst(+t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +k: Nat, +h: {Th.Term.is_closed(t, Nat.add(d, Env.len(es))) == True{} : Bool}) -> {Ev.Term.shift(Ev.Term.subst(t, es, d), k, d) == Ev.Term.subst(t, Env.shift(es, k, 0n), d) : Bk.Term}:
  Vt.term.hom_eq_g(
    ~K.P2(List<&2, Bk.Term>, Nat), ~Nat, ~Nat.add,
    ~(c => d0 => u => Ev.Term.shift(Ev.Term.subst(u, K.p2.fst(List<&2, Bk.Term>, Nat, c), d0), K.p2.snd(List<&2, Bk.Term>, Nat, c), d0)),
    ~(c => d0 => u => Ev.Term.subst(u, Env.shift(K.p2.fst(List<&2, Bk.Term>, Nat, c), K.p2.snd(List<&2, Bk.Term>, Nat, c), 0n), d0)),
    ~(c => d0 => i => Ev.Term.shift(Ev.Term.lift(K.p2.fst(List<&2, Bk.Term>, Nat, c), d0, i), K.p2.snd(List<&2, Bk.Term>, Nat, c), d0)),
    ~(c => d0 => i => Ev.Term.lift(Env.shift(K.p2.fst(List<&2, Bk.Term>, Nat, c), K.p2.snd(List<&2, Bk.Term>, Nat, c), 0n), d0, i)),
    ~(_ => _ => m => Bk.Term.Ref{m}), ~(_ => _ => m => Bk.Term.Ref{m}),
    ~False{},
    ~(c => d0 => u => Th.Term.is_closed(u, Nat.add(d0, Env.len(K.p2.fst(List<&2, Bk.Term>, Nat, c))))),
    ~(c => d0 => i => Nat.is_lt(i, Nat.add(d0, Env.len(K.p2.fst(List<&2, Bk.Term>, Nat, c))))),
    ~(_ => _ => _ => True{}),
    ~(_ => _ => {==}), ~(_ => _ => {==}), ~(_ => _ => {==}),
    ~(c => d0 => i => h0 => shift_subst.v(K.p2.fst(List<&2, Bk.Term>, Nat, c), d0, K.p2.snd(List<&2, Bk.Term>, Nat, c), i, h0)),
    ~(_ => _ => _ => _ => {==}),
    t, (es, k), d, h)
