import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/word.bend as W
import ../impl.bend as T
import ../subst.bend as S
import ../show.bend as Sh
import ../meaning.bend as Mn

# Substitution: what it means
# ===========================
#
# Each function of ../subst.bend gives what the kernel's function gives on the meaning
# (../meaning.bend) of its arguments, with any names ns.

# The kernel's shift by 0
# -----------------------

def add_zero(i: Nat) -> {Nat.add(i, 0n) == i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(j, 0n), j, add_zero(j))

def shift_at_zero(lt: Bool, i: Nat) -> {Bk.Term.Var{Ev.Term.shift.at(lt, i, 0n)} == Bk.Term.Var{i} : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n}, Nat.add(i, 0n), i, add_zero(i))

# the kernel's shift by 0 changes nothing
def shift_zero(+t: Bk.Term, +c: Nat) -> {Ev.Term.shift(t, 0n, c) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{p1}:
      shift_at_zero(Nat.is_lt(p1, c), p1)
    case Bk.Term.Ref{p1}:
      {==}
    case Bk.Term.Ann{p1, p2}:
      %shift_zero(p1, c) : {Ev.Term.shift(Bk.Term.Ann{p1, p2}, 0n, c) == Bk.Term.Ann{_, p2} : Bk.Term}
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.Ann{p1, p2}, 0n, c) == Bk.Term.Ann{Ev.Term.shift(p1, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Let{p1, p2, p3}:
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.Let{p1, p2, p3}, 0n, c) == Bk.Term.Let{p1, _, p3} : Bk.Term}
      %shift_zero(p3, 1n+c) : {Ev.Term.shift(Bk.Term.Let{p1, p2, p3}, 0n, c) == Bk.Term.Let{p1, Ev.Term.shift(p2, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{p1}:
      %shift_zero(p1, c) : {Ev.Term.shift(Bk.Term.Typ{p1}, 0n, c) == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{p1, p2}:
      %shift_zero(p1, c) : {Ev.Term.shift(Bk.Term.Min{p1, p2}, 0n, c) == Bk.Term.Min{_, p2} : Bk.Term}
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.Min{p1, p2}, 0n, c) == Bk.Term.Min{Ev.Term.shift(p1, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.All{p1, p2, p3}:
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.All{p1, p2, p3}, 0n, c) == Bk.Term.All{p1, _, p3} : Bk.Term}
      %shift_zero(p3, 1n+c) : {Ev.Term.shift(Bk.Term.All{p1, p2, p3}, 0n, c) == Bk.Term.All{p1, Ev.Term.shift(p2, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{p1, p2}:
      %shift_zero(p2, 1n+c) : {Ev.Term.shift(Bk.Term.Lam{p1, p2}, 0n, c) == Bk.Term.Lam{p1, _} : Bk.Term}
      {==}
    case Bk.Term.App{p1, p2, p3}:
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.App{p1, p2, p3}, 0n, c) == Bk.Term.App{p1, _, p3} : Bk.Term}
      %shift_zero(p3, c) : {Ev.Term.shift(Bk.Term.App{p1, p2, p3}, 0n, c) == Bk.Term.App{p1, Ev.Term.shift(p2, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{p1, p2, p3}:
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.Sig{p1, p2, p3}, 0n, c) == Bk.Term.Sig{p1, _, p3} : Bk.Term}
      %shift_zero(p3, 1n+c) : {Ev.Term.shift(Bk.Term.Sig{p1, p2, p3}, 0n, c) == Bk.Term.Sig{p1, Ev.Term.shift(p2, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{p1, p2, p3}:
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.Tup{p1, p2, p3}, 0n, c) == Bk.Term.Tup{p1, _, p3} : Bk.Term}
      %shift_zero(p3, c) : {Ev.Term.shift(Bk.Term.Tup{p1, p2, p3}, 0n, c) == Bk.Term.Tup{p1, Ev.Term.shift(p2, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{p1}:
      %shift_zero(p1, c) : {Ev.Term.shift(Bk.Term.Prj{p1}, 0n, c) == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{p1}:
      {==}
    case Bk.Term.Lab{p1}:
      {==}
    case Bk.Term.Mat{p1, p2, p3}:
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.Mat{p1, p2, p3}, 0n, c) == Bk.Term.Mat{p1, _, p3} : Bk.Term}
      %shift_zero(p3, c) : {Ev.Term.shift(Bk.Term.Mat{p1, p2, p3}, 0n, c) == Bk.Term.Mat{p1, Ev.Term.shift(p2, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{p1, p2, p3}:
      %shift_zero(p1, c) : {Ev.Term.shift(Bk.Term.Eql{p1, p2, p3}, 0n, c) == Bk.Term.Eql{_, p2, p3} : Bk.Term}
      %shift_zero(p2, c) : {Ev.Term.shift(Bk.Term.Eql{p1, p2, p3}, 0n, c) == Bk.Term.Eql{Ev.Term.shift(p1, 0n, c), _, p3} : Bk.Term}
      %shift_zero(p3, c) : {Ev.Term.shift(Bk.Term.Eql{p1, p2, p3}, 0n, c) == Bk.Term.Eql{Ev.Term.shift(p1, 0n, c), Ev.Term.shift(p2, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{p1, p2, p3}:
      %shift_zero(p1, c) : {Ev.Term.shift(Bk.Term.Rwt{p1, p2, p3}, 0n, c) == Bk.Term.Rwt{_, p2, p3} : Bk.Term}
      %shift_zero(p2, 2n+c) : {Ev.Term.shift(Bk.Term.Rwt{p1, p2, p3}, 0n, c) == Bk.Term.Rwt{Ev.Term.shift(p1, 0n, c), _, p3} : Bk.Term}
      %shift_zero(p3, c) : {Ev.Term.shift(Bk.Term.Rwt{p1, p2, p3}, 0n, c) == Bk.Term.Rwt{Ev.Term.shift(p1, 0n, c), Ev.Term.shift(p2, 0n, 2n+c), _} : Bk.Term}
      {==}

# Shift
# -----

def shift_at_back(lt: Bool, i: Nat, d: Nat) -> {Bk.Term.Var{S.Tm.shift.at(lt, i, d)} == Bk.Term.Var{Ev.Term.shift.at(lt, i, d)} : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      {==}

# the meaning of a shifted term is the kernel's shift of its meaning
def shift_back(+ns: Sh.Names, +t: T.Tm, +d: Nat, +c: Nat) -> {Mn.Tm.back(ns, S.Tm.shift(t, d, c)) == Ev.Term.shift(Mn.Tm.back(ns, t), d, c) : Bk.Term}:
  match t:
    case T.Tm.Var{p1}:
      shift_at_back(Nat.is_lt(p1, c), p1, d)
    case T.Tm.Ref{p1}:
      {==}
    case T.Tm.Out{p1}:
      {==}
    case T.Tm.Ann{p1, p2}:
      %shift_back(ns, p1, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Ann{p1, p2}, d, c)) == Bk.Term.Ann{_, Ev.Term.shift(Mn.Tm.back(ns, p2), d, c)} : Bk.Term}
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Ann{p1, p2}, d, c)) == Bk.Term.Ann{Mn.Tm.back(ns, S.Tm.shift(p1, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Let{p1, p2, p3}:
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Let{p1, p2, p3}, d, c)) == Bk.Term.Let{p1, _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, 1n+c)} : Bk.Term}
      %shift_back(ns, p3, d, 1n+c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Let{p1, p2, p3}, d, c)) == Bk.Term.Let{p1, Mn.Tm.back(ns, S.Tm.shift(p2, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Typ{p1}:
      %shift_back(ns, p1, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Typ{p1}, d, c)) == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case T.Tm.Min{p1, p2}:
      %shift_back(ns, p1, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Min{p1, p2}, d, c)) == Bk.Term.Min{_, Ev.Term.shift(Mn.Tm.back(ns, p2), d, c)} : Bk.Term}
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Min{p1, p2}, d, c)) == Bk.Term.Min{Mn.Tm.back(ns, S.Tm.shift(p1, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.All{p1, p2, p3}:
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.All{p1, p2, p3}, d, c)) == Bk.Term.All{p1, _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, 1n+c)} : Bk.Term}
      %shift_back(ns, p3, d, 1n+c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.All{p1, p2, p3}, d, c)) == Bk.Term.All{p1, Mn.Tm.back(ns, S.Tm.shift(p2, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Lam{p1, p2}:
      %shift_back(ns, p2, d, 1n+c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Lam{p1, p2}, d, c)) == Bk.Term.Lam{p1, _} : Bk.Term}
      {==}
    case T.Tm.App{p1, p2, p3}:
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.App{p1, p2, p3}, d, c)) == Bk.Term.App{p1, _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, c)} : Bk.Term}
      %shift_back(ns, p3, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.App{p1, p2, p3}, d, c)) == Bk.Term.App{p1, Mn.Tm.back(ns, S.Tm.shift(p2, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Sig{p1, p2, p3}:
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Sig{p1, p2, p3}, d, c)) == Bk.Term.Sig{p1, _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, 1n+c)} : Bk.Term}
      %shift_back(ns, p3, d, 1n+c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Sig{p1, p2, p3}, d, c)) == Bk.Term.Sig{p1, Mn.Tm.back(ns, S.Tm.shift(p2, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Tup{p1, p2, p3}:
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Tup{p1, p2, p3}, d, c)) == Bk.Term.Tup{p1, _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, c)} : Bk.Term}
      %shift_back(ns, p3, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Tup{p1, p2, p3}, d, c)) == Bk.Term.Tup{p1, Mn.Tm.back(ns, S.Tm.shift(p2, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Prj{p1}:
      %shift_back(ns, p1, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Prj{p1}, d, c)) == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case T.Tm.Enu{p1}:
      {==}
    case T.Tm.Lab{p1}:
      {==}
    case T.Tm.Mat{p1, p2, p3}:
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Mat{p1, p2, p3}, d, c)) == Bk.Term.Mat{Mn.Label.back(ns, p1), _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, c)} : Bk.Term}
      %shift_back(ns, p3, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Mat{p1, p2, p3}, d, c)) == Bk.Term.Mat{Mn.Label.back(ns, p1), Mn.Tm.back(ns, S.Tm.shift(p2, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{p1, p2, p3}:
      %shift_back(ns, p1, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Eql{p1, p2, p3}, d, c)) == Bk.Term.Eql{_, Ev.Term.shift(Mn.Tm.back(ns, p2), d, c), Ev.Term.shift(Mn.Tm.back(ns, p3), d, c)} : Bk.Term}
      %shift_back(ns, p2, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Eql{p1, p2, p3}, d, c)) == Bk.Term.Eql{Mn.Tm.back(ns, S.Tm.shift(p1, d, c)), _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, c)} : Bk.Term}
      %shift_back(ns, p3, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Eql{p1, p2, p3}, d, c)) == Bk.Term.Eql{Mn.Tm.back(ns, S.Tm.shift(p1, d, c)), Mn.Tm.back(ns, S.Tm.shift(p2, d, c)), _} : Bk.Term}
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{p1, p2, p3}:
      %shift_back(ns, p1, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Rwt{p1, p2, p3}, d, c)) == Bk.Term.Rwt{_, Ev.Term.shift(Mn.Tm.back(ns, p2), d, 2n+c), Ev.Term.shift(Mn.Tm.back(ns, p3), d, c)} : Bk.Term}
      %shift_back(ns, p2, d, 2n+c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Rwt{p1, p2, p3}, d, c)) == Bk.Term.Rwt{Mn.Tm.back(ns, S.Tm.shift(p1, d, c)), _, Ev.Term.shift(Mn.Tm.back(ns, p3), d, c)} : Bk.Term}
      %shift_back(ns, p3, d, c) : {Mn.Tm.back(ns, S.Tm.shift(T.Tm.Rwt{p1, p2, p3}, d, c)) == Bk.Term.Rwt{Mn.Tm.back(ns, S.Tm.shift(p1, d, c)), Mn.Tm.back(ns, S.Tm.shift(p2, d, 2n+c)), _} : Bk.Term}
      {==}

# Substitution
# ------------

# the meaning of what e has for a variable
def sub_back(+ns: Sh.Names, +e: List<&2, T.Tm>, +i: Nat) -> {Mn.Tm.back(ns, S.Env.sub(e, i)) == Ev.Env.sub(Mn.Env.back(ns, e), i) : Bk.Term}:
  match e i:
    case Nil{} j:
      {==}
    case Con{x, rest} 0n:
      {==}
    case Con{x, rest} 1n+j:
      sub_back(ns, rest, j)

def shifted_sub_back(+ns: Sh.Names, +e: List<&2, T.Tm>, +n: Nat, +d: Nat) -> {Mn.Tm.back(ns, S.Tm.shift(S.Env.sub(e, n), d, 0n)) == Ev.Term.shift(Ev.Env.sub(Mn.Env.back(ns, e), n), d, 0n) : Bk.Term}:
  %sub_back(ns, e, n) : {Mn.Tm.back(ns, S.Tm.shift(S.Env.sub(e, n), d, 0n)) == Ev.Term.shift(_, d, 0n) : Bk.Term}
  shift_back(ns, S.Env.sub(e, n), d, 0n)

# under no binder the solver shifts by 0, where the kernel does not shift
def lift_zero(+ns: Sh.Names, +e: List<&2, T.Tm>, +n: Nat) -> {Mn.Tm.back(ns, S.Tm.shift(S.Env.sub(e, n), 0n, 0n)) == Ev.Env.sub(Mn.Env.back(ns, e), n) : Bk.Term}:
  %shift_zero(Ev.Env.sub(Mn.Env.back(ns, e), n), 0n) : {Mn.Tm.back(ns, S.Tm.shift(S.Env.sub(e, n), 0n, 0n)) == _ : Bk.Term}
  shifted_sub_back(ns, e, n, 0n)

def lift_at_back(-ns: Sh.Names, lt: Bool, i: Nat, -v: T.Tm, -w: Bk.Term, h: {Mn.Tm.back(ns, v) == w : Bk.Term}) -> {Mn.Tm.back(ns, S.Tm.lift.at(lt, i, u => v)) == Ev.Term.lift.at(lt, i, w) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      h

def lift_back(+ns: Sh.Names, +e: List<&2, T.Tm>, +d: Nat, +i: Nat) -> {Mn.Tm.back(ns, S.Tm.lift(e, d, i)) == Ev.Term.lift(Mn.Env.back(ns, e), d, i) : Bk.Term}:
  match d:
    case 0n:
      match i:
        case 0n:
          lift_zero(ns, e, 0n)
        case 1n+j:
          lift_zero(ns, e, 1n+j)
    case 1n+p:
      lift_at_back(
        ns,
        Nat.is_lt(i, 1n+p),
        i,
        S.Tm.shift(S.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n),
        Ev.Term.shift(Ev.Env.sub(Mn.Env.back(ns, e), Nat.sub(i, 1n+p)), 1n+p, 0n),
        shifted_sub_back(ns, e, Nat.sub(i, 1n+p), 1n+p)
      )

# the meaning of a term with e put in is the kernel's substitution of the meanings of e into
# its meaning
def subst_back(+ns: Sh.Names, +t: T.Tm, +e: List<&2, T.Tm>, +d: Nat) -> {Mn.Tm.back(ns, S.Tm.subst(t, e, d)) == Ev.Term.subst(Mn.Tm.back(ns, t), Mn.Env.back(ns, e), d) : Bk.Term}:
  match t:
    case T.Tm.Var{p1}:
      lift_back(ns, e, d, p1)
    case T.Tm.Ref{p1}:
      {==}
    case T.Tm.Out{p1}:
      {==}
    case T.Tm.Ann{p1, p2}:
      %subst_back(ns, p1, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Ann{p1, p2}, e, d)) == Bk.Term.Ann{_, Ev.Term.subst(Mn.Tm.back(ns, p2), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Ann{p1, p2}, e, d)) == Bk.Term.Ann{Mn.Tm.back(ns, S.Tm.subst(p1, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Let{p1, p2, p3}:
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Let{p1, p2, p3}, e, d)) == Bk.Term.Let{p1, _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), 1n+d)} : Bk.Term}
      %subst_back(ns, p3, e, 1n+d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Let{p1, p2, p3}, e, d)) == Bk.Term.Let{p1, Mn.Tm.back(ns, S.Tm.subst(p2, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Typ{p1}:
      %subst_back(ns, p1, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Typ{p1}, e, d)) == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case T.Tm.Min{p1, p2}:
      %subst_back(ns, p1, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Min{p1, p2}, e, d)) == Bk.Term.Min{_, Ev.Term.subst(Mn.Tm.back(ns, p2), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Min{p1, p2}, e, d)) == Bk.Term.Min{Mn.Tm.back(ns, S.Tm.subst(p1, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.All{p1, p2, p3}:
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.All{p1, p2, p3}, e, d)) == Bk.Term.All{p1, _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), 1n+d)} : Bk.Term}
      %subst_back(ns, p3, e, 1n+d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.All{p1, p2, p3}, e, d)) == Bk.Term.All{p1, Mn.Tm.back(ns, S.Tm.subst(p2, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Lam{p1, p2}:
      %subst_back(ns, p2, e, 1n+d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Lam{p1, p2}, e, d)) == Bk.Term.Lam{p1, _} : Bk.Term}
      {==}
    case T.Tm.App{p1, p2, p3}:
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.App{p1, p2, p3}, e, d)) == Bk.Term.App{p1, _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p3, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.App{p1, p2, p3}, e, d)) == Bk.Term.App{p1, Mn.Tm.back(ns, S.Tm.subst(p2, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Sig{p1, p2, p3}:
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Sig{p1, p2, p3}, e, d)) == Bk.Term.Sig{p1, _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), 1n+d)} : Bk.Term}
      %subst_back(ns, p3, e, 1n+d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Sig{p1, p2, p3}, e, d)) == Bk.Term.Sig{p1, Mn.Tm.back(ns, S.Tm.subst(p2, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Tup{p1, p2, p3}:
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Tup{p1, p2, p3}, e, d)) == Bk.Term.Tup{p1, _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p3, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Tup{p1, p2, p3}, e, d)) == Bk.Term.Tup{p1, Mn.Tm.back(ns, S.Tm.subst(p2, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Prj{p1}:
      %subst_back(ns, p1, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Prj{p1}, e, d)) == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case T.Tm.Enu{p1}:
      {==}
    case T.Tm.Lab{p1}:
      {==}
    case T.Tm.Mat{p1, p2, p3}:
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Mat{p1, p2, p3}, e, d)) == Bk.Term.Mat{Mn.Label.back(ns, p1), _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p3, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Mat{p1, p2, p3}, e, d)) == Bk.Term.Mat{Mn.Label.back(ns, p1), Mn.Tm.back(ns, S.Tm.subst(p2, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{p1, p2, p3}:
      %subst_back(ns, p1, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Eql{p1, p2, p3}, e, d)) == Bk.Term.Eql{_, Ev.Term.subst(Mn.Tm.back(ns, p2), Mn.Env.back(ns, e), d), Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p2, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Eql{p1, p2, p3}, e, d)) == Bk.Term.Eql{Mn.Tm.back(ns, S.Tm.subst(p1, e, d)), _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p3, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Eql{p1, p2, p3}, e, d)) == Bk.Term.Eql{Mn.Tm.back(ns, S.Tm.subst(p1, e, d)), Mn.Tm.back(ns, S.Tm.subst(p2, e, d)), _} : Bk.Term}
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{p1, p2, p3}:
      %subst_back(ns, p1, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Rwt{p1, p2, p3}, e, d)) == Bk.Term.Rwt{_, Ev.Term.subst(Mn.Tm.back(ns, p2), Mn.Env.back(ns, e), 2n+d), Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p2, e, 2n+d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Rwt{p1, p2, p3}, e, d)) == Bk.Term.Rwt{Mn.Tm.back(ns, S.Tm.subst(p1, e, d)), _, Ev.Term.subst(Mn.Tm.back(ns, p3), Mn.Env.back(ns, e), d)} : Bk.Term}
      %subst_back(ns, p3, e, d) : {Mn.Tm.back(ns, S.Tm.subst(T.Tm.Rwt{p1, p2, p3}, e, d)) == Bk.Term.Rwt{Mn.Tm.back(ns, S.Tm.subst(p1, e, d)), Mn.Tm.back(ns, S.Tm.subst(p2, e, 2n+d)), _} : Bk.Term}
      {==}

# the meaning of f with v put in for its variable 0
def inst_back(+ns: Sh.Names, +f: T.Tm, +v: T.Tm) -> {Mn.Tm.back(ns, S.Tm.inst(f, v)) == Ev.Term.inst(Mn.Tm.back(ns, f), Mn.Tm.back(ns, v)) : Bk.Term}:
  subst_back(ns, f, Con{v, Nil{}}, 0n)

# the meaning of t under one more binder
def up_back(+ns: Sh.Names, +t: T.Tm) -> {Mn.Tm.back(ns, S.Tm.up(t)) == Th.Term.up(Mn.Tm.back(ns, t)) : Bk.Term}:
  shift_back(ns, t, 1n, 0n)

# the meaning of a pair match's motive at the pair of its two new variables
def at_pair_back(+ns: Sh.Names, +r: Bk.Quan, +P: T.Tm) -> {Mn.Tm.back(ns, S.Tm.at_pair(r, P)) == Th.Term.at_pair(r, Mn.Tm.back(ns, P)) : Bk.Term}:
  %shift_back(ns, P, 2n, 1n) : {Mn.Tm.back(ns, S.Tm.at_pair(r, P)) == Ev.Term.subst(_, [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}], 0n) : Bk.Term}
  subst_back(ns, S.Tm.shift(P, 2n, 1n), [T.Tm.Tup{r, T.Tm.Var{1n}, T.Tm.Var{0n}}], 0n)

# The same term
# -------------

def rest_l(a: Bool, -k: Unit -> Bool, h: {Nm.Name.rest(a, k) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def rest_r(a: Bool, -k: Unit -> Bool, h: {Nm.Name.rest(a, k) == True{} : Bool}) -> {k(Unit{}) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({k(Unit{}) == True{} : Bool}, h)

def quan_same(a: Bk.Quan, b: Bk.Quan, h: {Th.Quan.is_eq(a, b) == True{} : Bool}) -> {a == b : Bk.Quan}:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def byte_same(+a: Word(8n), +b: Word(8n), h: {Sd.Byte.is_eq(a, b) == True{} : Bool}) -> {a == b : Word(8n)}:
  W.eq.word(8n, a, b, W.is_eq.cmp(Word.cmp(8n, a, b), h))

def name_same(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h: {Nm.Name.same(j, k) == True{} : Bool}) -> {j == k : List<&2, Word(8n)>}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{b, s}:
      K.ff({Nil{} == Con{b, s} : List<&2, Word(8n)>}, h)
    case Con{a, r} Nil{}:
      K.ff({Con{a, r} == Nil{} : List<&2, Word(8n)>}, h)
    case Con{a, r} Con{b, s}:
      %byte_same(a, b, rest_l(Sd.Byte.is_eq(a, b), u => Nm.Name.same(r, s), h)) : {Con{a, r} == Con{_, s} : List<&2, Word(8n)>}
      %name_same(r, s, rest_r(Sd.Byte.is_eq(a, b), u => Nm.Name.same(r, s), h)) : {Con{a, r} == Con{a, _} : List<&2, Word(8n)>}
      {==}

def label_same(a: T.Label, b: T.Label, h: {T.Label.is_eq(a, b) == True{} : Bool}) -> {a == b : T.Label}:
  match a b:
    case T.Label{i} T.Label{j}:
      Equal.cong(Nat, T.Label, n => T.Label{n}, i, j, K.eq.nat(i, j, h))

def labels_same(+ks: List<&2, T.Label>, +js: List<&2, T.Label>, +h: {S.Labels.is_eq(ks, js) == True{} : Bool}) -> {ks == js : List<&2, T.Label>}:
  match ks js:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{j, jt}:
      K.ff({Nil{} == Con{j, jt} : List<&2, T.Label>}, h)
    case Con{k, kt} Nil{}:
      K.ff({Con{k, kt} == Nil{} : List<&2, T.Label>}, h)
    case Con{k, kt} Con{j, jt}:
      %label_same(k, j, rest_l(T.Label.is_eq(k, j), u => S.Labels.is_eq(kt, jt), h)) : {Con{k, kt} == Con{_, jt} : List<&2, T.Label>}
      %labels_same(kt, jt, rest_r(T.Label.is_eq(k, j), u => S.Labels.is_eq(kt, jt), h)) : {Con{k, kt} == Con{k, _} : List<&2, T.Label>}
      {==}

# two terms that Tm.is_eq takes as the same are the same term
def is_eq_same(+a: T.Tm, +b: T.Tm, +h: {S.Tm.is_eq(a, b) == True{} : Bool}) -> {a == b : T.Tm}:
  match a b:
    case T.Tm.Var{p1} T.Tm.Var{q1}:
      %K.eq.nat(p1, q1, h) : {T.Tm.Var{p1} == T.Tm.Var{_} : T.Tm}
      {==}
    case T.Tm.Var{p1} T.Tm.Ref{q1}:
      K.ff({T.Tm.Var{p1} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Out{q1}:
      K.ff({T.Tm.Var{p1} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Var{p1} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Typ{q1}:
      K.ff({T.Tm.Var{p1} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Var{p1} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Var{p1} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Prj{q1}:
      K.ff({T.Tm.Var{p1} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Enu{q1}:
      K.ff({T.Tm.Var{p1} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Lab{q1}:
      K.ff({T.Tm.Var{p1} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Efq{}:
      K.ff({T.Tm.Var{p1} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Rfl{}:
      K.ff({T.Tm.Var{p1} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Var{p1} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Var{p1} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Var{q1}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Ref{q1}:
      %K.eq.nat(p1, q1, h) : {T.Tm.Ref{p1} == T.Tm.Ref{_} : T.Tm}
      {==}
    case T.Tm.Ref{p1} T.Tm.Out{q1}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Typ{q1}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Prj{q1}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Enu{q1}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Lab{q1}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Efq{}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Rfl{}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Ref{p1} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Ref{p1} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Var{q1}:
      K.ff({T.Tm.Out{p1} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Ref{q1}:
      K.ff({T.Tm.Out{p1} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Out{q1}:
      %name_same(p1, q1, h) : {T.Tm.Out{p1} == T.Tm.Out{_} : T.Tm}
      {==}
    case T.Tm.Out{p1} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Out{p1} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Typ{q1}:
      K.ff({T.Tm.Out{p1} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Out{p1} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Out{p1} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Prj{q1}:
      K.ff({T.Tm.Out{p1} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Enu{q1}:
      K.ff({T.Tm.Out{p1} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Lab{q1}:
      K.ff({T.Tm.Out{p1} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Efq{}:
      K.ff({T.Tm.Out{p1} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Rfl{}:
      K.ff({T.Tm.Out{p1} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Out{p1} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Out{p1} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Var{q1}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Ref{q1}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Out{q1}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Ann{q1, q2}:
      %is_eq_same(p1, q1, rest_l(S.Tm.is_eq(p1, q1), u => S.Tm.is_eq(p2, q2), h)) : {T.Tm.Ann{p1, p2} == T.Tm.Ann{_, q2} : T.Tm}
      %is_eq_same(p2, q2, rest_r(S.Tm.is_eq(p1, q1), u => S.Tm.is_eq(p2, q2), h)) : {T.Tm.Ann{p1, p2} == T.Tm.Ann{p1, _} : T.Tm}
      {==}
    case T.Tm.Ann{p1, p2} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Typ{q1}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Prj{q1}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Enu{q1}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Lab{q1}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Efq{}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Rfl{}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Ann{p1, p2} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Ann{p1, p2} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      %quan_same(p1, q1, rest_l(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.Let{p1, p2, p3} == T.Tm.Let{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Let{p1, p2, p3} == T.Tm.Let{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Let{p1, p2, p3} == T.Tm.Let{p1, p2, _} : T.Tm}
      {==}
    case T.Tm.Let{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Let{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Let{p1, p2, p3} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Var{q1}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Ref{q1}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Out{q1}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Typ{q1}:
      %is_eq_same(p1, q1, h) : {T.Tm.Typ{p1} == T.Tm.Typ{_} : T.Tm}
      {==}
    case T.Tm.Typ{p1} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Prj{q1}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Enu{q1}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Lab{q1}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Efq{}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Rfl{}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Typ{p1} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Typ{p1} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Var{q1}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Ref{q1}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Out{q1}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Typ{q1}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Min{q1, q2}:
      %is_eq_same(p1, q1, rest_l(S.Tm.is_eq(p1, q1), u => S.Tm.is_eq(p2, q2), h)) : {T.Tm.Min{p1, p2} == T.Tm.Min{_, q2} : T.Tm}
      %is_eq_same(p2, q2, rest_r(S.Tm.is_eq(p1, q1), u => S.Tm.is_eq(p2, q2), h)) : {T.Tm.Min{p1, p2} == T.Tm.Min{p1, _} : T.Tm}
      {==}
    case T.Tm.Min{p1, p2} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Prj{q1}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Enu{q1}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Lab{q1}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Efq{}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Rfl{}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Min{p1, p2} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Min{p1, p2} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      %quan_same(p1, q1, rest_l(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.All{p1, p2, p3} == T.Tm.All{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.All{p1, p2, p3} == T.Tm.All{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.All{p1, p2, p3} == T.Tm.All{p1, p2, _} : T.Tm}
      {==}
    case T.Tm.All{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.All{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.All{p1, p2, p3} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Var{q1}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Ref{q1}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Out{q1}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Typ{q1}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Lam{q1, q2}:
      %quan_same(p1, q1, rest_l(Th.Quan.is_eq(p1, q1), u => S.Tm.is_eq(p2, q2), h)) : {T.Tm.Lam{p1, p2} == T.Tm.Lam{_, q2} : T.Tm}
      %is_eq_same(p2, q2, rest_r(Th.Quan.is_eq(p1, q1), u => S.Tm.is_eq(p2, q2), h)) : {T.Tm.Lam{p1, p2} == T.Tm.Lam{p1, _} : T.Tm}
      {==}
    case T.Tm.Lam{p1, p2} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Prj{q1}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Enu{q1}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Lab{q1}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Efq{}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Rfl{}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Lam{p1, p2} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Lam{p1, p2} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      %quan_same(p1, q1, rest_l(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.App{p1, p2, p3} == T.Tm.App{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.App{p1, p2, p3} == T.Tm.App{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.App{p1, p2, p3} == T.Tm.App{p1, p2, _} : T.Tm}
      {==}
    case T.Tm.App{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.App{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.App{p1, p2, p3} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      %quan_same(p1, q1, rest_l(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.Sig{p1, p2, p3} == T.Tm.Sig{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Sig{p1, p2, p3} == T.Tm.Sig{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Sig{p1, p2, p3} == T.Tm.Sig{p1, p2, _} : T.Tm}
      {==}
    case T.Tm.Sig{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Sig{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Sig{p1, p2, p3} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      %quan_same(p1, q1, rest_l(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.Tup{p1, p2, p3} == T.Tm.Tup{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Tup{p1, p2, p3} == T.Tm.Tup{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(Th.Quan.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Tup{p1, p2, p3} == T.Tm.Tup{p1, p2, _} : T.Tm}
      {==}
    case T.Tm.Tup{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Tup{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Tup{p1, p2, p3} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Var{q1}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Ref{q1}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Out{q1}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Typ{q1}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Prj{q1}:
      %is_eq_same(p1, q1, h) : {T.Tm.Prj{p1} == T.Tm.Prj{_} : T.Tm}
      {==}
    case T.Tm.Prj{p1} T.Tm.Enu{q1}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Lab{q1}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Efq{}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Rfl{}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Prj{p1} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Prj{p1} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Var{q1}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Ref{q1}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Out{q1}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Typ{q1}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Prj{q1}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Enu{q1}:
      %labels_same(p1, q1, h) : {T.Tm.Enu{p1} == T.Tm.Enu{_} : T.Tm}
      {==}
    case T.Tm.Enu{p1} T.Tm.Lab{q1}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Efq{}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Rfl{}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Enu{p1} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Enu{p1} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Var{q1}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Ref{q1}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Out{q1}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Typ{q1}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Prj{q1}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Enu{q1}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Lab{q1}:
      %label_same(p1, q1, h) : {T.Tm.Lab{p1} == T.Tm.Lab{_} : T.Tm}
      {==}
    case T.Tm.Lab{p1} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Efq{}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Rfl{}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Lab{p1} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Lab{p1} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      %label_same(p1, q1, rest_l(T.Label.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.Mat{p1, p2, p3} == T.Tm.Mat{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(T.Label.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Mat{p1, p2, p3} == T.Tm.Mat{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(T.Label.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Mat{p1, p2, p3} == T.Tm.Mat{p1, p2, _} : T.Tm}
      {==}
    case T.Tm.Mat{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Mat{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Mat{p1, p2, p3} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Var{q1}:
      K.ff({T.Tm.Efq{} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Ref{q1}:
      K.ff({T.Tm.Efq{} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Out{q1}:
      K.ff({T.Tm.Efq{} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Efq{} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Typ{q1}:
      K.ff({T.Tm.Efq{} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Efq{} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Efq{} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Prj{q1}:
      K.ff({T.Tm.Efq{} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Enu{q1}:
      K.ff({T.Tm.Efq{} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Lab{q1}:
      K.ff({T.Tm.Efq{} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Efq{}:
      {==}
    case T.Tm.Efq{} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Rfl{}:
      K.ff({T.Tm.Efq{} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Efq{} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Efq{} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      %is_eq_same(p1, q1, rest_l(S.Tm.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.Eql{p1, p2, p3} == T.Tm.Eql{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(S.Tm.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Eql{p1, p2, p3} == T.Tm.Eql{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(S.Tm.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Eql{p1, p2, p3} == T.Tm.Eql{p1, p2, _} : T.Tm}
      {==}
    case T.Tm.Eql{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Eql{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Eql{p1, p2, p3} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Var{q1}:
      K.ff({T.Tm.Rfl{} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Ref{q1}:
      K.ff({T.Tm.Rfl{} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Out{q1}:
      K.ff({T.Tm.Rfl{} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Rfl{} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Typ{q1}:
      K.ff({T.Tm.Rfl{} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Rfl{} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Rfl{} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Prj{q1}:
      K.ff({T.Tm.Rfl{} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Enu{q1}:
      K.ff({T.Tm.Rfl{} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Lab{q1}:
      K.ff({T.Tm.Rfl{} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Efq{}:
      K.ff({T.Tm.Rfl{} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rfl{} T.Tm.Rfl{}:
      {==}
    case T.Tm.Rfl{} T.Tm.Rwt{q1, q2, q3}:
      K.ff({T.Tm.Rfl{} == T.Tm.Rwt{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Var{q1}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Var{q1} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Ref{q1}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Ref{q1} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Out{q1}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Out{q1} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Ann{q1, q2}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Ann{q1, q2} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Let{q1, q2, q3}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Let{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Typ{q1}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Typ{q1} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Min{q1, q2}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Min{q1, q2} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.All{q1, q2, q3}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.All{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Lam{q1, q2}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Lam{q1, q2} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.App{q1, q2, q3}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.App{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Sig{q1, q2, q3}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Sig{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Tup{q1, q2, q3}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Tup{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Prj{q1}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Prj{q1} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Enu{q1}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Enu{q1} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Lab{q1}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Lab{q1} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Mat{q1, q2, q3}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Mat{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Efq{}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Efq{} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Eql{q1, q2, q3}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Eql{q1, q2, q3} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Rfl{}:
      K.ff({T.Tm.Rwt{p1, p2, p3} == T.Tm.Rfl{} : T.Tm}, h)
    case T.Tm.Rwt{p1, p2, p3} T.Tm.Rwt{q1, q2, q3}:
      %is_eq_same(p1, q1, rest_l(S.Tm.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h)) : {T.Tm.Rwt{p1, p2, p3} == T.Tm.Rwt{_, q2, q3} : T.Tm}
      %is_eq_same(p2, q2, rest_l(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(S.Tm.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Rwt{p1, p2, p3} == T.Tm.Rwt{p1, _, q3} : T.Tm}
      %is_eq_same(p3, q3, rest_r(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3), rest_r(S.Tm.is_eq(p1, q1), u => Nm.Name.rest(S.Tm.is_eq(p2, q2), u => S.Tm.is_eq(p3, q3)), h))) : {T.Tm.Rwt{p1, p2, p3} == T.Tm.Rwt{p1, p2, _} : T.Tm}
      {==}

# two terms that Tm.is_eq takes as the same mean the same term of the book
def is_eq_sound(+ns: Sh.Names, +a: T.Tm, +b: T.Tm, +h: {S.Tm.is_eq(a, b) == True{} : Bool}) -> {Mn.Tm.back(ns, a) == Mn.Tm.back(ns, b) : Bk.Term}:
  %is_eq_same(a, b, h) : {Mn.Tm.back(ns, a) == Mn.Tm.back(ns, _) : Bk.Term}
  {==}
