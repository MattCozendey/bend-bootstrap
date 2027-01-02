# Prims: a Ren on terms and books
# ===============================
#
# Term.ren goes into each part of a term the same way, so it commutes with what
# Eval builds terms with. Only Book.get looks at names, and there r must be a
# swap.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../impl.bend as Pm
import ./rn_name.bend as N
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# What a Ren does to the parts of Eval
# ------------------------------------

def ren.subst(r: Pm.Ren, t: Bk.Term, e: List<&2, Bk.Term>, d: Nat) -> Bk.Term:
  Pm.Term.ren(r, El.Term.subst(t, e, d))

def ren.shift(r: Pm.Ren, t: Bk.Term, d: Nat, c: Nat) -> Bk.Term:
  Pm.Term.ren(r, El.Term.shift(t, d, c))

def shift.ren(r: Pm.Ren, t: Bk.Term, d: Nat, c: Nat) -> Bk.Term:
  El.Term.shift(Pm.Term.ren(r, t), d, c)

def Env.ren(+r: Pm.Ren, e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      e
    case Con{t, rest}:
      Con{Pm.Term.ren(r, t), Env.ren(r, rest)}

def subst.ren(+r: Pm.Ren, t: Bk.Term, e: List<&2, Bk.Term>, d: Nat) -> Bk.Term:
  El.Term.subst(Pm.Term.ren(r, t), Env.ren(r, e), d)


def Args.ren(+r: Pm.Ren, xs: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      xs
    case Con{El.Arg{q, x}, rest}:
      Con{El.Arg{q, Pm.Term.ren(r, x)}, Args.ren(r, rest)}

def Def.ren(+r: Pm.Ren, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Bk.Def{Pm.Ren.name(r, k), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}

def Defs.ren(+r: Pm.Ren, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      ds
    case Con{d, rest}:
      Con{Def.ren(r, d), Defs.ren(r, rest)}

def Mdef.ren(+r: Pm.Ren, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{d}:
      Some{Def.ren(r, d)}
    case None{}:
      m

def Mt.ren(+r: Pm.Ren, m: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match m:
    case Some{t}:
      Some{Pm.Term.ren(r, t)}
    case None{}:
      m

def Mmt.ren(+r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match m:
    case Some{n}:
      Some{Mt.ren(r, n)}
    case None{}:
      m

# Terms
# -----

# FACT
def shift(+r: Pm.Ren, t: Bk.Term, +d: Nat, +c: Nat) -> {ren.shift(r, t, d, c) == shift.ren(r, t, d, c) : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      -t1 = shift.ren(r, x, d, c)
      %Equal.sym(Bk.Term, ren.shift(r, x, d, c), t1, shift(r, x, d, c)) : {Bk.Term.Ann{_, ren.shift(r, T, d, c)} == Bk.Term.Ann{t1, shift.ren(r, T, d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, T, d, c), shift.ren(r, T, d, c), shift(r, T, d, c)) : {Bk.Term.Ann{t1, _} == Bk.Term.Ann{t1, shift.ren(r, T, d, c)} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      -t3 = shift.ren(r, v, d, c)
      -t2 = El.Term.shift(Pm.Term.ren(r, f), d, 1n+c)
      %Equal.sym(Bk.Term, ren.shift(r, v, d, c), t3, shift(r, v, d, c)) : {Bk.Term.Let{q, _, Pm.Term.ren(r, El.Term.shift(f, d, 1n+c))} == Bk.Term.Let{q, t3, t2} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(f, d, 1n+c)), t2, shift(r, f, d, 1n+c)) : {Bk.Term.Let{q, t3, _} == Bk.Term.Let{q, t3, t2} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bk.Term, ren.shift(r, q, d, c), shift.ren(r, q, d, c), shift(r, q, d, c)) : {Bk.Term.Typ{_} == Bk.Term.Typ{shift.ren(r, q, d, c)} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      -t4 = shift.ren(r, a, d, c)
      %Equal.sym(Bk.Term, ren.shift(r, a, d, c), t4, shift(r, a, d, c)) : {Bk.Term.Min{_, ren.shift(r, b, d, c)} == Bk.Term.Min{t4, shift.ren(r, b, d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, b, d, c), shift.ren(r, b, d, c), shift(r, b, d, c)) : {Bk.Term.Min{t4, _} == Bk.Term.Min{t4, shift.ren(r, b, d, c)} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      -t6 = shift.ren(r, A, d, c)
      -t5 = El.Term.shift(Pm.Term.ren(r, B), d, 1n+c)
      %Equal.sym(Bk.Term, ren.shift(r, A, d, c), t6, shift(r, A, d, c)) : {Bk.Term.All{q, _, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c))} == Bk.Term.All{q, t6, t5} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c)), t5, shift(r, B, d, 1n+c)) : {Bk.Term.All{q, t6, _} == Bk.Term.All{q, t6, t5} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(f, d, 1n+c)), El.Term.shift(Pm.Term.ren(r, f), d, 1n+c), shift(r, f, d, 1n+c)) : {Bk.Term.Lam{q, _} == Bk.Term.Lam{q, El.Term.shift(Pm.Term.ren(r, f), d, 1n+c)} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      -t7 = shift.ren(r, f, d, c)
      %Equal.sym(Bk.Term, ren.shift(r, f, d, c), t7, shift(r, f, d, c)) : {Bk.Term.App{q, _, ren.shift(r, x, d, c)} == Bk.Term.App{q, t7, shift.ren(r, x, d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, x, d, c), shift.ren(r, x, d, c), shift(r, x, d, c)) : {Bk.Term.App{q, t7, _} == Bk.Term.App{q, t7, shift.ren(r, x, d, c)} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      -t9 = shift.ren(r, A, d, c)
      -t8 = El.Term.shift(Pm.Term.ren(r, B), d, 1n+c)
      %Equal.sym(Bk.Term, ren.shift(r, A, d, c), t9, shift(r, A, d, c)) : {Bk.Term.Sig{q, _, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c))} == Bk.Term.Sig{q, t9, t8} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c)), t8, shift(r, B, d, 1n+c)) : {Bk.Term.Sig{q, t9, _} == Bk.Term.Sig{q, t9, t8} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      -t10 = shift.ren(r, a, d, c)
      %Equal.sym(Bk.Term, ren.shift(r, a, d, c), t10, shift(r, a, d, c)) : {Bk.Term.Tup{q, _, ren.shift(r, b, d, c)} == Bk.Term.Tup{q, t10, shift.ren(r, b, d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, b, d, c), shift.ren(r, b, d, c), shift(r, b, d, c)) : {Bk.Term.Tup{q, t10, _} == Bk.Term.Tup{q, t10, shift.ren(r, b, d, c)} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bk.Term, ren.shift(r, h, d, c), shift.ren(r, h, d, c), shift(r, h, d, c)) : {Bk.Term.Prj{_} == Bk.Term.Prj{shift.ren(r, h, d, c)} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      -t11: Bk.Term = Bk.Term.Mat{Pm.Ren.name(r, k), shift.ren(r, h, d, c), shift.ren(r, m, d, c)}
      %Equal.sym(Bk.Term, ren.shift(r, h, d, c), shift.ren(r, h, d, c), shift(r, h, d, c)) : {Bk.Term.Mat{Pm.Ren.name(r, k), _, ren.shift(r, m, d, c)} == t11 : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, m, d, c), shift.ren(r, m, d, c), shift(r, m, d, c)) : {Bk.Term.Mat{Pm.Ren.name(r, k), shift.ren(r, h, d, c), _} == t11 : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t13 = shift.ren(r, a, d, c)
      -t12: Bk.Term = Bk.Term.Eql{t13, shift.ren(r, b, d, c), shift.ren(r, T, d, c)}
      %Equal.sym(Bk.Term, ren.shift(r, a, d, c), t13, shift(r, a, d, c)) : {Bk.Term.Eql{_, ren.shift(r, b, d, c), ren.shift(r, T, d, c)} == t12 : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, b, d, c), shift.ren(r, b, d, c), shift(r, b, d, c)) : {Bk.Term.Eql{t13, _, ren.shift(r, T, d, c)} == t12 : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, T, d, c), shift.ren(r, T, d, c), shift(r, T, d, c)) : {Bk.Term.Eql{t13, shift.ren(r, b, d, c), _} == t12 : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      -t16 = shift.ren(r, e, d, c)
      -t15 = El.Term.shift(Pm.Term.ren(r, P), d, 2n+c)
      -t14: Bk.Term = Bk.Term.Rwt{t16, t15, shift.ren(r, f, d, c)}
      %Equal.sym(Bk.Term, ren.shift(r, e, d, c), t16, shift(r, e, d, c)) : {Bk.Term.Rwt{_, Pm.Term.ren(r, El.Term.shift(P, d, 2n+c)), ren.shift(r, f, d, c)} == t14 : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(P, d, 2n+c)), t15, shift(r, P, d, 2n+c)) : {Bk.Term.Rwt{t16, _, ren.shift(r, f, d, c)} == t14 : Bk.Term}
      %Equal.sym(Bk.Term, ren.shift(r, f, d, c), shift.ren(r, f, d, c), shift(r, f, d, c)) : {Bk.Term.Rwt{t16, t15, _} == t14 : Bk.Term}
      {==}

# FACT
def sub(+r: Pm.Ren, e: List<&2, Bk.Term>, i: Nat) -> {Pm.Term.ren(r, El.Env.sub(e, i)) == El.Env.sub(Env.ren(r, e), i) : Bk.Term}:
  match e i:
    case Nil{} j:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      sub(r, rest, j)

# FACT
def subst(+r: Pm.Ren, t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {ren.subst(r, t, e, d) == subst.ren(r, t, e, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      By.nat(d, d2 => {Pm.Term.ren(r, El.Term.lift(e, d2, i)) == El.Term.lift(Env.ren(r, e), d2, i) : Bk.Term}, sub(r, e, i), +p => (+j = Nat.sub(i, 1n+p); +x2 = El.Env.sub(e, j); -t1 = El.Term.shift(x2, 1n+p, 0n); +lt = Nat.is_lt(i, 1n+p); -t2 = Pm.Term.ren(r, El.Term.lift.at(lt, i, t1)); %sub(r, e, j) : {t2 == El.Term.lift.at(lt, i, El.Term.shift(_, 1n+p, 0n)) : Bk.Term}; %shift(r, x2, 1n+p, 0n) : {t2 == El.Term.lift.at(lt, i, _) : Bk.Term}; By.bool(lt, lt2 => {Pm.Term.ren(r, El.Term.lift.at(lt2, i, t1)) == El.Term.lift.at(lt2, i, Pm.Term.ren(r, t1)) : Bk.Term}, {==}, {==})))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      -t3 = subst.ren(r, x, e, d)
      %Equal.sym(Bk.Term, ren.subst(r, x, e, d), t3, subst(r, x, e, d)) : {Bk.Term.Ann{_, ren.subst(r, T, e, d)} == Bk.Term.Ann{t3, subst.ren(r, T, e, d)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, T, e, d), subst.ren(r, T, e, d), subst(r, T, e, d)) : {Bk.Term.Ann{t3, _} == Bk.Term.Ann{t3, subst.ren(r, T, e, d)} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      -t5 = subst.ren(r, v, e, d)
      -t4 = El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), 1n+d)
      %Equal.sym(Bk.Term, ren.subst(r, v, e, d), t5, subst(r, v, e, d)) : {Bk.Term.Let{q, _, Pm.Term.ren(r, El.Term.subst(f, e, 1n+d))} == Bk.Term.Let{q, t5, t4} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(f, e, 1n+d)), t4, subst(r, f, e, 1n+d)) : {Bk.Term.Let{q, t5, _} == Bk.Term.Let{q, t5, t4} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bk.Term, ren.subst(r, q, e, d), subst.ren(r, q, e, d), subst(r, q, e, d)) : {Bk.Term.Typ{_} == Bk.Term.Typ{subst.ren(r, q, e, d)} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      -t6 = subst.ren(r, a, e, d)
      %Equal.sym(Bk.Term, ren.subst(r, a, e, d), t6, subst(r, a, e, d)) : {Bk.Term.Min{_, ren.subst(r, b, e, d)} == Bk.Term.Min{t6, subst.ren(r, b, e, d)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, b, e, d), subst.ren(r, b, e, d), subst(r, b, e, d)) : {Bk.Term.Min{t6, _} == Bk.Term.Min{t6, subst.ren(r, b, e, d)} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      -t8 = subst.ren(r, A, e, d)
      -t7 = El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d)
      %Equal.sym(Bk.Term, ren.subst(r, A, e, d), t8, subst(r, A, e, d)) : {Bk.Term.All{q, _, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d))} == Bk.Term.All{q, t8, t7} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d)), t7, subst(r, B, e, 1n+d)) : {Bk.Term.All{q, t8, _} == Bk.Term.All{q, t8, t7} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      -t9 = El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), 1n+d)
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(f, e, 1n+d)), t9, subst(r, f, e, 1n+d)) : {Bk.Term.Lam{q, _} == Bk.Term.Lam{q, t9} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      -t10 = subst.ren(r, f, e, d)
      %Equal.sym(Bk.Term, ren.subst(r, f, e, d), t10, subst(r, f, e, d)) : {Bk.Term.App{q, _, ren.subst(r, x, e, d)} == Bk.Term.App{q, t10, subst.ren(r, x, e, d)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, x, e, d), subst.ren(r, x, e, d), subst(r, x, e, d)) : {Bk.Term.App{q, t10, _} == Bk.Term.App{q, t10, subst.ren(r, x, e, d)} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      -t12 = subst.ren(r, A, e, d)
      -t11 = El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d)
      %Equal.sym(Bk.Term, ren.subst(r, A, e, d), t12, subst(r, A, e, d)) : {Bk.Term.Sig{q, _, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d))} == Bk.Term.Sig{q, t12, t11} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d)), t11, subst(r, B, e, 1n+d)) : {Bk.Term.Sig{q, t12, _} == Bk.Term.Sig{q, t12, t11} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      -t13 = subst.ren(r, a, e, d)
      %Equal.sym(Bk.Term, ren.subst(r, a, e, d), t13, subst(r, a, e, d)) : {Bk.Term.Tup{q, _, ren.subst(r, b, e, d)} == Bk.Term.Tup{q, t13, subst.ren(r, b, e, d)} : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, b, e, d), subst.ren(r, b, e, d), subst(r, b, e, d)) : {Bk.Term.Tup{q, t13, _} == Bk.Term.Tup{q, t13, subst.ren(r, b, e, d)} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bk.Term, ren.subst(r, h, e, d), subst.ren(r, h, e, d), subst(r, h, e, d)) : {Bk.Term.Prj{_} == Bk.Term.Prj{subst.ren(r, h, e, d)} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      -t14: Bk.Term = Bk.Term.Mat{Pm.Ren.name(r, k), subst.ren(r, h, e, d), subst.ren(r, m, e, d)}
      %Equal.sym(Bk.Term, ren.subst(r, h, e, d), subst.ren(r, h, e, d), subst(r, h, e, d)) : {Bk.Term.Mat{Pm.Ren.name(r, k), _, ren.subst(r, m, e, d)} == t14 : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, m, e, d), subst.ren(r, m, e, d), subst(r, m, e, d)) : {Bk.Term.Mat{Pm.Ren.name(r, k), subst.ren(r, h, e, d), _} == t14 : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t16 = subst.ren(r, a, e, d)
      -t15: Bk.Term = Bk.Term.Eql{t16, subst.ren(r, b, e, d), subst.ren(r, T, e, d)}
      %Equal.sym(Bk.Term, ren.subst(r, a, e, d), t16, subst(r, a, e, d)) : {Bk.Term.Eql{_, ren.subst(r, b, e, d), ren.subst(r, T, e, d)} == t15 : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, b, e, d), subst.ren(r, b, e, d), subst(r, b, e, d)) : {Bk.Term.Eql{t16, _, ren.subst(r, T, e, d)} == t15 : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, T, e, d), subst.ren(r, T, e, d), subst(r, T, e, d)) : {Bk.Term.Eql{t16, subst.ren(r, b, e, d), _} == t15 : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      -t19 = subst.ren(r, w, e, d)
      -t18 = El.Term.subst(Pm.Term.ren(r, P), Env.ren(r, e), 2n+d)
      -t17: Bk.Term = Bk.Term.Rwt{t19, t18, subst.ren(r, f, e, d)}
      %Equal.sym(Bk.Term, ren.subst(r, w, e, d), t19, subst(r, w, e, d)) : {Bk.Term.Rwt{_, Pm.Term.ren(r, El.Term.subst(P, e, 2n+d)), ren.subst(r, f, e, d)} == t17 : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(P, e, 2n+d)), t18, subst(r, P, e, 2n+d)) : {Bk.Term.Rwt{t19, _, ren.subst(r, f, e, d)} == t17 : Bk.Term}
      %Equal.sym(Bk.Term, ren.subst(r, f, e, d), subst.ren(r, f, e, d), subst(r, f, e, d)) : {Bk.Term.Rwt{t19, t18, _} == t17 : Bk.Term}
      {==}

# FACT
def inst(+r: Pm.Ren, f: Bk.Term, +v: Bk.Term) -> {Pm.Term.ren(r, El.Term.inst(f, v)) == El.Term.inst(Pm.Term.ren(r, f), Pm.Term.ren(r, v)) : Bk.Term}:
  subst(r, f, [v], 0n)

# FACT
def head(+r: Pm.Ren, t: Bk.Term) -> {Pm.Term.ren(r, El.Term.head(t)) == El.Term.head(Pm.Term.ren(r, t)) : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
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
    case Bk.Term.App{_, +f, _}:
      head(r, f)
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
def args(+r: Pm.Ren, t: Bk.Term, +xs: List<&2, El.Arg>) -> {Args.ren(r, El.Term.args(t, xs)) == El.Term.args(Pm.Term.ren(r, t), Args.ren(r, xs)) : List<&2, El.Arg>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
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
    case Bk.Term.App{+q, +f, +x}:
      args(r, f, Con{El.Arg{q, x}, xs})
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
def spine(+r: Pm.Ren, xs: List<&2, El.Arg>, +t: Bk.Term) -> {Pm.Term.ren(r, El.Term.spine(xs, t)) == El.Term.spine(Args.ren(r, xs), Pm.Term.ren(r, t)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      spine(r, rest, Bk.Term.App{q, t, x})

# FACT
def is_data(+r: Pm.Ren, t: Bk.Term) -> {El.Term.is_data(Pm.Term.ren(r, t)) == El.Term.is_data(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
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
    case Bk.Term.Tup{+q, +a, +b}:
      -t1 = Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a))
      %Equal.sym(Bool, El.Term.is_data(Pm.Term.ren(r, a)), El.Term.is_data(a), is_data(r, a)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Term.is_data(Pm.Term.ren(r, b))) == Bool.and(t1, El.Term.is_data(b)) : Bool}
      %Equal.sym(Bool, El.Term.is_data(Pm.Term.ren(r, b)), El.Term.is_data(b), is_data(r, b)) : {Bool.and(t1, _) == Bool.and(t1, El.Term.is_data(b)) : Bool}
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
def is_former(+r: Pm.Ren, t: Bk.Term) -> {Te.is_former.ren(r, t) == El.Term.is_former(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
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
def takes(+r: Pm.Ren, t: Bk.Term) -> {El.Term.takes(Pm.Term.ren(r, t)) == El.Term.takes(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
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
def get(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {El.Book.get(Defs.ren(r, ds), Pm.Ren.name(r, k)) == Mdef.ren(r, El.Book.get(ds, k)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t5 = El.Book.get(Defs.ren(r, rest), Pm.Ren.name(r, k))
      +t4 = Sd.Name.is_eq(n, k)
      -t3: Bk.Def = Bk.Def{Pm.Ren.name(r, n), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}
      -t2 = El.Book.get(rest, k)
      -t1 = Mdef.ren(r, El.Book.get.if(t4, Bk.Def{n, T, v, o}, t2))
      %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, n), Pm.Ren.name(r, k)), t4, N.inj(r, h, n, k)) :
        {El.Book.get.if(_, t3, t5) == t1 : Maybe<Bk.Def>}
      %Equal.sym(Maybe<Bk.Def>, t5, Mdef.ren(r, t2), get(r, h, rest, k)) :
        {El.Book.get.if(t4, t3, _) == t1 : Maybe<Bk.Def>}
      By.bool(t4, b => {El.Book.get.if(b, Def.ren(r, Bk.Def{n, T, v, o}), Mdef.ren(r, t2)) == Mdef.ren(r, El.Book.get.if(b, Bk.Def{n, T, v, o}, t2)) : Maybe<Bk.Def>}, {==}, {==})

# FACT: r undoes itself on a term
def term.inv(+r: Pm.Ren, +ok: N.Ok(r), t: Bk.Term) -> {Te.ren.ren(r, t) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, N.inv(r, ok, k)) : {Bk.Term.Ref{_} == t : Bk.Term}
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, x), x, term.inv(r, ok, x)) : {Bk.Term.Ann{_, Te.ren.ren(r, T)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, T), T, term.inv(r, ok, T)) : {Bk.Term.Ann{x, _} == t : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, v), v, term.inv(r, ok, v)) : {Bk.Term.Let{q, _, Te.ren.ren(r, f)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, f), f, term.inv(r, ok, f)) : {Bk.Term.Let{q, v, _} == t : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, q), q, term.inv(r, ok, q)) : {Bk.Term.Typ{_} == t : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, a), a, term.inv(r, ok, a)) : {Bk.Term.Min{_, Te.ren.ren(r, b)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, b), b, term.inv(r, ok, b)) : {Bk.Term.Min{a, _} == t : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, A), A, term.inv(r, ok, A)) : {Bk.Term.All{q, _, Te.ren.ren(r, B)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, B), B, term.inv(r, ok, B)) : {Bk.Term.All{q, A, _} == t : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, f), f, term.inv(r, ok, f)) : {Bk.Term.Lam{q, _} == t : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, f), f, term.inv(r, ok, f)) : {Bk.Term.App{q, _, Te.ren.ren(r, x)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, x), x, term.inv(r, ok, x)) : {Bk.Term.App{q, f, _} == t : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, A), A, term.inv(r, ok, A)) : {Bk.Term.Sig{q, _, Te.ren.ren(r, B)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, B), B, term.inv(r, ok, B)) : {Bk.Term.Sig{q, A, _} == t : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, a), a, term.inv(r, ok, a)) : {Bk.Term.Tup{q, _, Te.ren.ren(r, b)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, b), b, term.inv(r, ok, b)) : {Bk.Term.Tup{q, a, _} == t : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, h), h, term.inv(r, ok, h)) : {Bk.Term.Prj{_} == t : Bk.Term}
      {==}
    case Bk.Term.Enu{+ks}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, ks)), ks, N.names.inv(r, ok, ks)) : {Bk.Term.Enu{_} == t : Bk.Term}
      {==}
    case Bk.Term.Lab{+k}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, N.inv(r, ok, k)) : {Bk.Term.Lab{_} == t : Bk.Term}
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, N.inv(r, ok, k)) : {Bk.Term.Mat{_, Te.ren.ren(r, h), Te.ren.ren(r, m)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, h), h, term.inv(r, ok, h)) : {Bk.Term.Mat{k, _, Te.ren.ren(r, m)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, m), m, term.inv(r, ok, m)) : {Bk.Term.Mat{k, h, _} == t : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, a), a, term.inv(r, ok, a)) : {Bk.Term.Eql{_, Te.ren.ren(r, b), Te.ren.ren(r, T)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, b), b, term.inv(r, ok, b)) : {Bk.Term.Eql{a, _, Te.ren.ren(r, T)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, T), T, term.inv(r, ok, T)) : {Bk.Term.Eql{a, b, _} == t : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(Bk.Term, Te.ren.ren(r, e), e, term.inv(r, ok, e)) : {Bk.Term.Rwt{_, Te.ren.ren(r, P), Te.ren.ren(r, f)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, P), P, term.inv(r, ok, P)) : {Bk.Term.Rwt{e, _, Te.ren.ren(r, f)} == t : Bk.Term}
      %Equal.sym(Bk.Term, Te.ren.ren(r, f), f, term.inv(r, ok, f)) : {Bk.Term.Rwt{e, P, _} == t : Bk.Term}
      {==}

# FACT: r undoes itself on a book
def defs.inv(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>) -> {Defs.ren(r, Defs.ren(r, ds)) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t1 = Defs.ren(r, Defs.ren(r, rest))
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, n)), n, N.inv(r, h, n)) : {Con{Bk.Def{_, Te.ren.ren(r, T), Te.ren.ren(r, v), o}, t1} == ds : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Te.ren.ren(r, T), T, term.inv(r, h, T)) : {Con{Bk.Def{n, _, Te.ren.ren(r, v), o}, t1} == ds : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Te.ren.ren(r, v), v, term.inv(r, h, v)) : {Con{Bk.Def{n, T, _, o}, t1} == ds : List<&2, Bk.Def>}
      %Equal.sym(List<&2, Bk.Def>, t1, rest, defs.inv(r, h, rest)) : {Con{Bk.Def{n, T, v, o}, _} == ds : List<&2, Bk.Def>}
      {==}

# Names
# -----

# FACT: the names of the swap of t are the swaps of its names
def names(+r: Pm.Ren, t: Bk.Term, +ns: List<&2, List<&2, Word(8n)>>) -> {Pm.Term.names(Pm.Term.ren(r, t), Pm.Ren.names(r, ns)) == Pm.Ren.names(r, Pm.Term.names(t, ns)) : List<&2, List<&2, Word(8n)>>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      names(r, x, ns)
    case Bk.Term.Let{_, +v, +f}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, f), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(f, ns)), names(r, f, ns)) : {Pm.Term.names(Pm.Term.ren(r, v), _) == Pm.Ren.names(r, Pm.Term.names(v, Pm.Term.names(f, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, v, Pm.Term.names(f, ns))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, b), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(b, ns)), names(r, b, ns)) : {Pm.Term.names(Pm.Term.ren(r, a), _) == Pm.Ren.names(r, Pm.Term.names(a, Pm.Term.names(b, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, a, Pm.Term.names(b, ns))
    case Bk.Term.All{_, +A, +B}:
      {==}
    case Bk.Term.Lam{_, +f}:
      names(r, f, ns)
    case Bk.Term.App{Bk.Quan.Q0{}, +f, _}:
      names(r, f, ns)
    case Bk.Term.App{Bk.Quan.Q1{}, +f, +x}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, x), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(x, ns)), names(r, x, ns)) : {Pm.Term.names(Pm.Term.ren(r, f), _) == Pm.Ren.names(r, Pm.Term.names(f, Pm.Term.names(x, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, f, Pm.Term.names(x, ns))
    case Bk.Term.App{Bk.Quan.Q2{}, +f, +x}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, x), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(x, ns)), names(r, x, ns)) : {Pm.Term.names(Pm.Term.ren(r, f), _) == Pm.Ren.names(r, Pm.Term.names(f, Pm.Term.names(x, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, f, Pm.Term.names(x, ns))
    case Bk.Term.Sig{_, +A, +B}:
      {==}
    case Bk.Term.Tup{_, +a, +b}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, b), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(b, ns)), names(r, b, ns)) : {Pm.Term.names(Pm.Term.ren(r, a), _) == Pm.Ren.names(r, Pm.Term.names(a, Pm.Term.names(b, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, a, Pm.Term.names(b, ns))
    case Bk.Term.Prj{+h}:
      names(r, h, ns)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, m), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(m, ns)), names(r, m, ns)) : {Pm.Term.names(Pm.Term.ren(r, h), _) == Pm.Ren.names(r, Pm.Term.names(h, Pm.Term.names(m, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, h, Pm.Term.names(m, ns))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, f), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(f, ns)), names(r, f, ns)) : {Pm.Term.names(Pm.Term.ren(r, e), _) == Pm.Ren.names(r, Pm.Term.names(e, Pm.Term.names(f, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, e, Pm.Term.names(f, ns))

# FACT
def add.ren(+r: Pm.Ren, +h: N.Ok(r), ms: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>) ->
  {Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)) == Pm.Ren.names(r, Pm.Names.add(ms, n)) : List<&2, List<&2, Word(8n)>>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +rest}:
      -t2 = Pm.Ren.name(r, m)
      -t1 = Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n))
      %Equal.sym(Bool, Sd.Name.is_eq(t2, Pm.Ren.name(r, n)), Sd.Name.is_eq(m, n), N.inj(r, h, m, n)) :
        {Pm.Names.add.if(_, t2, Pm.Ren.names(r, rest), u => t1) == Pm.Ren.names(r, Pm.Names.add(ms, n)) : List<&2, List<&2, Word(8n)>>}
      By.bool(Sd.Name.is_eq(m, n), b => {Pm.Names.add.if(b, t2, Pm.Ren.names(r, rest), u2 => t1) == Pm.Ren.names(r, Pm.Names.add.if(b, m, rest, u2 => Pm.Names.add(rest, n))) : List<&2, List<&2, Word(8n)>>}, {==}, (%Equal.sym(List<&2, List<&2, Word(8n)>>, t1, Pm.Ren.names(r, Pm.Names.add(rest, n)), add.ren(r, h, rest, n)) : {Con{t2, _} == Pm.Ren.names(r, Con{m, Pm.Names.add(rest, n)}) : List<&2, List<&2, Word(8n)>>}; {==}))

# FACT
def join.ren(+r: Pm.Ren, +h: N.Ok(r), ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>) ->
  {Pm.Names.join(Pm.Ren.names(r, ns), Pm.Ren.names(r, ms)) == Pm.Ren.names(r, Pm.Names.join(ns, ms)) : List<&2, List<&2, Word(8n)>>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)), Pm.Ren.names(r, Pm.Names.add(ms, n)), add.ren(r, h, ms, n)) : {Pm.Names.join(Pm.Ren.names(r, rest), _) == Pm.Ren.names(r, Pm.Names.join(rest, Pm.Names.add(ms, n))) : List<&2, List<&2, Word(8n)>>}
      join.ren(r, h, rest, Pm.Names.add(ms, n))
