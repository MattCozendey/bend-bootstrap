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

# What a Ren does to the parts of Eval
# ------------------------------------

def Env.ren(+r: Pm.Ren, e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Pm.Term.ren(r, t), Env.ren(r, rest)}

def Args.ren(+r: Pm.Ren, xs: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{El.Arg{q, Pm.Term.ren(r, x)}, Args.ren(r, rest)}

def Def.ren(+r: Pm.Ren, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Bk.Def{Pm.Ren.name(r, k), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}

def Defs.ren(+r: Pm.Ren, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Def.ren(r, d), Defs.ren(r, rest)}

def Mdef.ren(+r: Pm.Ren, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{d}:
      Some{Def.ren(r, d)}
    case None{}:
      None{}

def Mt.ren(+r: Pm.Ren, m: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match m:
    case Some{t}:
      Some{Pm.Term.ren(r, t)}
    case None{}:
      None{}

def Mmt.ren(+r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match m:
    case Some{n}:
      Some{Mt.ren(r, n)}
    case None{}:
      None{}

# Terms
# -----

# FACT
def shift(+r: Pm.Ren, t: Bk.Term, +d: Nat, +c: Nat) -> {Pm.Term.ren(r, El.Term.shift(t, d, c)) == El.Term.shift(Pm.Term.ren(r, t), d, c) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(x, d, c)), El.Term.shift(Pm.Term.ren(r, x), d, c), shift(r, x, d, c)) : {Bk.Term.Ann{_, Pm.Term.ren(r, El.Term.shift(T, d, c))} == Bk.Term.Ann{El.Term.shift(Pm.Term.ren(r, x), d, c), El.Term.shift(Pm.Term.ren(r, T), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(T, d, c)), El.Term.shift(Pm.Term.ren(r, T), d, c), shift(r, T, d, c)) : {Bk.Term.Ann{El.Term.shift(Pm.Term.ren(r, x), d, c), _} == Bk.Term.Ann{El.Term.shift(Pm.Term.ren(r, x), d, c), El.Term.shift(Pm.Term.ren(r, T), d, c)} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(v, d, c)), El.Term.shift(Pm.Term.ren(r, v), d, c), shift(r, v, d, c)) : {Bk.Term.Let{q, _, Pm.Term.ren(r, El.Term.shift(f, d, 1n+c))} == Bk.Term.Let{q, El.Term.shift(Pm.Term.ren(r, v), d, c), El.Term.shift(Pm.Term.ren(r, f), d, 1n+c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(f, d, 1n+c)), El.Term.shift(Pm.Term.ren(r, f), d, 1n+c), shift(r, f, d, 1n+c)) : {Bk.Term.Let{q, El.Term.shift(Pm.Term.ren(r, v), d, c), _} == Bk.Term.Let{q, El.Term.shift(Pm.Term.ren(r, v), d, c), El.Term.shift(Pm.Term.ren(r, f), d, 1n+c)} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(q, d, c)), El.Term.shift(Pm.Term.ren(r, q), d, c), shift(r, q, d, c)) : {Bk.Term.Typ{_} == Bk.Term.Typ{El.Term.shift(Pm.Term.ren(r, q), d, c)} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(a, d, c)), El.Term.shift(Pm.Term.ren(r, a), d, c), shift(r, a, d, c)) : {Bk.Term.Min{_, Pm.Term.ren(r, El.Term.shift(b, d, c))} == Bk.Term.Min{El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(b, d, c)), El.Term.shift(Pm.Term.ren(r, b), d, c), shift(r, b, d, c)) : {Bk.Term.Min{El.Term.shift(Pm.Term.ren(r, a), d, c), _} == Bk.Term.Min{El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c)} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(A, d, c)), El.Term.shift(Pm.Term.ren(r, A), d, c), shift(r, A, d, c)) : {Bk.Term.All{q, _, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c))} == Bk.Term.All{q, El.Term.shift(Pm.Term.ren(r, A), d, c), El.Term.shift(Pm.Term.ren(r, B), d, 1n+c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c)), El.Term.shift(Pm.Term.ren(r, B), d, 1n+c), shift(r, B, d, 1n+c)) : {Bk.Term.All{q, El.Term.shift(Pm.Term.ren(r, A), d, c), _} == Bk.Term.All{q, El.Term.shift(Pm.Term.ren(r, A), d, c), El.Term.shift(Pm.Term.ren(r, B), d, 1n+c)} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(f, d, 1n+c)), El.Term.shift(Pm.Term.ren(r, f), d, 1n+c), shift(r, f, d, 1n+c)) : {Bk.Term.Lam{q, _} == Bk.Term.Lam{q, El.Term.shift(Pm.Term.ren(r, f), d, 1n+c)} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(f, d, c)), El.Term.shift(Pm.Term.ren(r, f), d, c), shift(r, f, d, c)) : {Bk.Term.App{q, _, Pm.Term.ren(r, El.Term.shift(x, d, c))} == Bk.Term.App{q, El.Term.shift(Pm.Term.ren(r, f), d, c), El.Term.shift(Pm.Term.ren(r, x), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(x, d, c)), El.Term.shift(Pm.Term.ren(r, x), d, c), shift(r, x, d, c)) : {Bk.Term.App{q, El.Term.shift(Pm.Term.ren(r, f), d, c), _} == Bk.Term.App{q, El.Term.shift(Pm.Term.ren(r, f), d, c), El.Term.shift(Pm.Term.ren(r, x), d, c)} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(A, d, c)), El.Term.shift(Pm.Term.ren(r, A), d, c), shift(r, A, d, c)) : {Bk.Term.Sig{q, _, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c))} == Bk.Term.Sig{q, El.Term.shift(Pm.Term.ren(r, A), d, c), El.Term.shift(Pm.Term.ren(r, B), d, 1n+c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(B, d, 1n+c)), El.Term.shift(Pm.Term.ren(r, B), d, 1n+c), shift(r, B, d, 1n+c)) : {Bk.Term.Sig{q, El.Term.shift(Pm.Term.ren(r, A), d, c), _} == Bk.Term.Sig{q, El.Term.shift(Pm.Term.ren(r, A), d, c), El.Term.shift(Pm.Term.ren(r, B), d, 1n+c)} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(a, d, c)), El.Term.shift(Pm.Term.ren(r, a), d, c), shift(r, a, d, c)) : {Bk.Term.Tup{q, _, Pm.Term.ren(r, El.Term.shift(b, d, c))} == Bk.Term.Tup{q, El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(b, d, c)), El.Term.shift(Pm.Term.ren(r, b), d, c), shift(r, b, d, c)) : {Bk.Term.Tup{q, El.Term.shift(Pm.Term.ren(r, a), d, c), _} == Bk.Term.Tup{q, El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c)} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(h, d, c)), El.Term.shift(Pm.Term.ren(r, h), d, c), shift(r, h, d, c)) : {Bk.Term.Prj{_} == Bk.Term.Prj{El.Term.shift(Pm.Term.ren(r, h), d, c)} : Bk.Term}
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(h, d, c)), El.Term.shift(Pm.Term.ren(r, h), d, c), shift(r, h, d, c)) : {Bk.Term.Mat{Pm.Ren.name(r, k), _, Pm.Term.ren(r, El.Term.shift(m, d, c))} == Bk.Term.Mat{Pm.Ren.name(r, k), El.Term.shift(Pm.Term.ren(r, h), d, c), El.Term.shift(Pm.Term.ren(r, m), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(m, d, c)), El.Term.shift(Pm.Term.ren(r, m), d, c), shift(r, m, d, c)) : {Bk.Term.Mat{Pm.Ren.name(r, k), El.Term.shift(Pm.Term.ren(r, h), d, c), _} == Bk.Term.Mat{Pm.Ren.name(r, k), El.Term.shift(Pm.Term.ren(r, h), d, c), El.Term.shift(Pm.Term.ren(r, m), d, c)} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(a, d, c)), El.Term.shift(Pm.Term.ren(r, a), d, c), shift(r, a, d, c)) : {Bk.Term.Eql{_, Pm.Term.ren(r, El.Term.shift(b, d, c)), Pm.Term.ren(r, El.Term.shift(T, d, c))} == Bk.Term.Eql{El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c), El.Term.shift(Pm.Term.ren(r, T), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(b, d, c)), El.Term.shift(Pm.Term.ren(r, b), d, c), shift(r, b, d, c)) : {Bk.Term.Eql{El.Term.shift(Pm.Term.ren(r, a), d, c), _, Pm.Term.ren(r, El.Term.shift(T, d, c))} == Bk.Term.Eql{El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c), El.Term.shift(Pm.Term.ren(r, T), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(T, d, c)), El.Term.shift(Pm.Term.ren(r, T), d, c), shift(r, T, d, c)) : {Bk.Term.Eql{El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c), _} == Bk.Term.Eql{El.Term.shift(Pm.Term.ren(r, a), d, c), El.Term.shift(Pm.Term.ren(r, b), d, c), El.Term.shift(Pm.Term.ren(r, T), d, c)} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(e, d, c)), El.Term.shift(Pm.Term.ren(r, e), d, c), shift(r, e, d, c)) : {Bk.Term.Rwt{_, Pm.Term.ren(r, El.Term.shift(P, d, 2n+c)), Pm.Term.ren(r, El.Term.shift(f, d, c))} == Bk.Term.Rwt{El.Term.shift(Pm.Term.ren(r, e), d, c), El.Term.shift(Pm.Term.ren(r, P), d, 2n+c), El.Term.shift(Pm.Term.ren(r, f), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(P, d, 2n+c)), El.Term.shift(Pm.Term.ren(r, P), d, 2n+c), shift(r, P, d, 2n+c)) : {Bk.Term.Rwt{El.Term.shift(Pm.Term.ren(r, e), d, c), _, Pm.Term.ren(r, El.Term.shift(f, d, c))} == Bk.Term.Rwt{El.Term.shift(Pm.Term.ren(r, e), d, c), El.Term.shift(Pm.Term.ren(r, P), d, 2n+c), El.Term.shift(Pm.Term.ren(r, f), d, c)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.shift(f, d, c)), El.Term.shift(Pm.Term.ren(r, f), d, c), shift(r, f, d, c)) : {Bk.Term.Rwt{El.Term.shift(Pm.Term.ren(r, e), d, c), El.Term.shift(Pm.Term.ren(r, P), d, 2n+c), _} == Bk.Term.Rwt{El.Term.shift(Pm.Term.ren(r, e), d, c), El.Term.shift(Pm.Term.ren(r, P), d, 2n+c), El.Term.shift(Pm.Term.ren(r, f), d, c)} : Bk.Term}
      {==}

# FACT
def sub(+r: Pm.Ren, e: List<&2, Bk.Term>, i: Nat) -> {Pm.Term.ren(r, El.Env.sub(e, i)) == El.Env.sub(Env.ren(r, e), i) : Bk.Term}:
  match e i:
    case Nil{} j:
      {==}
    case Con{x, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      sub(r, rest, j)

def lift.at.ren(lt: Bool, +r: Pm.Ren, +i: Nat, v: Bk.Term) -> {Pm.Term.ren(r, El.Term.lift.at(lt, i, v)) == El.Term.lift.at(lt, i, Pm.Term.ren(r, v)) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT
def lift(+r: Pm.Ren, +e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> {Pm.Term.ren(r, El.Term.lift(e, d, i)) == El.Term.lift(Env.ren(r, e), d, i) : Bk.Term}:
  match d:
    case 0n:
      sub(r, e, i)
    case 1n+(+p):
      +j = Nat.sub(i, 1n+p)
      +x = El.Env.sub(e, j)
      +lt = Nat.is_lt(i, 1n+p)
      %sub(r, e, j) : {Pm.Term.ren(r, El.Term.lift.at(lt, i, El.Term.shift(x, 1n+p, 0n))) == El.Term.lift.at(lt, i, El.Term.shift(_, 1n+p, 0n)) : Bk.Term}
      %shift(r, x, 1n+p, 0n) : {Pm.Term.ren(r, El.Term.lift.at(lt, i, El.Term.shift(x, 1n+p, 0n))) == El.Term.lift.at(lt, i, _) : Bk.Term}
      lift.at.ren(lt, r, i, El.Term.shift(x, 1n+p, 0n))

# FACT
def subst(+r: Pm.Ren, t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {Pm.Term.ren(r, El.Term.subst(t, e, d)) == El.Term.subst(Pm.Term.ren(r, t), Env.ren(r, e), d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      lift(r, e, d, i)
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(x, e, d)), El.Term.subst(Pm.Term.ren(r, x), Env.ren(r, e), d), subst(r, x, e, d)) : {Bk.Term.Ann{_, Pm.Term.ren(r, El.Term.subst(T, e, d))} == Bk.Term.Ann{El.Term.subst(Pm.Term.ren(r, x), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, T), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(T, e, d)), El.Term.subst(Pm.Term.ren(r, T), Env.ren(r, e), d), subst(r, T, e, d)) : {Bk.Term.Ann{El.Term.subst(Pm.Term.ren(r, x), Env.ren(r, e), d), _} == Bk.Term.Ann{El.Term.subst(Pm.Term.ren(r, x), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, T), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(v, e, d)), El.Term.subst(Pm.Term.ren(r, v), Env.ren(r, e), d), subst(r, v, e, d)) : {Bk.Term.Let{q, _, Pm.Term.ren(r, El.Term.subst(f, e, 1n+d))} == Bk.Term.Let{q, El.Term.subst(Pm.Term.ren(r, v), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), 1n+d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(f, e, 1n+d)), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), 1n+d), subst(r, f, e, 1n+d)) : {Bk.Term.Let{q, El.Term.subst(Pm.Term.ren(r, v), Env.ren(r, e), d), _} == Bk.Term.Let{q, El.Term.subst(Pm.Term.ren(r, v), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), 1n+d)} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(q, e, d)), El.Term.subst(Pm.Term.ren(r, q), Env.ren(r, e), d), subst(r, q, e, d)) : {Bk.Term.Typ{_} == Bk.Term.Typ{El.Term.subst(Pm.Term.ren(r, q), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(a, e, d)), El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), subst(r, a, e, d)) : {Bk.Term.Min{_, Pm.Term.ren(r, El.Term.subst(b, e, d))} == Bk.Term.Min{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(b, e, d)), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d), subst(r, b, e, d)) : {Bk.Term.Min{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), _} == Bk.Term.Min{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(A, e, d)), El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), subst(r, A, e, d)) : {Bk.Term.All{q, _, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d))} == Bk.Term.All{q, El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d)), El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d), subst(r, B, e, 1n+d)) : {Bk.Term.All{q, El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), _} == Bk.Term.All{q, El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d)} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(f, e, 1n+d)), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), 1n+d), subst(r, f, e, 1n+d)) : {Bk.Term.Lam{q, _} == Bk.Term.Lam{q, El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), 1n+d)} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(f, e, d)), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d), subst(r, f, e, d)) : {Bk.Term.App{q, _, Pm.Term.ren(r, El.Term.subst(x, e, d))} == Bk.Term.App{q, El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, x), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(x, e, d)), El.Term.subst(Pm.Term.ren(r, x), Env.ren(r, e), d), subst(r, x, e, d)) : {Bk.Term.App{q, El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d), _} == Bk.Term.App{q, El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, x), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(A, e, d)), El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), subst(r, A, e, d)) : {Bk.Term.Sig{q, _, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d))} == Bk.Term.Sig{q, El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(B, e, 1n+d)), El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d), subst(r, B, e, 1n+d)) : {Bk.Term.Sig{q, El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), _} == Bk.Term.Sig{q, El.Term.subst(Pm.Term.ren(r, A), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, B), Env.ren(r, e), 1n+d)} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(a, e, d)), El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), subst(r, a, e, d)) : {Bk.Term.Tup{q, _, Pm.Term.ren(r, El.Term.subst(b, e, d))} == Bk.Term.Tup{q, El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(b, e, d)), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d), subst(r, b, e, d)) : {Bk.Term.Tup{q, El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), _} == Bk.Term.Tup{q, El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(h, e, d)), El.Term.subst(Pm.Term.ren(r, h), Env.ren(r, e), d), subst(r, h, e, d)) : {Bk.Term.Prj{_} == Bk.Term.Prj{El.Term.subst(Pm.Term.ren(r, h), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(h, e, d)), El.Term.subst(Pm.Term.ren(r, h), Env.ren(r, e), d), subst(r, h, e, d)) : {Bk.Term.Mat{Pm.Ren.name(r, k), _, Pm.Term.ren(r, El.Term.subst(m, e, d))} == Bk.Term.Mat{Pm.Ren.name(r, k), El.Term.subst(Pm.Term.ren(r, h), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, m), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(m, e, d)), El.Term.subst(Pm.Term.ren(r, m), Env.ren(r, e), d), subst(r, m, e, d)) : {Bk.Term.Mat{Pm.Ren.name(r, k), El.Term.subst(Pm.Term.ren(r, h), Env.ren(r, e), d), _} == Bk.Term.Mat{Pm.Ren.name(r, k), El.Term.subst(Pm.Term.ren(r, h), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, m), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(a, e, d)), El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), subst(r, a, e, d)) : {Bk.Term.Eql{_, Pm.Term.ren(r, El.Term.subst(b, e, d)), Pm.Term.ren(r, El.Term.subst(T, e, d))} == Bk.Term.Eql{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, T), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(b, e, d)), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d), subst(r, b, e, d)) : {Bk.Term.Eql{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), _, Pm.Term.ren(r, El.Term.subst(T, e, d))} == Bk.Term.Eql{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, T), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(T, e, d)), El.Term.subst(Pm.Term.ren(r, T), Env.ren(r, e), d), subst(r, T, e, d)) : {Bk.Term.Eql{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d), _} == Bk.Term.Eql{El.Term.subst(Pm.Term.ren(r, a), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, b), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, T), Env.ren(r, e), d)} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+w, +P, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(w, e, d)), El.Term.subst(Pm.Term.ren(r, w), Env.ren(r, e), d), subst(r, w, e, d)) : {Bk.Term.Rwt{_, Pm.Term.ren(r, El.Term.subst(P, e, 2n+d)), Pm.Term.ren(r, El.Term.subst(f, e, d))} == Bk.Term.Rwt{El.Term.subst(Pm.Term.ren(r, w), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, P), Env.ren(r, e), 2n+d), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(P, e, 2n+d)), El.Term.subst(Pm.Term.ren(r, P), Env.ren(r, e), 2n+d), subst(r, P, e, 2n+d)) : {Bk.Term.Rwt{El.Term.subst(Pm.Term.ren(r, w), Env.ren(r, e), d), _, Pm.Term.ren(r, El.Term.subst(f, e, d))} == Bk.Term.Rwt{El.Term.subst(Pm.Term.ren(r, w), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, P), Env.ren(r, e), 2n+d), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d)} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, El.Term.subst(f, e, d)), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d), subst(r, f, e, d)) : {Bk.Term.Rwt{El.Term.subst(Pm.Term.ren(r, w), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, P), Env.ren(r, e), 2n+d), _} == Bk.Term.Rwt{El.Term.subst(Pm.Term.ren(r, w), Env.ren(r, e), d), El.Term.subst(Pm.Term.ren(r, P), Env.ren(r, e), 2n+d), El.Term.subst(Pm.Term.ren(r, f), Env.ren(r, e), d)} : Bk.Term}
      {==}

# FACT
def inst(+r: Pm.Ren, f: Bk.Term, +v: Bk.Term) -> {Pm.Term.ren(r, El.Term.inst(f, v)) == El.Term.inst(Pm.Term.ren(r, f), Pm.Term.ren(r, v)) : Bk.Term}:
  subst(r, f, [v], 0n)

# FACT
def head(+r: Pm.Ren, t: Bk.Term) -> {Pm.Term.ren(r, El.Term.head(t)) == El.Term.head(Pm.Term.ren(r, t)) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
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
      head(r, f)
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
    case Bk.Term.Rwt{+e, +P, +f}:
      {==}

# FACT
def args(+r: Pm.Ren, t: Bk.Term, +xs: List<&2, El.Arg>) -> {Args.ren(r, El.Term.args(t, xs)) == El.Term.args(Pm.Term.ren(r, t), Args.ren(r, xs)) : List<&2, El.Arg>}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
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
      args(r, f, Con{El.Arg{q, x}, xs})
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
    case Bk.Term.Rwt{+e, +P, +f}:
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
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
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
      %Equal.sym(Bool, El.Term.is_data(Pm.Term.ren(r, a)), El.Term.is_data(a), is_data(r, a)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), _), El.Term.is_data(Pm.Term.ren(r, b))) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), El.Term.is_data(b)) : Bool}
      %Equal.sym(Bool, El.Term.is_data(Pm.Term.ren(r, b)), El.Term.is_data(b), is_data(r, b)) : {Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), _) == Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), El.Term.is_data(b)) : Bool}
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
    case Bk.Term.Rwt{+e, +P, +f}:
      {==}

# FACT
def is_former(+r: Pm.Ren, t: Bk.Term) -> {El.Term.is_former(Pm.Term.ren(r, t)) == El.Term.is_former(t) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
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
    case Bk.Term.Rwt{+e, +P, +f}:
      {==}

# FACT
def takes(+r: Pm.Ren, t: Bk.Term) -> {El.Term.takes(Pm.Term.ren(r, t)) == El.Term.takes(t) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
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
    case Bk.Term.Rwt{+e, +P, +f}:
      {==}

# Books
# -----

def get.if.ren(b: Bool, +r: Pm.Ren, d: Bk.Def, m: Maybe<Bk.Def>) -> {El.Book.get.if(b, Def.ren(r, d), Mdef.ren(r, m)) == Mdef.ren(r, El.Book.get.if(b, d, m)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT
def get(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {El.Book.get(Defs.ren(r, ds), Pm.Ren.name(r, k)) == Mdef.ren(r, El.Book.get(ds, k)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, n), Pm.Ren.name(r, k)), Sd.Name.is_eq(n, k), N.inj(r, h, n, k)) :
        {El.Book.get.if(_, Bk.Def{Pm.Ren.name(r, n), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}, El.Book.get(Defs.ren(r, rest), Pm.Ren.name(r, k))) == Mdef.ren(r, El.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, El.Book.get(rest, k))) : Maybe<Bk.Def>}
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(Defs.ren(r, rest), Pm.Ren.name(r, k)), Mdef.ren(r, El.Book.get(rest, k)), get(r, h, rest, k)) :
        {El.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{Pm.Ren.name(r, n), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}, _) == Mdef.ren(r, El.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, El.Book.get(rest, k))) : Maybe<Bk.Def>}
      get.if.ren(Sd.Name.is_eq(n, k), r, Bk.Def{n, T, v, o}, El.Book.get(rest, k))

# FACT: r undoes itself on a term
def term.inv(+r: Pm.Ren, +ok: N.Ok(r), t: Bk.Term) -> {Pm.Term.ren(r, Pm.Term.ren(r, t)) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, N.inv(r, ok, k)) : {Bk.Term.Ref{_} == Bk.Term.Ref{k} : Bk.Term}
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, x)), x, term.inv(r, ok, x)) : {Bk.Term.Ann{_, Pm.Term.ren(r, Pm.Term.ren(r, T))} == Bk.Term.Ann{x, T} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, T)), T, term.inv(r, ok, T)) : {Bk.Term.Ann{x, _} == Bk.Term.Ann{x, T} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, v)), v, term.inv(r, ok, v)) : {Bk.Term.Let{q, _, Pm.Term.ren(r, Pm.Term.ren(r, f))} == Bk.Term.Let{q, v, f} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, f)), f, term.inv(r, ok, f)) : {Bk.Term.Let{q, v, _} == Bk.Term.Let{q, v, f} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, q)), q, term.inv(r, ok, q)) : {Bk.Term.Typ{_} == Bk.Term.Typ{q} : Bk.Term}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, a)), a, term.inv(r, ok, a)) : {Bk.Term.Min{_, Pm.Term.ren(r, Pm.Term.ren(r, b))} == Bk.Term.Min{a, b} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, b)), b, term.inv(r, ok, b)) : {Bk.Term.Min{a, _} == Bk.Term.Min{a, b} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, A)), A, term.inv(r, ok, A)) : {Bk.Term.All{q, _, Pm.Term.ren(r, Pm.Term.ren(r, B))} == Bk.Term.All{q, A, B} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, B)), B, term.inv(r, ok, B)) : {Bk.Term.All{q, A, _} == Bk.Term.All{q, A, B} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, f)), f, term.inv(r, ok, f)) : {Bk.Term.Lam{q, _} == Bk.Term.Lam{q, f} : Bk.Term}
      {==}
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, f)), f, term.inv(r, ok, f)) : {Bk.Term.App{q, _, Pm.Term.ren(r, Pm.Term.ren(r, x))} == Bk.Term.App{q, f, x} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, x)), x, term.inv(r, ok, x)) : {Bk.Term.App{q, f, _} == Bk.Term.App{q, f, x} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, A)), A, term.inv(r, ok, A)) : {Bk.Term.Sig{q, _, Pm.Term.ren(r, Pm.Term.ren(r, B))} == Bk.Term.Sig{q, A, B} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, B)), B, term.inv(r, ok, B)) : {Bk.Term.Sig{q, A, _} == Bk.Term.Sig{q, A, B} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, a)), a, term.inv(r, ok, a)) : {Bk.Term.Tup{q, _, Pm.Term.ren(r, Pm.Term.ren(r, b))} == Bk.Term.Tup{q, a, b} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, b)), b, term.inv(r, ok, b)) : {Bk.Term.Tup{q, a, _} == Bk.Term.Tup{q, a, b} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, h)), h, term.inv(r, ok, h)) : {Bk.Term.Prj{_} == Bk.Term.Prj{h} : Bk.Term}
      {==}
    case Bk.Term.Enu{+ks}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, ks)), ks, N.names.inv(r, ok, ks)) : {Bk.Term.Enu{_} == Bk.Term.Enu{ks} : Bk.Term}
      {==}
    case Bk.Term.Lab{+k}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, N.inv(r, ok, k)) : {Bk.Term.Lab{_} == Bk.Term.Lab{k} : Bk.Term}
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, k)), k, N.inv(r, ok, k)) : {Bk.Term.Mat{_, Pm.Term.ren(r, Pm.Term.ren(r, h)), Pm.Term.ren(r, Pm.Term.ren(r, m))} == Bk.Term.Mat{k, h, m} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, h)), h, term.inv(r, ok, h)) : {Bk.Term.Mat{k, _, Pm.Term.ren(r, Pm.Term.ren(r, m))} == Bk.Term.Mat{k, h, m} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, m)), m, term.inv(r, ok, m)) : {Bk.Term.Mat{k, h, _} == Bk.Term.Mat{k, h, m} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, a)), a, term.inv(r, ok, a)) : {Bk.Term.Eql{_, Pm.Term.ren(r, Pm.Term.ren(r, b)), Pm.Term.ren(r, Pm.Term.ren(r, T))} == Bk.Term.Eql{a, b, T} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, b)), b, term.inv(r, ok, b)) : {Bk.Term.Eql{a, _, Pm.Term.ren(r, Pm.Term.ren(r, T))} == Bk.Term.Eql{a, b, T} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, T)), T, term.inv(r, ok, T)) : {Bk.Term.Eql{a, b, _} == Bk.Term.Eql{a, b, T} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, e)), e, term.inv(r, ok, e)) : {Bk.Term.Rwt{_, Pm.Term.ren(r, Pm.Term.ren(r, P)), Pm.Term.ren(r, Pm.Term.ren(r, f))} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, P)), P, term.inv(r, ok, P)) : {Bk.Term.Rwt{e, _, Pm.Term.ren(r, Pm.Term.ren(r, f))} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, f)), f, term.inv(r, ok, f)) : {Bk.Term.Rwt{e, P, _} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      {==}

# FACT: r undoes itself on a book
def defs.inv(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>) -> {Defs.ren(r, Defs.ren(r, ds)) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, n)), n, N.inv(r, h, n)) : {Con{Bk.Def{_, Pm.Term.ren(r, Pm.Term.ren(r, T)), Pm.Term.ren(r, Pm.Term.ren(r, v)), o}, Defs.ren(r, Defs.ren(r, rest))} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, T)), T, term.inv(r, h, T)) : {Con{Bk.Def{n, _, Pm.Term.ren(r, Pm.Term.ren(r, v)), o}, Defs.ren(r, Defs.ren(r, rest))} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, v)), v, term.inv(r, h, v)) : {Con{Bk.Def{n, T, _, o}, Defs.ren(r, Defs.ren(r, rest))} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      %Equal.sym(List<&2, Bk.Def>, Defs.ren(r, Defs.ren(r, rest)), rest, defs.inv(r, h, rest)) : {Con{Bk.Def{n, T, v, o}, _} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      {==}

# Names
# -----

# FACT: the names of the swap of t are the swaps of its names
def names(+r: Pm.Ren, t: Bk.Term, +ns: List<&2, List<&2, Word(8n)>>) -> {Pm.Term.names(Pm.Term.ren(r, t), Pm.Ren.names(r, ns)) == Pm.Ren.names(r, Pm.Term.names(t, ns)) : List<&2, List<&2, Word(8n)>>}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      names(r, x, ns)
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, f), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(f, ns)), names(r, f, ns)) : {Pm.Term.names(Pm.Term.ren(r, v), _) == Pm.Ren.names(r, Pm.Term.names(v, Pm.Term.names(f, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, v, Pm.Term.names(f, ns))
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, b), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(b, ns)), names(r, b, ns)) : {Pm.Term.names(Pm.Term.ren(r, a), _) == Pm.Ren.names(r, Pm.Term.names(a, Pm.Term.names(b, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, a, Pm.Term.names(b, ns))
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      names(r, f, ns)
    case Bk.Term.App{Bk.Quan.Q0{}, +f, +x}:
      names(r, f, ns)
    case Bk.Term.App{Bk.Quan.Q1{}, +f, +x}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, x), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(x, ns)), names(r, x, ns)) : {Pm.Term.names(Pm.Term.ren(r, f), _) == Pm.Ren.names(r, Pm.Term.names(f, Pm.Term.names(x, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, f, Pm.Term.names(x, ns))
    case Bk.Term.App{Bk.Quan.Q2{}, +f, +x}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, x), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(x, ns)), names(r, x, ns)) : {Pm.Term.names(Pm.Term.ren(r, f), _) == Pm.Ren.names(r, Pm.Term.names(f, Pm.Term.names(x, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, f, Pm.Term.names(x, ns))
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, b), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(b, ns)), names(r, b, ns)) : {Pm.Term.names(Pm.Term.ren(r, a), _) == Pm.Ren.names(r, Pm.Term.names(a, Pm.Term.names(b, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, a, Pm.Term.names(b, ns))
    case Bk.Term.Prj{+h}:
      names(r, h, ns)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, m), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(m, ns)), names(r, m, ns)) : {Pm.Term.names(Pm.Term.ren(r, h), _) == Pm.Ren.names(r, Pm.Term.names(h, Pm.Term.names(m, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, h, Pm.Term.names(m, ns))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, f), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(f, ns)), names(r, f, ns)) : {Pm.Term.names(Pm.Term.ren(r, e), _) == Pm.Ren.names(r, Pm.Term.names(e, Pm.Term.names(f, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, e, Pm.Term.names(f, ns))

def add.if.ren(b: Bool, +r: Pm.Ren, +m: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>,
  ih: {Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n)) == Pm.Ren.names(r, Pm.Names.add(rest, n)) : List<&2, List<&2, Word(8n)>>}) ->
  {Pm.Names.add.if(b, Pm.Ren.name(r, m), Pm.Ren.names(r, rest), u => Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n))) == Pm.Ren.names(r, Pm.Names.add.if(b, m, rest, u => Pm.Names.add(rest, n))) : List<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n)), Pm.Ren.names(r, Pm.Names.add(rest, n)), ih) :
        {Con{Pm.Ren.name(r, m), _} == Pm.Ren.names(r, Con{m, Pm.Names.add(rest, n)}) : List<&2, List<&2, Word(8n)>>}
      {==}

# FACT
def add.ren(+r: Pm.Ren, +h: N.Ok(r), ms: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>) ->
  {Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)) == Pm.Ren.names(r, Pm.Names.add(ms, n)) : List<&2, List<&2, Word(8n)>>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, m), Pm.Ren.name(r, n)), Sd.Name.is_eq(m, n), N.inj(r, h, m, n)) :
        {Pm.Names.add.if(_, Pm.Ren.name(r, m), Pm.Ren.names(r, rest), u => Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n))) == Pm.Ren.names(r, Pm.Names.add(Con{m, rest}, n)) : List<&2, List<&2, Word(8n)>>}
      add.if.ren(Sd.Name.is_eq(m, n), r, m, rest, n, add.ren(r, h, rest, n))

# FACT
def join.ren(+r: Pm.Ren, +h: N.Ok(r), ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>) ->
  {Pm.Names.join(Pm.Ren.names(r, ns), Pm.Ren.names(r, ms)) == Pm.Ren.names(r, Pm.Names.join(ns, ms)) : List<&2, List<&2, Word(8n)>>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)), Pm.Ren.names(r, Pm.Names.add(ms, n)), add.ren(r, h, ms, n)) : {Pm.Names.join(Pm.Ren.names(r, rest), _) == Pm.Ren.names(r, Pm.Names.join(rest, Pm.Names.add(ms, n))) : List<&2, List<&2, Word(8n)>>}
      join.ren(r, h, rest, Pm.Names.add(ms, n))
