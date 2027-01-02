import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/split.bend as By
import ../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te
import ../../Compiler/Naive/proofs/terms.bend as Te2
import ../../Compiler/Prims/proofs/terms.bend as Te3
import ../../Compiler/Facts/proofs/terms.bend as Te4

# The quantity of an application
# ==============================
#
# Eval does not tell quantity 1 from 2 in an application: two terms that are the same but for that
# run in step, to values that are the same but for that. The typing does tell them apart.

def nq(q: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q0{}:
      q
    case Bk.Quan.Q1{}:
      q
    case Bk.Quan.Q2{}:
      Bk.Quan.Q1{}

# t with the quantity 1 in each live application
def nrm(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Var{_}:
      t
    case Bk.Term.Ref{_}:
      t
    case Bk.Term.Ann{z0, z1}:
      Bk.Term.Ann{nrm(z0), nrm(z1)}
    case Bk.Term.Let{z0, z1, z2}:
      Bk.Term.Let{z0, nrm(z1), nrm(z2)}
    case Bk.Term.Typ{z0}:
      Bk.Term.Typ{nrm(z0)}
    case Bk.Term.Min{z0, z1}:
      Bk.Term.Min{nrm(z0), nrm(z1)}
    case Bk.Term.All{z0, z1, z2}:
      Bk.Term.All{z0, nrm(z1), nrm(z2)}
    case Bk.Term.Lam{z0, z1}:
      Bk.Term.Lam{z0, nrm(z1)}
    case Bk.Term.App{z0, z1, z2}:
      Bk.Term.App{nq(z0), nrm(z1), nrm(z2)}
    case Bk.Term.Sig{z0, z1, z2}:
      Bk.Term.Sig{z0, nrm(z1), nrm(z2)}
    case Bk.Term.Tup{z0, z1, z2}:
      Bk.Term.Tup{z0, nrm(z1), nrm(z2)}
    case Bk.Term.Prj{z0}:
      Bk.Term.Prj{nrm(z0)}
    case Bk.Term.Enu{_}:
      t
    case Bk.Term.Lab{_}:
      t
    case Bk.Term.Mat{z0, z1, z2}:
      Bk.Term.Mat{z0, nrm(z1), nrm(z2)}
    case Bk.Term.Efq{}:
      t
    case Bk.Term.Eql{z0, z1, z2}:
      Bk.Term.Eql{nrm(z0), nrm(z1), nrm(z2)}
    case Bk.Term.Rfl{}:
      t
    case Bk.Term.Rwt{z0, z1, z2}:
      Bk.Term.Rwt{nrm(z0), nrm(z1), nrm(z2)}

def vals.nrm(ds: List<&2, Bk.Def>, z2: Bk.Term) -> Bool:
  Ev.Eval.vals(ds, nrm(z2), False{})


def nE(e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      e
    case Con{x, rest}:
      Con{nrm(x), nE(rest)}

def nX(xs: List<&2, Ev.Arg>) -> List<&2, Ev.Arg>:
  match xs:
    case Nil{}:
      xs
    case Con{Ev.Arg{q, x}, rest}:
      Con{Ev.Arg{nq(q), nrm(x)}, nX(rest)}

def spine.nX(xs: List<&2, Ev.Arg>, u: Bk.Term, e: List<&2, Bk.Term>) -> Bk.Term:
  Ev.Term.spine(nX(xs), Ev.Term.subst(u, nE(e), 0n))


def nM(r: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match r:
    case None{}:
      r
    case Some{t}:
      Some{nrm(t)}


def nW(r: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match r:
    case None{}:
      r
    case Some{None{}}:
      r
    case Some{Some{t}}:
      Some{Some{nrm(t)}}

# Quantities
# ----------

def nq2(q: Bk.Quan) -> {nq(q) == nq(nq(q)) : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def live_nq(q: Bk.Quan) -> {Ev.Quan.live(q) == Ev.Quan.live(nq(q)) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def fld_nq(r: Bk.Quan, q: Bk.Quan) -> {nq(Ev.Quan.fld(r, q)) == nq(Ev.Quan.fld(r, nq(q))) : Bk.Quan}:
  match r q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case _ Bk.Quan.Q1{}:
      {==}
    case _ Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
# nrm twice is nrm
def nrm2(t: Bk.Term) -> {nrm(t) == nrm(nrm(t)) : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      %nrm2(z0) : {Bk.Term.Ann{nrm(z0), nrm(z1)} == Bk.Term.Ann{_, nrm(nrm(z1))} : Bk.Term}
      %nrm2(z1) : {Bk.Term.Ann{nrm(z0), nrm(z1)} == Bk.Term.Ann{nrm(z0), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      %nrm2(z1) : {Bk.Term.Let{z0, nrm(z1), nrm(z2)} == Bk.Term.Let{z0, _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.Let{z0, nrm(z1), nrm(z2)} == Bk.Term.Let{z0, nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+z0}:
      %nrm2(z0) : {Bk.Term.Typ{nrm(z0)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+z0, +z1}:
      %nrm2(z0) : {Bk.Term.Min{nrm(z0), nrm(z1)} == Bk.Term.Min{_, nrm(nrm(z1))} : Bk.Term}
      %nrm2(z1) : {Bk.Term.Min{nrm(z0), nrm(z1)} == Bk.Term.Min{nrm(z0), _} : Bk.Term}
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      %nrm2(z1) : {Bk.Term.All{z0, nrm(z1), nrm(z2)} == Bk.Term.All{z0, _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.All{z0, nrm(z1), nrm(z2)} == Bk.Term.All{z0, nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      %nrm2(z1) : {Bk.Term.Lam{z0, nrm(z1)} == Bk.Term.Lam{z0, _} : Bk.Term}
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      -t1: Bk.Term = Bk.Term.App{nq(z0), nrm(z1), nrm(z2)}
      %nq2(z0) : {t1 == Bk.Term.App{_, nrm(nrm(z1)), nrm(nrm(z2))} : Bk.Term}
      %nrm2(z1) : {t1 == Bk.Term.App{nq(z0), _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {t1 == Bk.Term.App{nq(z0), nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      %nrm2(z1) : {Bk.Term.Sig{z0, nrm(z1), nrm(z2)} == Bk.Term.Sig{z0, _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.Sig{z0, nrm(z1), nrm(z2)} == Bk.Term.Sig{z0, nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      %nrm2(z1) : {Bk.Term.Tup{z0, nrm(z1), nrm(z2)} == Bk.Term.Tup{z0, _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.Tup{z0, nrm(z1), nrm(z2)} == Bk.Term.Tup{z0, nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+z0}:
      %nrm2(z0) : {Bk.Term.Prj{nrm(z0)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      %nrm2(z1) : {Bk.Term.Mat{z0, nrm(z1), nrm(z2)} == Bk.Term.Mat{z0, _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.Mat{z0, nrm(z1), nrm(z2)} == Bk.Term.Mat{z0, nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      -t2: Bk.Term = Bk.Term.Eql{nrm(z0), nrm(z1), nrm(z2)}
      %nrm2(z0) : {t2 == Bk.Term.Eql{_, nrm(nrm(z1)), nrm(nrm(z2))} : Bk.Term}
      %nrm2(z1) : {t2 == Bk.Term.Eql{nrm(z0), _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {t2 == Bk.Term.Eql{nrm(z0), nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      -t3: Bk.Term = Bk.Term.Rwt{nrm(z0), nrm(z1), nrm(z2)}
      %nrm2(z0) : {t3 == Bk.Term.Rwt{_, nrm(nrm(z1)), nrm(nrm(z2))} : Bk.Term}
      %nrm2(z1) : {t3 == Bk.Term.Rwt{nrm(z0), _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {t3 == Bk.Term.Rwt{nrm(z0), nrm(z1), _} : Bk.Term}
      {==}

def nE2(e: List<&2, Bk.Term>) -> {nE(e) == nE(nE(e)) : List<&2, Bk.Term>}:
  match e:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %nrm2(x) : {Con{nrm(x), nE(rest)} == Con{_, nE(nE(rest))} : List<&2, Bk.Term>}
      %nE2(rest) : {Con{nrm(x), nE(rest)} == Con{nrm(x), _} : List<&2, Bk.Term>}
      {==}

def nX2(xs: List<&2, Ev.Arg>) -> {nX(xs) == nX(nX(xs)) : List<&2, Ev.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, +rest}:
      -t1: Ev.Arg = Ev.Arg{nq(q), nrm(x)}
      %nq2(q) : {Con{t1, nX(rest)} == Con{Ev.Arg{_, nrm(nrm(x))}, nX(nX(rest))} : List<&2, Ev.Arg>}
      %nrm2(x) : {Con{t1, nX(rest)} == Con{Ev.Arg{nq(q), _}, nX(nX(rest))} : List<&2, Ev.Arg>}
      %nX2(rest) : {Con{t1, nX(rest)} == Con{t1, _} : List<&2, Ev.Arg>}
      {==}

# Substitution
# ------------

def nrm_shift(t: Bk.Term, +k: Nat, +d: Nat) -> {nrm(Ev.Term.shift(t, k, d)) == Ev.Term.shift(nrm(t), k, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      -t1: Bk.Term = Bk.Term.Ann{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d))}
      %nrm_shift(z0, k, d) : {t1 == Bk.Term.Ann{_, Ev.Term.shift(nrm(z1), k, d)} : Bk.Term}
      %nrm_shift(z1, k, d) : {t1 == Bk.Term.Ann{nrm(Ev.Term.shift(z0, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      -t2: Bk.Term = Bk.Term.Let{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))}
      %nrm_shift(z1, k, d) : {t2 == Bk.Term.Let{z0, _, Ev.Term.shift(nrm(z2), k, 1n+d)} : Bk.Term}
      %nrm_shift(z2, k, 1n+d) : {t2 == Bk.Term.Let{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+z0}:
      %nrm_shift(z0, k, d) : {Bk.Term.Typ{nrm(Ev.Term.shift(z0, k, d))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+z0, +z1}:
      -t3: Bk.Term = Bk.Term.Min{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d))}
      %nrm_shift(z0, k, d) : {t3 == Bk.Term.Min{_, Ev.Term.shift(nrm(z1), k, d)} : Bk.Term}
      %nrm_shift(z1, k, d) : {t3 == Bk.Term.Min{nrm(Ev.Term.shift(z0, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      -t4: Bk.Term = Bk.Term.All{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))}
      %nrm_shift(z1, k, d) : {t4 == Bk.Term.All{z0, _, Ev.Term.shift(nrm(z2), k, 1n+d)} : Bk.Term}
      %nrm_shift(z2, k, 1n+d) : {t4 == Bk.Term.All{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      %nrm_shift(z1, k, 1n+d) : {Bk.Term.Lam{z0, nrm(Ev.Term.shift(z1, k, 1n+d))} == Bk.Term.Lam{z0, _} : Bk.Term}
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      -t5: Bk.Term = Bk.Term.App{nq(z0), nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))}
      %nrm_shift(z1, k, d) : {t5 == Bk.Term.App{nq(z0), _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {t5 == Bk.Term.App{nq(z0), nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      -t6: Bk.Term = Bk.Term.Sig{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))}
      %nrm_shift(z1, k, d) : {t6 == Bk.Term.Sig{z0, _, Ev.Term.shift(nrm(z2), k, 1n+d)} : Bk.Term}
      %nrm_shift(z2, k, 1n+d) : {t6 == Bk.Term.Sig{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      -t7: Bk.Term = Bk.Term.Tup{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))}
      %nrm_shift(z1, k, d) : {t7 == Bk.Term.Tup{z0, _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {t7 == Bk.Term.Tup{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+z0}:
      %nrm_shift(z0, k, d) : {Bk.Term.Prj{nrm(Ev.Term.shift(z0, k, d))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      -t8: Bk.Term = Bk.Term.Mat{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))}
      %nrm_shift(z1, k, d) : {t8 == Bk.Term.Mat{z0, _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {t8 == Bk.Term.Mat{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      -t10 = nrm(Ev.Term.shift(z0, k, d))
      -t9: Bk.Term = Bk.Term.Eql{t10, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))}
      %nrm_shift(z0, k, d) : {t9 == Bk.Term.Eql{_, Ev.Term.shift(nrm(z1), k, d), Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z1, k, d) : {t9 == Bk.Term.Eql{t10, _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {t9 == Bk.Term.Eql{t10, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      -t12 = nrm(Ev.Term.shift(z0, k, d))
      -t11: Bk.Term = Bk.Term.Rwt{t12, nrm(Ev.Term.shift(z1, k, 2n+d)), nrm(Ev.Term.shift(z2, k, d))}
      %nrm_shift(z0, k, d) : {t11 == Bk.Term.Rwt{_, Ev.Term.shift(nrm(z1), k, 2n+d), Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z1, k, 2n+d) : {t11 == Bk.Term.Rwt{t12, _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {t11 == Bk.Term.Rwt{t12, nrm(Ev.Term.shift(z1, k, 2n+d)), _} : Bk.Term}
      {==}

def nrm_sub(e: List<&2, Bk.Term>, i: Nat) -> {nrm(Ev.Env.sub(e, i)) == Ev.Env.sub(nE(e), i) : Bk.Term}:
  match e i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      nrm_sub(rest, j)

def nrm_subst(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {nrm(Ev.Term.subst(t, e, d)) == Ev.Term.subst(nrm(t), nE(e), d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+z0}:
      By.nat(d, d2 => {nrm(Ev.Term.lift(e, d2, z0)) == Ev.Term.lift(nE(e), d2, z0) : Bk.Term}, nrm_sub(e, z0), +p => (+t1 = Ev.Env.sub(e, Nat.sub(z0, 1n+p)); By.bool(Nat.is_lt(z0, 1n+p), lt => {nrm(Ev.Term.lift.at(lt, z0, Ev.Term.shift(t1, 1n+p, 0n))) == Ev.Term.lift.at(lt, z0, Ev.Term.shift(Ev.Env.sub(nE(e), Nat.sub(z0, 1n+p)), 1n+p, 0n)) : Bk.Term}, {==}, (%nrm_sub(e, Nat.sub(z0, 1n+p)) : {nrm(Ev.Term.shift(t1, 1n+p, 0n)) == Ev.Term.shift(_, 1n+p, 0n) : Bk.Term}; nrm_shift(t1, 1n+p, 0n)))))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      -t2: Bk.Term = Bk.Term.Ann{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d))}
      %nrm_subst(z0, e, d) : {t2 == Bk.Term.Ann{_, Ev.Term.subst(nrm(z1), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, d) : {t2 == Bk.Term.Ann{nrm(Ev.Term.subst(z0, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      -t3: Bk.Term = Bk.Term.Let{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))}
      %nrm_subst(z1, e, d) : {t3 == Bk.Term.Let{z0, _, Ev.Term.subst(nrm(z2), nE(e), 1n+d)} : Bk.Term}
      %nrm_subst(z2, e, 1n+d) : {t3 == Bk.Term.Let{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+z0}:
      %nrm_subst(z0, e, d) : {Bk.Term.Typ{nrm(Ev.Term.subst(z0, e, d))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+z0, +z1}:
      -t4: Bk.Term = Bk.Term.Min{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d))}
      %nrm_subst(z0, e, d) : {t4 == Bk.Term.Min{_, Ev.Term.subst(nrm(z1), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, d) : {t4 == Bk.Term.Min{nrm(Ev.Term.subst(z0, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      -t5: Bk.Term = Bk.Term.All{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))}
      %nrm_subst(z1, e, d) : {t5 == Bk.Term.All{z0, _, Ev.Term.subst(nrm(z2), nE(e), 1n+d)} : Bk.Term}
      %nrm_subst(z2, e, 1n+d) : {t5 == Bk.Term.All{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      %nrm_subst(z1, e, 1n+d) : {Bk.Term.Lam{z0, nrm(Ev.Term.subst(z1, e, 1n+d))} == Bk.Term.Lam{z0, _} : Bk.Term}
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      -t6: Bk.Term = Bk.Term.App{nq(z0), nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))}
      %nrm_subst(z1, e, d) : {t6 == Bk.Term.App{nq(z0), _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {t6 == Bk.Term.App{nq(z0), nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      -t7: Bk.Term = Bk.Term.Sig{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))}
      %nrm_subst(z1, e, d) : {t7 == Bk.Term.Sig{z0, _, Ev.Term.subst(nrm(z2), nE(e), 1n+d)} : Bk.Term}
      %nrm_subst(z2, e, 1n+d) : {t7 == Bk.Term.Sig{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      -t8: Bk.Term = Bk.Term.Tup{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))}
      %nrm_subst(z1, e, d) : {t8 == Bk.Term.Tup{z0, _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {t8 == Bk.Term.Tup{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+z0}:
      %nrm_subst(z0, e, d) : {Bk.Term.Prj{nrm(Ev.Term.subst(z0, e, d))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      -t9: Bk.Term = Bk.Term.Mat{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))}
      %nrm_subst(z1, e, d) : {t9 == Bk.Term.Mat{z0, _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {t9 == Bk.Term.Mat{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      -t11 = nrm(Ev.Term.subst(z0, e, d))
      -t10: Bk.Term = Bk.Term.Eql{t11, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))}
      %nrm_subst(z0, e, d) : {t10 == Bk.Term.Eql{_, Ev.Term.subst(nrm(z1), nE(e), d), Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, d) : {t10 == Bk.Term.Eql{t11, _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {t10 == Bk.Term.Eql{t11, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      -t13 = nrm(Ev.Term.subst(z0, e, d))
      -t12: Bk.Term = Bk.Term.Rwt{t13, nrm(Ev.Term.subst(z1, e, 2n+d)), nrm(Ev.Term.subst(z2, e, d))}
      %nrm_subst(z0, e, d) : {t12 == Bk.Term.Rwt{_, Ev.Term.subst(nrm(z1), nE(e), 2n+d), Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, 2n+d) : {t12 == Bk.Term.Rwt{t13, _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {t12 == Bk.Term.Rwt{t13, nrm(Ev.Term.subst(z1, e, 2n+d)), _} : Bk.Term}
      {==}

def nrm_spine(xs: List<&2, Ev.Arg>, +t: Bk.Term) -> {nrm(Ev.Term.spine(xs, t)) == Ev.Term.spine(nX(xs), nrm(t)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, rest}:
      nrm_spine(rest, Bk.Term.App{q, t, x})

def leaf_nrm(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>) -> {nrm(Te.spine.subst(xs, u, e)) == Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), nE(e), 0n)) : Bk.Term}:
  %nrm_subst(u, e, 0n) : {nrm(Te.spine.subst(xs, u, e)) == Ev.Term.spine(nX(xs), _) : Bk.Term}
  nrm_spine(xs, Ev.Term.subst(u, e, 0n))

def leaf_same(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>) -> {nrm(Te.spine.subst(xs, u, e)) == nrm(spine.nX(xs, u, e)) : Bk.Term}:
  -t1 = Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), nE(e), 0n))
  Equal.trans(Bk.Term, nrm(Te.spine.subst(xs, u, e)), t1, nrm(spine.nX(xs, u, e)), leaf_nrm(u, e, xs),
    (%Equal.sym(Bk.Term, nrm(spine.nX(xs, u, e)), Ev.Term.spine(nX(nX(xs)), Ev.Term.subst(nrm(u), nE(nE(e)), 0n)), leaf_nrm(u, nE(e), nX(xs))) : {t1 == _ : Bk.Term};
      %nX2(xs) : {t1 == Ev.Term.spine(_, Ev.Term.subst(nrm(u), nE(nE(e)), 0n)) : Bk.Term};
      %nE2(e) : {t1 == Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), _, 0n)) : Bk.Term};
      {==}))

# Tests of Eval
# -------------

def or_eq(-a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == b : Bool}, f: {c == d : Bool}) -> {Bool.or(Bool.not(a), c) == Bool.or(Bool.not(b), d) : Bool}:
  %e : {Bool.or(Bool.not(a), c) == Bool.or(Bool.not(_), d) : Bool}
  %f : {Bool.or(Bool.not(a), c) == Bool.or(Bool.not(a), _) : Bool}
  {==}

def data_same(t: Bk.Term) -> {Ev.Term.is_data(t) == Ev.Term.is_data(nrm(t)) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      -t1 = Ev.Quan.live(z0)
      Bo.and.both(Bool.or(Bool.not(t1), Ev.Term.is_data(z1)), Ev.Term.is_data(z2), Bool.or(Bool.not(t1), Ev.Term.is_data(nrm(z1))), Ev.Term.is_data(nrm(z2)), or_eq(t1, t1, Ev.Term.is_data(z1), Ev.Term.is_data(nrm(z1)), {==}, data_same(z1)), data_same(z2))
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def fits_same(q: Bk.Quan, +x: Bk.Term) -> {Ev.Quan.fits(q, x) == Ev.Quan.fits(q, nrm(x)) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      data_same(x)

def binds_same(+p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term) -> {Ev.Quan.binds(p, q, x) == Ev.Quan.binds(p, nq(q), nrm(x)) : Bool}:
  Bo.and.both(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x), Ev.Quan.lives_as(p, nq(q)), Ev.Quan.fits(p, nrm(x)), {\{Bk.Quan.Q0: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{}}}} : @p2: Bk.Quan -> @q2: Bk.Quan -> {Ev.Quan.lives_as(p2, q2) == Ev.Quan.lives_as(p2, nq(q2)) : Bool}}(p, q), fits_same(p, x))

def if_same(+b: Bool, -c: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, e: {b == c : Bool}, h: {nW(r) == nW(s) : Maybe<Maybe<Bk.Term>>}) -> {nW(Ev.Eval.walk.if(b, r)) == nW(Ev.Eval.walk.if(c, s)) : Maybe<Maybe<Bk.Term>>}:
  %e : {nW(Ev.Eval.walk.if(b, r)) == nW(Ev.Eval.walk.if(_, s)) : Maybe<Maybe<Bk.Term>>}
  By.bool(b, b2 => {nW(Ev.Eval.walk.if(b2, r)) == nW(Ev.Eval.walk.if(b2, s)) : Maybe<Maybe<Bk.Term>>}, h, {==})

def some_same(-u: Bk.Term, -v: Bk.Term, e: {nrm(u) == nrm(v) : Bk.Term}) -> {nW(Some{Some{u}}) == nW(Some{Some{v}}) : Maybe<Maybe<Bk.Term>>}:
  %e : {Some{Some{nrm(u)}} == Some{Some{_}} : Maybe<Maybe<Bk.Term>>}
  {==}

# two walks whose arguments are the same but for quantities
def near(+h: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +A: List<&2, Ev.Arg>, +A2: List<&2, Ev.Arg>, l: {nW(Ev.Eval.walk(h, e, A)) == nW(Ev.Eval.walk(h, nE(e), nX(A))) : Maybe<Maybe<Bk.Term>>}, m: {nW(Ev.Eval.walk(h, e2, A2)) == nW(Ev.Eval.walk(h, nE(e2), nX(A2))) : Maybe<Maybe<Bk.Term>>}, ee: {nE(e) == nE(e2) : List<&2, Bk.Term>}, ea: {nX(A) == nX(A2) : List<&2, Ev.Arg>}) -> {nW(Ev.Eval.walk(h, e, A)) == nW(Ev.Eval.walk(h, e2, A2)) : Maybe<Maybe<Bk.Term>>}:
  -t1 = nW(Ev.Eval.walk(h, e, A))
  %Equal.sym(Maybe<Maybe<Bk.Term>>, nW(Ev.Eval.walk(h, e2, A2)), nW(Ev.Eval.walk(h, nE(e2), nX(A2))), m) : {t1 == _ : Maybe<Maybe<Bk.Term>>}
  (%ee : {t1 == nW(Ev.Eval.walk(h, _, nX(A2))) : Maybe<Maybe<Bk.Term>>}; %ea : {t1 == nW(Ev.Eval.walk(h, nE(e), _)) : Maybe<Maybe<Bk.Term>>}; l)

# the walk of a case tree goes to the same leaf
def walk_same(+b: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>) -> {nW(Ev.Eval.walk(b, e, xs)) == nW(Ev.Eval.walk(b, nE(e), nX(xs))) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case Bk.Term.Var{+z0}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Ref{+z0}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Ann{+z0, +z1}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Let{+z0, +z1, +z2}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Typ{+z0}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Min{+z0, +z1}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.All{+z0, +z1, +z2}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Lam{+z0, +z1}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          if_same(Ev.Quan.binds(z0, q, x), Ev.Quan.binds(z0, nq(q), nrm(x)), Ev.Eval.walk(z1, Con{x, e}, rest), Ev.Eval.walk(z1, Con{nrm(x), nE(e)}, nX(rest)), binds_same(z0, q, x), walk_same(z1, Con{x, e}, rest))
    case Bk.Term.App{+z0, +z1, +z2}:
      match z2:
        case Bk.Term.Var{+w0}:
          +t3: Ev.Arg = Ev.Arg{z0, Ev.Env.sub(nE(e), w0)}
          +t1 = Ev.Env.sub(e, w0)
          -t2: Ev.Arg = Ev.Arg{nq(z0), nrm(t1)}
          By.bool(Te2.takes.head(z1), b3 => {nW(Ev.Eval.walk.app(b3, Ev.Eval.walk(z1, e, Con{Ev.Arg{z0, t1}, xs}), Te.spine.subst(xs, b, e))) == nW(Ev.Eval.walk.app(b3, Ev.Eval.walk(z1, nE(e), Con{t3, nX(xs)}), spine.nX(xs, b, e))) : Maybe<Maybe<Bk.Term>>}, near(z1, e, nE(e), Con{Ev.Arg{z0, t1}, xs}, Con{t3, nX(xs)}, walk_same(z1, e, Con{Ev.Arg{z0, t1}, xs}), walk_same(z1, nE(e), Con{t3, nX(xs)}), nE2(e), (%nrm_sub(e, w0) : {Con{t2, nX(xs)} == Con{Ev.Arg{nq(z0), nrm(_)}, nX(nX(xs))} : List<&2, Ev.Arg>}; %nrm2(t1) : {Con{t2, nX(xs)} == Con{Ev.Arg{nq(z0), _}, nX(nX(xs))} : List<&2, Ev.Arg>}; %nX2(xs) : {Con{t2, nX(xs)} == Con{t2, _} : List<&2, Ev.Arg>}; {==})), some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs)))
        case Bk.Term.Ref{+w0}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Ann{+w0, +w1}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Let{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Typ{+w0}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Min{+w0, +w1}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.All{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Lam{+w0, +w1}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.App{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Sig{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Tup{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Prj{+w0}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Enu{+w0}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Lab{+w0}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Mat{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Efq{}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Eql{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Rfl{}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Prj{+z0}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{+w0, +w1, +w2}:
              +t7: Ev.Arg = Ev.Arg{Ev.Quan.fld(w0, nq(q)), nrm(w1)}
              +t6 = Ev.Quan.fld(w0, q)
              +t5: Ev.Arg = Ev.Arg{nq(q), nrm(w2)}
              -t4: Ev.Arg = Ev.Arg{nq(t6), nrm(w1)}
              if_same(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.walk(z0, e, Con{Ev.Arg{t6, w1}, Con{Ev.Arg{q, w2}, rest}}), Ev.Eval.walk(z0, nE(e), Con{t7, Con{t5, nX(rest)}}), live_nq(q), near(z0, e, nE(e), Con{Ev.Arg{t6, w1}, Con{Ev.Arg{q, w2}, rest}}, Con{t7, Con{t5, nX(rest)}}, walk_same(z0, e, Con{Ev.Arg{t6, w1}, Con{Ev.Arg{q, w2}, rest}}), walk_same(z0, nE(e), Con{t7, Con{t5, nX(rest)}}), nE2(e), (%fld_nq(w0, q) : {Con{t4, Con{t5, nX(rest)}} == Con{Ev.Arg{_, nrm(nrm(w1))}, Con{Ev.Arg{nq(nq(q)), nrm(nrm(w2))}, nX(nX(rest))}} : List<&2, Ev.Arg>}; %nrm2(w1) : {Con{t4, Con{t5, nX(rest)}} == Con{Ev.Arg{nq(t6), _}, Con{Ev.Arg{nq(nq(q)), nrm(nrm(w2))}, nX(nX(rest))}} : List<&2, Ev.Arg>}; %nq2(q) : {Con{t4, Con{t5, nX(rest)}} == Con{t4, Con{Ev.Arg{_, nrm(nrm(w2))}, nX(nX(rest))}} : List<&2, Ev.Arg>}; %nrm2(w2) : {Con{t4, Con{t5, nX(rest)}} == Con{t4, Con{Ev.Arg{nq(q), _}, nX(nX(rest))}} : List<&2, Ev.Arg>}; %nX2(rest) : {Con{t4, Con{t5, nX(rest)}} == Con{t4, Con{t5, _}} : List<&2, Ev.Arg>}; {==})))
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
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Enu{+z0}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Lab{+z0}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Lab{+w0}:
              -t8 = Ev.Eval.walk(z2, nE(e), Con{Ev.Arg{nq(q), x}, nX(rest)})
              if_same(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.walk.pick(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, xs)), Ev.Eval.walk.pick(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, nE(e), nX(rest)), t8), live_nq(q), By.bool(Sd.Name.is_eq(w0, z0), b2 => {nW(Ev.Eval.walk.pick(b2, Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, xs))) == nW(Ev.Eval.walk.pick(b2, Ev.Eval.walk(z1, nE(e), nX(rest)), t8)) : Maybe<Maybe<Bk.Term>>}, walk_same(z1, e, rest), walk_same(z2, e, xs)))
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{_, _}, _}:
          {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Rfl{}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      some_same(Te.spine.subst(xs, b, e), spine.nX(xs, b, e), leaf_same(b, e, xs))

def head_nrm(t: Bk.Term) -> {nrm(Ev.Term.head(t)) == Ev.Term.head(nrm(t)) : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, +z1, _}:
      head_nrm(z1)
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def args_nrm(t: Bk.Term, +xs: List<&2, Ev.Arg>) -> {nX(Ev.Term.args(t, xs)) == Ev.Term.args(nrm(t), nX(xs)) : List<&2, Ev.Arg>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      args_nrm(z1, Con{Ev.Arg{z0, z2}, xs})
    case Bk.Term.Sig{_, _, _}:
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def call_walk(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> {nW(Ev.Eval.callWalk(ds, t)) == nW(Ev.Eval.callWalk(ds, nrm(t))) : Maybe<Maybe<Bk.Term>>}:
  +t1 = Ev.Term.args(t, Nil{})
  %head_nrm(t) : {nW(Ev.Eval.callWalk(ds, t)) == nW(Ev.Eval.callWalk.head(ds, _, Ev.Term.args(nrm(t), Nil{}))) : Maybe<Maybe<Bk.Term>>}
  %args_nrm(t, Nil{}) : {nW(Ev.Eval.callWalk(ds, t)) == nW(Ev.Eval.callWalk.head(ds, nrm(Ev.Term.head(t)), _)) : Maybe<Maybe<Bk.Term>>}
  {\{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: z0 => {\{None: {==}; \{Some: \{Bk.Def: _ => _ => v => _ => walk_same(v, Nil{}, t1); \{}}; \{}}} : @m2: Maybe<Bk.Def> -> {nW(Ev.Eval.callWalk.def(m2, t1)) == nW(Ev.Eval.callWalk.def(m2, nX(t1))) : Maybe<Maybe<Bk.Term>>}}(Ev.Book.get(ds, z0)); \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}} : @h2: Bk.Term -> {nW(Ev.Eval.callWalk.head(ds, h2, t1)) == nW(Ev.Eval.callWalk.head(ds, nrm(h2), nX(t1))) : Maybe<Maybe<Bk.Term>>}}(Ev.Term.head(t))

def waits_nw(r: Maybe<Maybe<Bk.Term>>) -> {Ev.Eval.waits(nW(r)) == Ev.Eval.waits(r) : Bool}:
  match r:
    case None{}:
      {==}
    case Some{None{}}:
      {==}
    case Some{Some{_}}:
      {==}

# Values
# ------

def vals_app(b: Bool, -a: Bool, -c: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, e: {a == c : Bool}, f: {Ev.Eval.waits(r) == Ev.Eval.waits(s) : Bool}) -> {Ev.Eval.vals.app(b, a, r) == Ev.Eval.vals.app(b, c, s) : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      Bo.and.both(a, Ev.Eval.waits(r), c, Ev.Eval.waits(s), e, f)

# t is a value as nrm(t) is
def vals_same(+t: Bk.Term, +ds: List<&2, Bk.Def>, b: Bool) -> {Ev.Eval.vals(ds, t, b) == Ev.Eval.vals(ds, nrm(t), b) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      -t1 = Bool.or(Bool.not(Ev.Quan.live(nq(z0))), vals.nrm(ds, z2))
      vals_app(b, Te3.and.vals(ds, z1, z0, z2), Bool.and(Ev.Eval.vals(ds, nrm(z1), True{}), t1), Ev.Eval.callWalk(ds, t), Ev.Eval.callWalk(ds, nrm(t)), Bo.and.both(Ev.Eval.vals(ds, z1, True{}), Te3.or.vals(z0, ds, z2), Ev.Eval.vals(ds, nrm(z1), True{}), t1, vals_same(z1, ds, True{}), or_eq(Ev.Quan.live(z0), Ev.Quan.live(nq(z0)), Ev.Eval.vals(ds, z2, False{}), vals.nrm(ds, z2), live_nq(z0), vals_same(z2, ds, False{}))), (%waits_nw(Ev.Eval.callWalk(ds, t)) : {_ == Ev.Eval.waits(Ev.Eval.callWalk(ds, nrm(t))) : Bool}; %waits_nw(Ev.Eval.callWalk(ds, nrm(t))) : {Ev.Eval.waits(nW(Ev.Eval.callWalk(ds, t))) == _ : Bool}; (%call_walk(ds, t) : {Ev.Eval.waits(nW(Ev.Eval.callWalk(ds, t))) == Ev.Eval.waits(_) : Bool}; {==})))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      match b:
        case True{}:
          {==}
        case False{}:
          Bo.and.both(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, b)), Ev.Eval.vals(ds, z2, b), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, nrm(z1), b)), Ev.Eval.vals(ds, nrm(z2), b), or_eq(Ev.Quan.live(z0), Ev.Quan.live(z0), Ev.Eval.vals(ds, z1, b), Ev.Eval.vals(ds, nrm(z1), b), {==}, vals_same(z1, ds, b)), vals_same(z2, ds, b))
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# Steps
# -----

def call_if(ok: Bool, r: Maybe<Maybe<Bk.Term>>) -> {nM(Ev.Eval.call.if(ok, r)) == Ev.Eval.call.if(ok, nW(r)) : Maybe<Bk.Term>}:
  match ok r:
    case True{} None{}:
      {==}
    case _ Some{None{}}:
      {==}
    case _ Some{Some{_}}:
      {==}
    case False{} None{}:
      {==}
def call_same(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> {nM(Ev.Eval.call(ds, t)) == nM(Ev.Eval.call(ds, nrm(t))) : Maybe<Bk.Term>}:
  +t2 = Ev.Eval.vals(ds, t, True{})
  -t1 = Ev.Eval.call.if(t2, nW(Ev.Eval.callWalk(ds, t)))
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.call(ds, t)), t1, call_if(t2, Ev.Eval.callWalk(ds, t))) : {_ == nM(Ev.Eval.call(ds, nrm(t))) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.call(ds, nrm(t))), Ev.Eval.call.if(Ev.Eval.vals(ds, nrm(t), True{}), nW(Ev.Eval.callWalk(ds, nrm(t)))), call_if(Ev.Eval.vals(ds, nrm(t), True{}), Ev.Eval.callWalk(ds, nrm(t)))) : {t1 == _ : Maybe<Bk.Term>}
  %vals_same(t, ds, True{}) : {t1 == Ev.Eval.call.if(_, nW(Ev.Eval.callWalk(ds, nrm(t)))) : Maybe<Bk.Term>}
  %call_walk(ds, t) : {t1 == Ev.Eval.call.if(t2, _) : Maybe<Bk.Term>}
  {==}

def redex_if(+b: Bool, -c: Bool, -u: Bk.Term, -v: Bk.Term, e: {b == c : Bool}, h: {nrm(u) == nrm(v) : Bk.Term}) -> {nM(Ev.Eval.redex.if(b, u)) == nM(Ev.Eval.redex.if(c, v)) : Maybe<Bk.Term>}:
  %e : {nM(Ev.Eval.redex.if(b, u)) == nM(Ev.Eval.redex.if(_, v)) : Maybe<Bk.Term>}
  By.bool(b, b2 => {nM(Ev.Eval.redex.if(b2, u)) == nM(Ev.Eval.redex.if(b2, v)) : Maybe<Bk.Term>}, (%h : {Some{nrm(u)} == Some{_} : Maybe<Bk.Term>}; {==}), {==})

def redex_same(+ds: List<&2, Bk.Def>, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term) -> {nM(Ev.Eval.redex(ds, q, f, x)) == nM(Ev.Eval.redex(ds, nq(q), nrm(f), nrm(x))) : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.Var{+z0}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Ref{+z0}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Ann{+z0, +z1}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Let{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Typ{+z0}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Min{+z0, +z1}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.All{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Lam{+z0, +z1}:
      -t1 = Ev.Term.inst(nrm(z1), nrm(x))
      redex_if(Ev.Quan.binds(z0, q, x), Ev.Quan.binds(z0, nq(q), nrm(x)), Ev.Term.inst(z1, x), t1, binds_same(z0, q, x), Equal.trans(Bk.Term, nrm(Ev.Term.inst(z1, x)), t1, nrm(t1), nrm_subst(z1, Con{x, Nil{}}, 0n), (%Equal.sym(Bk.Term, nrm(t1), Ev.Term.inst(nrm(nrm(z1)), nrm(nrm(x))), nrm_subst(nrm(z1), Con{nrm(x), Nil{}}, 0n)) : {t1 == _ : Bk.Term}; %nrm2(z1) : {t1 == Ev.Term.inst(_, nrm(nrm(x))) : Bk.Term}; %nrm2(x) : {t1 == Ev.Term.inst(nrm(z1), _) : Bk.Term}; {==})))
    case Bk.Term.App{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Prj{+z0}:
      match x:
        case Bk.Term.Var{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ref{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ann{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Let{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Typ{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Min{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.All{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lam{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.App{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Sig{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Tup{+w0, +w1, +w2}:
          -t3 = nq(Ev.Quan.fld(w0, q))
          -t2: Bk.Term = Bk.Term.App{nq(q), Bk.Term.App{t3, nrm(z0), nrm(w1)}, nrm(w2)}
          redex_if(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Te.App.App(q, w0, z0, w1, w2), Bk.Term.App{nq(q), Bk.Term.App{Ev.Quan.fld(w0, nq(q)), nrm(z0), nrm(w1)}, nrm(w2)}, live_nq(q), (%nq2(q) : {t2 == Bk.Term.App{_, Bk.Term.App{nq(Ev.Quan.fld(w0, nq(q))), nrm(nrm(z0)), nrm(nrm(w1))}, nrm(nrm(w2))} : Bk.Term}; %fld_nq(w0, q) : {t2 == Bk.Term.App{nq(q), Bk.Term.App{_, nrm(nrm(z0)), nrm(nrm(w1))}, nrm(nrm(w2))} : Bk.Term}; %nrm2(z0) : {t2 == Bk.Term.App{nq(q), Bk.Term.App{t3, _, nrm(nrm(w1))}, nrm(nrm(w2))} : Bk.Term}; %nrm2(w1) : {t2 == Bk.Term.App{nq(q), Bk.Term.App{t3, nrm(z0), _}, nrm(nrm(w2))} : Bk.Term}; %nrm2(w2) : {t2 == Bk.Term.App{nq(q), Bk.Term.App{t3, nrm(z0), nrm(w1)}, _} : Bk.Term}; {==}))
        case Bk.Term.Prj{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Enu{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lab{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Mat{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Efq{}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Eql{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rfl{}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Enu{+z0}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Lab{+z0}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match x:
        case Bk.Term.Var{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ref{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Ann{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Let{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Typ{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Min{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.All{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lam{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.App{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Sig{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Tup{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Prj{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Enu{+w0}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Lab{+w0}:
          -t4: Bk.Term = Bk.Term.App{nq(q), nrm(z2), Bk.Term.Lab{w0}}
          redex_if(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.redex.pick(Sd.Name.is_eq(w0, z0), z1, Bk.Term.App{q, z2, x}), Ev.Eval.redex.pick(Sd.Name.is_eq(w0, z0), nrm(z1), Bk.Term.App{nq(q), nrm(z2), x}), live_nq(q), By.bool(Sd.Name.is_eq(w0, z0), b => {nrm(Ev.Eval.redex.pick(b, z1, Te.App.Lab(q, z2, w0))) == nrm(Ev.Eval.redex.pick(b, nrm(z1), t4)) : Bk.Term}, nrm2(z1), (%nq2(q) : {t4 == Bk.Term.App{_, nrm(nrm(z2)), Bk.Term.Lab{w0}} : Bk.Term}; %nrm2(z2) : {t4 == Bk.Term.App{nq(q), _, Bk.Term.Lab{w0}} : Bk.Term}; {==})))
        case Bk.Term.Mat{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Efq{}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Eql{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rfl{}:
          call_same(ds, Bk.Term.App{q, f, x})
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Efq{}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Rfl{}:
      call_same(ds, Bk.Term.App{q, f, x})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, f, x})

def push_app(-q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, sf: Maybe<Bk.Term>, vf: Bool, l: Bool, sx: Maybe<Bk.Term>, vx: Bool, -r: Maybe<Bk.Term>) -> {nM(Ev.Eval.step.app(q, f, x, sf, vf, l, sx, vx, r)) == Ev.Eval.step.app(nq(q), nrm(f), nrm(x), nM(sf), vf, l, nM(sx), vx, nM(r)) : Maybe<Bk.Term>}:
  match sf vf l sx vx:
    case Some{_} _ _ _ _:
      {==}
    case None{} False{} _ _ _:
      {==}
    case None{} True{} False{} _ _:
      {==}
    case None{} True{} True{} Some{_} _:
      {==}
    case None{} True{} True{} None{} True{}:
      {==}
    case None{} True{} True{} None{} False{}:
      {==}

def push_unlet(b: Bool, +f: Bk.Term, +v: Bk.Term) -> {nM(Ev.Eval.step.unlet(b, f, v)) == Ev.Eval.step.unlet(b, nrm(f), nrm(v)) : Maybe<Bk.Term>}:
  match b:
    case True{}:
      %nrm_subst(f, Con{v, Nil{}}, 0n) : {Some{nrm(Ev.Term.inst(f, v))} == Some{_} : Maybe<Bk.Term>}
      {==}
    case False{}:
      {==}

def push_let(-q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, l: Bool, sv: Maybe<Bk.Term>, vv: Bool, +b: Bool) -> {nM(Ev.Eval.step.let(q, v, f, l, sv, vv, b)) == Ev.Eval.step.let(q, nrm(v), nrm(f), l, nM(sv), vv, b) : Maybe<Bk.Term>}:
  match l sv vv:
    case False{} _ _:
      push_unlet(b, f, v)
    case True{} Some{_} _:
      {==}
    case True{} None{} True{}:
      push_unlet(b, f, v)
    case True{} None{} False{}:
      {==}

def push_tup_b(-q: Bk.Quan, -a: Bk.Term, sb: Maybe<Bk.Term>) -> {nM(Ev.Eval.step.tup_b(q, a, sb)) == Ev.Eval.step.tup_b(q, nrm(a), nM(sb)) : Maybe<Bk.Term>}:
  match sb:
    case Some{_}:
      {==}
    case None{}:
      {==}

def push_tup(-q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, l: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>) -> {nM(Ev.Eval.step.tup(q, a, b, l, sa, va, sb)) == Ev.Eval.step.tup(q, nrm(a), nrm(b), l, nM(sa), va, nM(sb)) : Maybe<Bk.Term>}:
  match l sa va:
    case False{} _ _:
      push_tup_b(q, a, sb)
    case True{} Some{_} _:
      {==}
    case True{} None{} True{}:
      push_tup_b(q, a, sb)
    case True{} None{} False{}:
      {==}

def push_rwt(+e: Bk.Term, -P: Bk.Term, -f: Bk.Term, se: Maybe<Bk.Term>, ve: Bool) -> {nM(Ev.Eval.step.rwt(e, P, f, se, ve)) == Ev.Eval.step.rwt(nrm(e), nrm(P), nrm(f), nM(se), ve) : Maybe<Bk.Term>}:
  match se ve:
    case Some{_} _:
      {==}
    case None{} True{}:
      {\{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}} : @e2: Bk.Term -> {nM(Ev.Eval.step.cast(e2, f)) == Ev.Eval.step.cast(nrm(e2), nrm(f)) : Maybe<Bk.Term>}}(e)
    case None{} False{}:
      {==}

def push_min(-a: Bk.Term, -b: Bk.Term, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool, -m: Maybe<Bk.Term>) -> {nM(Ev.Eval.step.min(a, b, sa, va, sb, vb, m)) == Ev.Eval.step.min(nrm(a), nrm(b), nM(sa), va, nM(sb), vb, nM(m)) : Maybe<Bk.Term>}:
  match sa va sb vb:
    case Some{_} _ _ _:
      {==}
    case None{} False{} _ _:
      {==}
    case None{} True{} Some{_} _:
      {==}
    case None{} True{} None{} True{}:
      {==}
    case None{} True{} None{} False{}:
      {==}

# a step of t is one of nrm(t)
def step_same(t: Bk.Term, +ds: List<&2, Bk.Def>) -> {nM(Ev.Eval.step(ds, t)) == nM(Ev.Eval.step(ds, nrm(t))) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+z0}:
      call_same(ds, t)
    case Bk.Term.Ann{+z0, _}:
      %nrm2(z0) : {Some{nrm(z0)} == Some{_} : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      -t7 = nM(Ev.Eval.step(ds, nrm(z1)))
      +t6 = Ev.Eval.vals(ds, z1, False{})
      +t5 = vals.nrm(ds, z1)
      -t3 = Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1))
      +t2 = Ev.Quan.live(z0)
      +t1 = Ev.Quan.fits(z0, nrm(z1))
      -t4 = nM(Ev.Eval.step.let(z0, nrm(z1), nrm(z2), t2, Ev.Eval.step(ds, nrm(z1)), t5, t1))
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.let(z0, z1, z2, t2, Ev.Eval.step(ds, z1), t6, Ev.Quan.fits(z0, z1))), t3, push_let(z0, z1, z2, t2, Ev.Eval.step(ds, z1), t6, Ev.Quan.fits(z0, z1))) : {_ == t4 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t4, Ev.Eval.step.let(z0, nrm(nrm(z1)), nrm(nrm(z2)), t2, t7, t5, t1), push_let(z0, nrm(z1), nrm(z2), t2, Ev.Eval.step(ds, nrm(z1)), t5, t1)) : {t3 == _ : Maybe<Bk.Term>}
      %nrm2(z1) : {t3 == Ev.Eval.step.let(z0, _, nrm(nrm(z2)), t2, t7, t5, t1) : Maybe<Bk.Term>}
      %nrm2(z2) : {t3 == Ev.Eval.step.let(z0, nrm(z1), _, t2, t7, t5, t1) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {t3 == Ev.Eval.step.let(z0, nrm(z1), nrm(z2), t2, _, t5, t1) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {t3 == Ev.Eval.step.let(z0, nrm(z1), nrm(z2), t2, nM(Ev.Eval.step(ds, z1)), _, t1) : Maybe<Bk.Term>}
      %fits_same(z0, z1) : {t3 == Ev.Eval.step.let(z0, nrm(z1), nrm(z2), t2, nM(Ev.Eval.step(ds, z1)), t6, _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      -t16 = nM(Ev.Eval.step(ds, nrm(z0)))
      -t15 = nM(Ev.Eval.step(ds, z0))
      +t14 = vals.nrm(ds, z0)
      +t13 = Ev.Eval.vals(ds, z0, False{})
      +t12 = vals.nrm(ds, z1)
      -t11 = nM(Ev.Eval.step(ds, nrm(z1)))
      -t9 = Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1)))
      -t8 = Ev.Eval.meet(nrm(z0), nrm(z1))
      -t10 = nM(Ev.Eval.step.min(nrm(z0), nrm(z1), Ev.Eval.step(ds, nrm(z0)), t14, Ev.Eval.step(ds, nrm(z1)), t12, t8))
      %Equal.sym(Maybe<Bk.Term>, nM(Te4.min.step(z0, z1, ds)), t9, push_min(z0, z1, Ev.Eval.step(ds, z0), t13, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.meet(z0, z1))) : {_ == t10 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t10, Ev.Eval.step.min(nrm(nrm(z0)), nrm(nrm(z1)), t16, t14, t11, t12, nM(t8)), push_min(nrm(z0), nrm(z1), Ev.Eval.step(ds, nrm(z0)), t14, Ev.Eval.step(ds, nrm(z1)), t12, t8)) : {t9 == _ : Maybe<Bk.Term>}
      %nrm2(z0) : {t9 == Ev.Eval.step.min(_, nrm(nrm(z1)), t16, t14, t11, t12, nM(t8)) : Maybe<Bk.Term>}
      %nrm2(z1) : {t9 == Ev.Eval.step.min(nrm(z0), _, t16, t14, t11, t12, nM(t8)) : Maybe<Bk.Term>}
      %step_same(z0, ds) : {t9 == Ev.Eval.step.min(nrm(z0), nrm(z1), _, t14, t11, t12, nM(t8)) : Maybe<Bk.Term>}
      %vals_same(z0, ds, False{}) : {t9 == Ev.Eval.step.min(nrm(z0), nrm(z1), t15, _, t11, t12, nM(t8)) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {t9 == Ev.Eval.step.min(nrm(z0), nrm(z1), t15, t13, _, t12, nM(t8)) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {t9 == Ev.Eval.step.min(nrm(z0), nrm(z1), t15, t13, nM(Ev.Eval.step(ds, z1)), _, nM(t8)) : Maybe<Bk.Term>}
      %{\{Bk.Term.Var: _ => b2 => {==}; \{Bk.Term.Ref: _ => b2 => {==}; \{Bk.Term.Ann: _ => _ => b2 => {==}; \{Bk.Term.Let: _ => _ => _ => b2 => {==}; \{Bk.Term.Typ: _ => b2 => {==}; \{Bk.Term.Min: _ => _ => b2 => {==}; \{Bk.Term.All: _ => _ => _ => b2 => {==}; \{Bk.Term.Lam: _ => _ => b2 => {==}; \{Bk.Term.App: _ => _ => _ => b2 => {==}; \{Bk.Term.Sig: _ => _ => _ => b2 => {==}; \{Bk.Term.Tup: _ => _ => _ => b2 => {==}; \{Bk.Term.Prj: _ => b2 => {==}; \{Bk.Term.Enu: _ => b2 => {==}; \{Bk.Term.Lab: _ => \{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}; \{Bk.Term.Mat: _ => _ => _ => b2 => {==}; \{Bk.Term.Efq: b2 => {==}; \{Bk.Term.Eql: _ => _ => _ => b2 => {==}; \{Bk.Term.Rfl: b2 => {==}; \{Bk.Term.Rwt: _ => _ => _ => b2 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @a2: Bk.Term -> @b2: Bk.Term -> {nM(Ev.Eval.meet(a2, b2)) == nM(Ev.Eval.meet(nrm(a2), nrm(b2))) : Maybe<Bk.Term>}}(z0, z1) : {t9 == Ev.Eval.step.min(nrm(z0), nrm(z1), t15, t13, nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      +t27 = Ev.Quan.live(z0)
      -t26 = nM(Ev.Eval.step(ds, nrm(z1)))
      +t25 = vals.nrm(ds, z1)
      -t24 = nM(Ev.Eval.step(ds, z1))
      +t23 = Ev.Eval.vals(ds, z1, False{})
      +t22 = vals.nrm(ds, z2)
      +t21 = Ev.Quan.live(nq(z0))
      -t20 = nM(Ev.Eval.step(ds, nrm(z2)))
      -t18 = Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2)))
      -t17 = Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2))
      -t19 = nM(Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z1)), t25, t21, Ev.Eval.step(ds, nrm(z2)), t22, t17))
      %Equal.sym(Maybe<Bk.Term>, nM(Te4.app.step(z0, z1, z2, ds)), t18, push_app(z0, z1, z2, Ev.Eval.step(ds, z1), t23, t27, Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2))) : {_ == t19 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t19, Ev.Eval.step.app(nq(nq(z0)), nrm(nrm(z1)), nrm(nrm(z2)), t26, t25, t21, t20, t22, nM(t17)), push_app(nq(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z1)), t25, t21, Ev.Eval.step(ds, nrm(z2)), t22, t17)) : {t18 == _ : Maybe<Bk.Term>}
      %nq2(z0) : {t18 == Ev.Eval.step.app(_, nrm(nrm(z1)), nrm(nrm(z2)), t26, t25, t21, t20, t22, nM(t17)) : Maybe<Bk.Term>}
      %nrm2(z1) : {t18 == Ev.Eval.step.app(nq(z0), _, nrm(nrm(z2)), t26, t25, t21, t20, t22, nM(t17)) : Maybe<Bk.Term>}
      %nrm2(z2) : {t18 == Ev.Eval.step.app(nq(z0), nrm(z1), _, t26, t25, t21, t20, t22, nM(t17)) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {t18 == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), _, t25, t21, t20, t22, nM(t17)) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {t18 == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), t24, _, t21, t20, t22, nM(t17)) : Maybe<Bk.Term>}
      %live_nq(z0) : {t18 == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), t24, t23, _, t20, t22, nM(t17)) : Maybe<Bk.Term>}
      %step_same(z2, ds) : {t18 == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), t24, t23, t27, _, t22, nM(t17)) : Maybe<Bk.Term>}
      %vals_same(z2, ds, False{}) : {t18 == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), t24, t23, t27, nM(Ev.Eval.step(ds, z2)), _, nM(t17)) : Maybe<Bk.Term>}
      %redex_same(ds, z0, z1, z2) : {t18 == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), t24, t23, t27, nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      -t33 = nM(Ev.Eval.step(ds, nrm(z1)))
      +t32 = vals.nrm(ds, z1)
      -t31 = nM(Ev.Eval.step(ds, nrm(z2)))
      +t30 = Ev.Quan.live(z0)
      -t29 = Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2)))
      -t28 = nM(Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), t30, Ev.Eval.step(ds, nrm(z1)), t32, Ev.Eval.step(ds, nrm(z2))))
      %Equal.sym(Maybe<Bk.Term>, nM(Te4.tup.live(z0, z1, z2, ds)), t29, push_tup(z0, z1, z2, t30, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.step(ds, z2))) : {_ == t28 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t28, Ev.Eval.step.tup(z0, nrm(nrm(z1)), nrm(nrm(z2)), t30, t33, t32, t31), push_tup(z0, nrm(z1), nrm(z2), t30, Ev.Eval.step(ds, nrm(z1)), t32, Ev.Eval.step(ds, nrm(z2)))) : {t29 == _ : Maybe<Bk.Term>}
      %nrm2(z1) : {t29 == Ev.Eval.step.tup(z0, _, nrm(nrm(z2)), t30, t33, t32, t31) : Maybe<Bk.Term>}
      %nrm2(z2) : {t29 == Ev.Eval.step.tup(z0, nrm(z1), _, t30, t33, t32, t31) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {t29 == Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), t30, _, t32, t31) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {t29 == Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), t30, nM(Ev.Eval.step(ds, z1)), _, t31) : Maybe<Bk.Term>}
      %step_same(z2, ds) : {t29 == Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), t30, nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), _) : Maybe<Bk.Term>}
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
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      -t37 = nM(Ev.Eval.step(ds, nrm(z0)))
      +t35 = vals.nrm(ds, z0)
      -t36 = nM(Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z0)), t35))
      -t34 = Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}))
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.rwt(z0, z1, z2, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}))), t34, push_rwt(z0, z1, z2, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}))) : {_ == t36 : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, t36, Ev.Eval.step.rwt(nrm(nrm(z0)), nrm(nrm(z1)), nrm(nrm(z2)), t37, t35), push_rwt(nrm(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z0)), t35)) : {t34 == _ : Maybe<Bk.Term>}
      %nrm2(z0) : {t34 == Ev.Eval.step.rwt(_, nrm(nrm(z1)), nrm(nrm(z2)), t37, t35) : Maybe<Bk.Term>}
      %nrm2(z1) : {t34 == Ev.Eval.step.rwt(nrm(z0), _, nrm(nrm(z2)), t37, t35) : Maybe<Bk.Term>}
      %nrm2(z2) : {t34 == Ev.Eval.step.rwt(nrm(z0), nrm(z1), _, t37, t35) : Maybe<Bk.Term>}
      %step_same(z0, ds) : {t34 == Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), _, t35) : Maybe<Bk.Term>}
      %vals_same(z0, ds, False{}) : {t34 == Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), _) : Maybe<Bk.Term>}
      {==}

# Runs
# ----

def run_same(n: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) -> {nM(Ev.Eval.run(n, ds, r)) == nM(Ev.Eval.run(n, ds, nM(r))) : Maybe<Bk.Term>}:
  match n:
    case 0n:
      match r:
        case None{}:
          {==}
        case Some{+t}:
          %nrm2(t) : {Some{nrm(t)} == Some{_} : Maybe<Bk.Term>}
          {==}
    case 1n++m:
      match r:
        case None{}:
          {==}
        case Some{+t}:
          -t2 = nM(Ev.Eval.run(m, ds, Ev.Eval.step(ds, nrm(t))))
          -t1 = nM(Ev.Eval.run(m, ds, nM(Ev.Eval.step(ds, t))))
          %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.run(m, ds, Ev.Eval.step(ds, t))), t1, run_same(m, ds, Ev.Eval.step(ds, t))) : {_ == t2 : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, t2, nM(Ev.Eval.run(m, ds, nM(Ev.Eval.step(ds, nrm(t))))), run_same(m, ds, Ev.Eval.step(ds, nrm(t)))) : {t1 == _ : Maybe<Bk.Term>}
          %step_same(t, ds) : {t1 == nM(Ev.Eval.run(m, ds, _)) : Maybe<Bk.Term>}
          {==}

def steps_same(+n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, e: {nrm(t) == nrm(u) : Bk.Term}) -> {nM(Ev.Eval.steps(n, ds, t)) == nM(Ev.Eval.steps(n, ds, u)) : Maybe<Bk.Term>}:
  -t1 = nM(Ev.Eval.run(n, ds, Some{nrm(t)}))
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.steps(n, ds, t)), t1, run_same(n, ds, Some{t})) : {_ == nM(Ev.Eval.steps(n, ds, u)) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.steps(n, ds, u)), nM(Ev.Eval.run(n, ds, Some{nrm(u)})), run_same(n, ds, Some{u})) : {t1 == _ : Maybe<Bk.Term>}
  %e : {t1 == nM(Ev.Eval.run(n, ds, Some{_})) : Maybe<Bk.Term>}
  {==}

# Bytes and requests
# ------------------

# Programs and sessions
# ---------------------

# a function applied at another live quantity
def apps(q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, h: K.Yes(Ev.Quan.live(q))) -> {nrm(Bk.Term.App{q, f, x}) == nrm(Bk.Term.App{Bk.Quan.Q1{}, f, x}) : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({nrm(Bk.Term.App{q, f, x}) == nrm(Bk.Term.App{Bk.Quan.Q1{}, f, x}) : Bk.Term}, h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}
