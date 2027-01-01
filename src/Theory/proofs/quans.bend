import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss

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

def lives_nq(p: Bk.Quan, q: Bk.Quan) -> {Ev.Quan.lives_as(p, q) == Ev.Quan.lives_as(p, nq(q)) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def fld_nq(r: Bk.Quan, q: Bk.Quan) -> {nq(Ev.Quan.fld(r, q)) == nq(Ev.Quan.fld(r, nq(q))) : Bk.Quan}:
  match r q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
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
      %nq2(z0) : {Bk.Term.App{nq(z0), nrm(z1), nrm(z2)} == Bk.Term.App{_, nrm(nrm(z1)), nrm(nrm(z2))} : Bk.Term}
      %nrm2(z1) : {Bk.Term.App{nq(z0), nrm(z1), nrm(z2)} == Bk.Term.App{nq(z0), _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.App{nq(z0), nrm(z1), nrm(z2)} == Bk.Term.App{nq(z0), nrm(z1), _} : Bk.Term}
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
      %nrm2(z0) : {Bk.Term.Eql{nrm(z0), nrm(z1), nrm(z2)} == Bk.Term.Eql{_, nrm(nrm(z1)), nrm(nrm(z2))} : Bk.Term}
      %nrm2(z1) : {Bk.Term.Eql{nrm(z0), nrm(z1), nrm(z2)} == Bk.Term.Eql{nrm(z0), _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.Eql{nrm(z0), nrm(z1), nrm(z2)} == Bk.Term.Eql{nrm(z0), nrm(z1), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      %nrm2(z0) : {Bk.Term.Rwt{nrm(z0), nrm(z1), nrm(z2)} == Bk.Term.Rwt{_, nrm(nrm(z1)), nrm(nrm(z2))} : Bk.Term}
      %nrm2(z1) : {Bk.Term.Rwt{nrm(z0), nrm(z1), nrm(z2)} == Bk.Term.Rwt{nrm(z0), _, nrm(nrm(z2))} : Bk.Term}
      %nrm2(z2) : {Bk.Term.Rwt{nrm(z0), nrm(z1), nrm(z2)} == Bk.Term.Rwt{nrm(z0), nrm(z1), _} : Bk.Term}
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
      %nq2(q) : {Con{Ev.Arg{nq(q), nrm(x)}, nX(rest)} == Con{Ev.Arg{_, nrm(nrm(x))}, nX(nX(rest))} : List<&2, Ev.Arg>}
      %nrm2(x) : {Con{Ev.Arg{nq(q), nrm(x)}, nX(rest)} == Con{Ev.Arg{nq(q), _}, nX(nX(rest))} : List<&2, Ev.Arg>}
      %nX2(rest) : {Con{Ev.Arg{nq(q), nrm(x)}, nX(rest)} == Con{Ev.Arg{nq(q), nrm(x)}, _} : List<&2, Ev.Arg>}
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
      %nrm_shift(z0, k, d) : {Bk.Term.Ann{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d))} == Bk.Term.Ann{_, Ev.Term.shift(nrm(z1), k, d)} : Bk.Term}
      %nrm_shift(z1, k, d) : {Bk.Term.Ann{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d))} == Bk.Term.Ann{nrm(Ev.Term.shift(z0, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      %nrm_shift(z1, k, d) : {Bk.Term.Let{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))} == Bk.Term.Let{z0, _, Ev.Term.shift(nrm(z2), k, 1n+d)} : Bk.Term}
      %nrm_shift(z2, k, 1n+d) : {Bk.Term.Let{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))} == Bk.Term.Let{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+z0}:
      %nrm_shift(z0, k, d) : {Bk.Term.Typ{nrm(Ev.Term.shift(z0, k, d))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+z0, +z1}:
      %nrm_shift(z0, k, d) : {Bk.Term.Min{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d))} == Bk.Term.Min{_, Ev.Term.shift(nrm(z1), k, d)} : Bk.Term}
      %nrm_shift(z1, k, d) : {Bk.Term.Min{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d))} == Bk.Term.Min{nrm(Ev.Term.shift(z0, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      %nrm_shift(z1, k, d) : {Bk.Term.All{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))} == Bk.Term.All{z0, _, Ev.Term.shift(nrm(z2), k, 1n+d)} : Bk.Term}
      %nrm_shift(z2, k, 1n+d) : {Bk.Term.All{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))} == Bk.Term.All{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      %nrm_shift(z1, k, 1n+d) : {Bk.Term.Lam{z0, nrm(Ev.Term.shift(z1, k, 1n+d))} == Bk.Term.Lam{z0, _} : Bk.Term}
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      %nrm_shift(z1, k, d) : {Bk.Term.App{nq(z0), nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.App{nq(z0), _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {Bk.Term.App{nq(z0), nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.App{nq(z0), nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      %nrm_shift(z1, k, d) : {Bk.Term.Sig{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))} == Bk.Term.Sig{z0, _, Ev.Term.shift(nrm(z2), k, 1n+d)} : Bk.Term}
      %nrm_shift(z2, k, 1n+d) : {Bk.Term.Sig{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, 1n+d))} == Bk.Term.Sig{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      %nrm_shift(z1, k, d) : {Bk.Term.Tup{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Tup{z0, _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {Bk.Term.Tup{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Tup{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+z0}:
      %nrm_shift(z0, k, d) : {Bk.Term.Prj{nrm(Ev.Term.shift(z0, k, d))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      %nrm_shift(z1, k, d) : {Bk.Term.Mat{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Mat{z0, _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {Bk.Term.Mat{z0, nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Mat{z0, nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      %nrm_shift(z0, k, d) : {Bk.Term.Eql{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Eql{_, Ev.Term.shift(nrm(z1), k, d), Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z1, k, d) : {Bk.Term.Eql{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Eql{nrm(Ev.Term.shift(z0, k, d)), _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {Bk.Term.Eql{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Eql{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      %nrm_shift(z0, k, d) : {Bk.Term.Rwt{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, 2n+d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Rwt{_, Ev.Term.shift(nrm(z1), k, 2n+d), Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z1, k, 2n+d) : {Bk.Term.Rwt{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, 2n+d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Rwt{nrm(Ev.Term.shift(z0, k, d)), _, Ev.Term.shift(nrm(z2), k, d)} : Bk.Term}
      %nrm_shift(z2, k, d) : {Bk.Term.Rwt{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, 2n+d)), nrm(Ev.Term.shift(z2, k, d))} == Bk.Term.Rwt{nrm(Ev.Term.shift(z0, k, d)), nrm(Ev.Term.shift(z1, k, 2n+d)), _} : Bk.Term}
      {==}

def nrm_sub(e: List<&2, Bk.Term>, i: Nat) -> {nrm(Ev.Env.sub(e, i)) == Ev.Env.sub(nE(e), i) : Bk.Term}:
  match e i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      nrm_sub(rest, j)

def nrm_lift.at(lt: Bool, +i: Nat, -v: Bk.Term, -w: Bk.Term, e: {nrm(v) == w : Bk.Term}) -> {nrm(Ev.Term.lift.at(lt, i, v)) == Ev.Term.lift.at(lt, i, w) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      e

def nrm_lift(+e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> {nrm(Ev.Term.lift(e, d, i)) == Ev.Term.lift(nE(e), d, i) : Bk.Term}:
  match d:
    case 0n:
      nrm_sub(e, i)
    case 1n++p:
      nrm_lift.at(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), Ev.Term.shift(Ev.Env.sub(nE(e), Nat.sub(i, 1n+p)), 1n+p, 0n),
        (%nrm_sub(e, Nat.sub(i, 1n+p)) : {nrm(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)) == Ev.Term.shift(_, 1n+p, 0n) : Bk.Term}; nrm_shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n)))

def nrm_subst(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {nrm(Ev.Term.subst(t, e, d)) == Ev.Term.subst(nrm(t), nE(e), d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+z0}:
      nrm_lift(e, d, z0)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      %nrm_subst(z0, e, d) : {Bk.Term.Ann{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d))} == Bk.Term.Ann{_, Ev.Term.subst(nrm(z1), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, d) : {Bk.Term.Ann{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d))} == Bk.Term.Ann{nrm(Ev.Term.subst(z0, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      %nrm_subst(z1, e, d) : {Bk.Term.Let{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))} == Bk.Term.Let{z0, _, Ev.Term.subst(nrm(z2), nE(e), 1n+d)} : Bk.Term}
      %nrm_subst(z2, e, 1n+d) : {Bk.Term.Let{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))} == Bk.Term.Let{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+z0}:
      %nrm_subst(z0, e, d) : {Bk.Term.Typ{nrm(Ev.Term.subst(z0, e, d))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{+z0, +z1}:
      %nrm_subst(z0, e, d) : {Bk.Term.Min{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d))} == Bk.Term.Min{_, Ev.Term.subst(nrm(z1), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, d) : {Bk.Term.Min{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d))} == Bk.Term.Min{nrm(Ev.Term.subst(z0, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      %nrm_subst(z1, e, d) : {Bk.Term.All{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))} == Bk.Term.All{z0, _, Ev.Term.subst(nrm(z2), nE(e), 1n+d)} : Bk.Term}
      %nrm_subst(z2, e, 1n+d) : {Bk.Term.All{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))} == Bk.Term.All{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      %nrm_subst(z1, e, 1n+d) : {Bk.Term.Lam{z0, nrm(Ev.Term.subst(z1, e, 1n+d))} == Bk.Term.Lam{z0, _} : Bk.Term}
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      %nrm_subst(z1, e, d) : {Bk.Term.App{nq(z0), nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.App{nq(z0), _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {Bk.Term.App{nq(z0), nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.App{nq(z0), nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      %nrm_subst(z1, e, d) : {Bk.Term.Sig{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))} == Bk.Term.Sig{z0, _, Ev.Term.subst(nrm(z2), nE(e), 1n+d)} : Bk.Term}
      %nrm_subst(z2, e, 1n+d) : {Bk.Term.Sig{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, 1n+d))} == Bk.Term.Sig{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      %nrm_subst(z1, e, d) : {Bk.Term.Tup{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Tup{z0, _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {Bk.Term.Tup{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Tup{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+z0}:
      %nrm_subst(z0, e, d) : {Bk.Term.Prj{nrm(Ev.Term.subst(z0, e, d))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      %nrm_subst(z1, e, d) : {Bk.Term.Mat{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Mat{z0, _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {Bk.Term.Mat{z0, nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Mat{z0, nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      %nrm_subst(z0, e, d) : {Bk.Term.Eql{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Eql{_, Ev.Term.subst(nrm(z1), nE(e), d), Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, d) : {Bk.Term.Eql{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Eql{nrm(Ev.Term.subst(z0, e, d)), _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {Bk.Term.Eql{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Eql{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      %nrm_subst(z0, e, d) : {Bk.Term.Rwt{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, 2n+d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Rwt{_, Ev.Term.subst(nrm(z1), nE(e), 2n+d), Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z1, e, 2n+d) : {Bk.Term.Rwt{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, 2n+d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Rwt{nrm(Ev.Term.subst(z0, e, d)), _, Ev.Term.subst(nrm(z2), nE(e), d)} : Bk.Term}
      %nrm_subst(z2, e, d) : {Bk.Term.Rwt{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, 2n+d)), nrm(Ev.Term.subst(z2, e, d))} == Bk.Term.Rwt{nrm(Ev.Term.subst(z0, e, d)), nrm(Ev.Term.subst(z1, e, 2n+d)), _} : Bk.Term}
      {==}

def nrm_spine(xs: List<&2, Ev.Arg>, +t: Bk.Term) -> {nrm(Ev.Term.spine(xs, t)) == Ev.Term.spine(nX(xs), nrm(t)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev.Arg{+q, +x}, rest}:
      nrm_spine(rest, Bk.Term.App{q, t, x})

def inst_same(+f: Bk.Term, +x: Bk.Term) -> {nrm(Ev.Term.inst(f, x)) == nrm(Ev.Term.inst(nrm(f), nrm(x))) : Bk.Term}:
  Equal.trans(Bk.Term, nrm(Ev.Term.inst(f, x)), Ev.Term.inst(nrm(f), nrm(x)), nrm(Ev.Term.inst(nrm(f), nrm(x))), nrm_subst(f, Con{x, Nil{}}, 0n),
    (%Equal.sym(Bk.Term, nrm(Ev.Term.inst(nrm(f), nrm(x))), Ev.Term.inst(nrm(nrm(f)), nrm(nrm(x))), nrm_subst(nrm(f), Con{nrm(x), Nil{}}, 0n)) : {Ev.Term.inst(nrm(f), nrm(x)) == _ : Bk.Term};
      %nrm2(f) : {Ev.Term.inst(nrm(f), nrm(x)) == Ev.Term.inst(_, nrm(nrm(x))) : Bk.Term};
      %nrm2(x) : {Ev.Term.inst(nrm(f), nrm(x)) == Ev.Term.inst(nrm(f), _) : Bk.Term};
      {==}))

def leaf_nrm(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>) -> {nrm(Ev.Term.spine(xs, Ev.Term.subst(u, e, 0n))) == Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), nE(e), 0n)) : Bk.Term}:
  %nrm_subst(u, e, 0n) : {nrm(Ev.Term.spine(xs, Ev.Term.subst(u, e, 0n))) == Ev.Term.spine(nX(xs), _) : Bk.Term}
  nrm_spine(xs, Ev.Term.subst(u, e, 0n))

def leaf_same(+u: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>) -> {nrm(Ev.Term.spine(xs, Ev.Term.subst(u, e, 0n))) == nrm(Ev.Term.spine(nX(xs), Ev.Term.subst(u, nE(e), 0n))) : Bk.Term}:
  Equal.trans(Bk.Term, nrm(Ev.Term.spine(xs, Ev.Term.subst(u, e, 0n))), Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), nE(e), 0n)), nrm(Ev.Term.spine(nX(xs), Ev.Term.subst(u, nE(e), 0n))), leaf_nrm(u, e, xs),
    (%Equal.sym(Bk.Term, nrm(Ev.Term.spine(nX(xs), Ev.Term.subst(u, nE(e), 0n))), Ev.Term.spine(nX(nX(xs)), Ev.Term.subst(nrm(u), nE(nE(e)), 0n)), leaf_nrm(u, nE(e), nX(xs))) : {Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), nE(e), 0n)) == _ : Bk.Term};
      %nX2(xs) : {Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), nE(e), 0n)) == Ev.Term.spine(_, Ev.Term.subst(nrm(u), nE(nE(e)), 0n)) : Bk.Term};
      %nE2(e) : {Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), nE(e), 0n)) == Ev.Term.spine(nX(xs), Ev.Term.subst(nrm(u), _, 0n)) : Bk.Term};
      {==}))

# Tests of Eval
# -------------

def or_eq(-a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == b : Bool}, f: {c == d : Bool}) -> {Bool.or(Bool.not(a), c) == Bool.or(Bool.not(b), d) : Bool}:
  %e : {Bool.or(Bool.not(a), c) == Bool.or(Bool.not(_), d) : Bool}
  %f : {Bool.or(Bool.not(a), c) == Bool.or(Bool.not(a), _) : Bool}
  {==}

def and_eq(-a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == b : Bool}, f: {c == d : Bool}) -> {Bool.and(a, c) == Bool.and(b, d) : Bool}:
  %e : {Bool.and(a, c) == Bool.and(_, d) : Bool}
  %f : {Bool.and(a, c) == Bool.and(a, _) : Bool}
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
      and_eq(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(nrm(z1))), Ev.Term.is_data(z2), Ev.Term.is_data(nrm(z2)), or_eq(Ev.Quan.live(z0), Ev.Quan.live(z0), Ev.Term.is_data(z1), Ev.Term.is_data(nrm(z1)), {==}, data_same(z1)), data_same(z2))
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
  and_eq(Ev.Quan.lives_as(p, q), Ev.Quan.lives_as(p, nq(q)), Ev.Quan.fits(p, x), Ev.Quan.fits(p, nrm(x)), lives_nq(p, q), fits_same(p, x))

# Walks
# -----

def if_same.at(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, h: {nW(r) == nW(s) : Maybe<Maybe<Bk.Term>>}) -> {nW(Ev.Eval.walk.if(b, r)) == nW(Ev.Eval.walk.if(b, s)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def if_same(+b: Bool, -c: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, e: {b == c : Bool}, h: {nW(r) == nW(s) : Maybe<Maybe<Bk.Term>>}) -> {nW(Ev.Eval.walk.if(b, r)) == nW(Ev.Eval.walk.if(c, s)) : Maybe<Maybe<Bk.Term>>}:
  %e : {nW(Ev.Eval.walk.if(b, r)) == nW(Ev.Eval.walk.if(_, s)) : Maybe<Maybe<Bk.Term>>}
  if_same.at(b, r, s, h)

def pick_same(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>, -s2: Maybe<Maybe<Bk.Term>>, h: {nW(r) == nW(r2) : Maybe<Maybe<Bk.Term>>}, g: {nW(s) == nW(s2) : Maybe<Maybe<Bk.Term>>}) -> {nW(Ev.Eval.walk.pick(b, r, s)) == nW(Ev.Eval.walk.pick(b, r2, s2)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      h
    case False{}:
      g

def some_same(-u: Bk.Term, -v: Bk.Term, e: {nrm(u) == nrm(v) : Bk.Term}) -> {nW(Some{Some{u}}) == nW(Some{Some{v}}) : Maybe<Maybe<Bk.Term>>}:
  %e : {Some{Some{nrm(u)}} == Some{Some{_}} : Maybe<Maybe<Bk.Term>>}
  {==}

def app_same(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, -v: Bk.Term, h: {nW(r) == nW(s) : Maybe<Maybe<Bk.Term>>}, e: {nrm(u) == nrm(v) : Bk.Term}) -> {nW(Ev.Eval.walk.app(b, r, u)) == nW(Ev.Eval.walk.app(b, s, v)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      h
    case False{}:
      some_same(u, v, e)

# two walks whose arguments are the same but for quantities
def near(+h: Bk.Term, +e: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +A: List<&2, Ev.Arg>, +A2: List<&2, Ev.Arg>, l: {nW(Ev.Eval.walk(h, e, A)) == nW(Ev.Eval.walk(h, nE(e), nX(A))) : Maybe<Maybe<Bk.Term>>}, m: {nW(Ev.Eval.walk(h, e2, A2)) == nW(Ev.Eval.walk(h, nE(e2), nX(A2))) : Maybe<Maybe<Bk.Term>>}, ee: {nE(e) == nE(e2) : List<&2, Bk.Term>}, ea: {nX(A) == nX(A2) : List<&2, Ev.Arg>}) -> {nW(Ev.Eval.walk(h, e, A)) == nW(Ev.Eval.walk(h, e2, A2)) : Maybe<Maybe<Bk.Term>>}:
  Equal.trans(Maybe<Maybe<Bk.Term>>, nW(Ev.Eval.walk(h, e, A)), nW(Ev.Eval.walk(h, nE(e2), nX(A2))), nW(Ev.Eval.walk(h, e2, A2)),
    (%ee : {nW(Ev.Eval.walk(h, e, A)) == nW(Ev.Eval.walk(h, _, nX(A2))) : Maybe<Maybe<Bk.Term>>}; %ea : {nW(Ev.Eval.walk(h, e, A)) == nW(Ev.Eval.walk(h, nE(e), _)) : Maybe<Maybe<Bk.Term>>}; l),
    Equal.sym(Maybe<Maybe<Bk.Term>>, nW(Ev.Eval.walk(h, e2, A2)), nW(Ev.Eval.walk(h, nE(e2), nX(A2))), m))

def fields_same(+r: Bk.Quan, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, Ev.Arg>) -> {nX(Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}) == nX(Con{Ev.Arg{Ev.Quan.fld(r, nq(q)), nrm(a)}, Con{Ev.Arg{nq(q), nrm(b)}, nX(rest)}}) : List<&2, Ev.Arg>}:
  %fld_nq(r, q) : {Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{nq(q), nrm(b)}, nX(rest)}} == Con{Ev.Arg{_, nrm(nrm(a))}, Con{Ev.Arg{nq(nq(q)), nrm(nrm(b))}, nX(nX(rest))}} : List<&2, Ev.Arg>}
  %nrm2(a) : {Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{nq(q), nrm(b)}, nX(rest)}} == Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), _}, Con{Ev.Arg{nq(nq(q)), nrm(nrm(b))}, nX(nX(rest))}} : List<&2, Ev.Arg>}
  %nq2(q) : {Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{nq(q), nrm(b)}, nX(rest)}} == Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{_, nrm(nrm(b))}, nX(nX(rest))}} : List<&2, Ev.Arg>}
  %nrm2(b) : {Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{nq(q), nrm(b)}, nX(rest)}} == Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{nq(q), _}, nX(nX(rest))}} : List<&2, Ev.Arg>}
  %nX2(rest) : {Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{nq(q), nrm(b)}, nX(rest)}} == Con{Ev.Arg{nq(Ev.Quan.fld(r, q)), nrm(a)}, Con{Ev.Arg{nq(q), nrm(b)}, _}} : List<&2, Ev.Arg>}
  {==}

def var_same(+q: Bk.Quan, +e: List<&2, Bk.Term>, +v: Nat, +ys: List<&2, Ev.Arg>) -> {nX(Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}) == nX(Con{Ev.Arg{q, Ev.Env.sub(nE(e), v)}, nX(ys)}) : List<&2, Ev.Arg>}:
  %nrm_sub(e, v) : {Con{Ev.Arg{nq(q), nrm(Ev.Env.sub(e, v))}, nX(ys)} == Con{Ev.Arg{nq(q), nrm(_)}, nX(nX(ys))} : List<&2, Ev.Arg>}
  %nrm2(Ev.Env.sub(e, v)) : {Con{Ev.Arg{nq(q), nrm(Ev.Env.sub(e, v))}, nX(ys)} == Con{Ev.Arg{nq(q), _}, nX(nX(ys))} : List<&2, Ev.Arg>}
  %nX2(ys) : {Con{Ev.Arg{nq(q), nrm(Ev.Env.sub(e, v))}, nX(ys)} == Con{Ev.Arg{nq(q), nrm(Ev.Env.sub(e, v))}, _} : List<&2, Ev.Arg>}
  {==}

# the walk of a case tree goes to the same leaf
def walk_same(b: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>) -> {nW(Ev.Eval.walk(b, e, xs)) == nW(Ev.Eval.walk(b, nE(e), nX(xs))) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case Bk.Term.Var{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Ref{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Ann{+z0, +z1}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Let{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Typ{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Min{+z0, +z1}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.All{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Lam{+z0, +z1}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          if_same(Ev.Quan.binds(z0, q, x), Ev.Quan.binds(z0, nq(q), nrm(x)), Ev.Eval.walk(z1, Con{x, e}, rest), Ev.Eval.walk(z1, Con{nrm(x), nE(e)}, nX(rest)), binds_same(z0, q, x), walk_same(z1, Con{x, e}, rest))
    case Bk.Term.App{+z0, +z1, +z2}:
      match z2:
        case Bk.Term.Var{+w0}:
          app_same(Ev.Term.takes(Ev.Term.head(z1)), Ev.Eval.walk(z1, e, Con{Ev.Arg{z0, Ev.Env.sub(e, w0)}, xs}), Ev.Eval.walk(z1, nE(e), Con{Ev.Arg{z0, Ev.Env.sub(nE(e), w0)}, nX(xs)}), Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), near(z1, e, nE(e), Con{Ev.Arg{z0, Ev.Env.sub(e, w0)}, xs}, Con{Ev.Arg{z0, Ev.Env.sub(nE(e), w0)}, nX(xs)}, walk_same(z1, e, Con{Ev.Arg{z0, Ev.Env.sub(e, w0)}, xs}), walk_same(z1, nE(e), Con{Ev.Arg{z0, Ev.Env.sub(nE(e), w0)}, nX(xs)}), nE2(e), var_same(z0, e, w0, xs)), leaf_same(b, e, xs))
        case Bk.Term.Ref{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Ann{+w0, +w1}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Let{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Typ{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Min{+w0, +w1}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.All{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Lam{+w0, +w1}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.App{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Sig{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Tup{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Prj{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Enu{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Lab{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Mat{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Efq{}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Eql{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Rfl{}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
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
              if_same(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.walk(z0, e, Con{Ev.Arg{Ev.Quan.fld(w0, q), w1}, Con{Ev.Arg{q, w2}, rest}}), Ev.Eval.walk(z0, nE(e), Con{Ev.Arg{Ev.Quan.fld(w0, nq(q)), nrm(w1)}, Con{Ev.Arg{nq(q), nrm(w2)}, nX(rest)}}), live_nq(q), near(z0, e, nE(e), Con{Ev.Arg{Ev.Quan.fld(w0, q), w1}, Con{Ev.Arg{q, w2}, rest}}, Con{Ev.Arg{Ev.Quan.fld(w0, nq(q)), nrm(w1)}, Con{Ev.Arg{nq(q), nrm(w2)}, nX(rest)}}, walk_same(z0, e, Con{Ev.Arg{Ev.Quan.fld(w0, q), w1}, Con{Ev.Arg{q, w2}, rest}}), walk_same(z0, nE(e), Con{Ev.Arg{Ev.Quan.fld(w0, nq(q)), nrm(w1)}, Con{Ev.Arg{nq(q), nrm(w2)}, nX(rest)}}), nE2(e), fields_same(w0, q, w1, w2, rest)))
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
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Lab{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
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
              if_same(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.walk.pick(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, xs)), Ev.Eval.walk.pick(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, nE(e), nX(rest)), Ev.Eval.walk(z2, nE(e), Con{Ev.Arg{nq(q), x}, nX(rest)})), live_nq(q), pick_same(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, xs), Ev.Eval.walk(z1, nE(e), nX(rest)), Ev.Eval.walk(z2, nE(e), Con{Ev.Arg{nq(q), x}, nX(rest)}), walk_same(z1, e, rest), walk_same(z2, e, xs)))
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
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Rfl{}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(b, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(b, nE(e), 0n)), leaf_same(b, e, xs))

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

def call_def(m: Maybe<Bk.Def>, +xs: List<&2, Ev.Arg>) -> {nW(Ev.Eval.callWalk.def(m, xs)) == nW(Ev.Eval.callWalk.def(m, nX(xs))) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, +v, _}}:
      walk_same(v, Nil{}, xs)

def call_head(h: Bk.Term, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>) -> {nW(Ev.Eval.callWalk.head(ds, h, xs)) == nW(Ev.Eval.callWalk.head(ds, nrm(h), nX(xs))) : Maybe<Maybe<Bk.Term>>}:
  match h:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{+z0}:
      call_def(Ev.Book.get(ds, z0), xs)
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
  %head_nrm(t) : {nW(Ev.Eval.callWalk(ds, t)) == nW(Ev.Eval.callWalk.head(ds, _, Ev.Term.args(nrm(t), Nil{}))) : Maybe<Maybe<Bk.Term>>}
  %args_nrm(t, Nil{}) : {nW(Ev.Eval.callWalk(ds, t)) == nW(Ev.Eval.callWalk.head(ds, nrm(Ev.Term.head(t)), _)) : Maybe<Maybe<Bk.Term>>}
  call_head(Ev.Term.head(t), ds, Ev.Term.args(t, Nil{}))

def waits_nw(r: Maybe<Maybe<Bk.Term>>) -> {Ev.Eval.waits(nW(r)) == Ev.Eval.waits(r) : Bool}:
  match r:
    case None{}:
      {==}
    case Some{None{}}:
      {==}
    case Some{Some{_}}:
      {==}

def waits_same(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> {Ev.Eval.waits(Ev.Eval.callWalk(ds, t)) == Ev.Eval.waits(Ev.Eval.callWalk(ds, nrm(t))) : Bool}:
  %waits_nw(Ev.Eval.callWalk(ds, t)) : {_ == Ev.Eval.waits(Ev.Eval.callWalk(ds, nrm(t))) : Bool}
  %waits_nw(Ev.Eval.callWalk(ds, nrm(t))) : {Ev.Eval.waits(nW(Ev.Eval.callWalk(ds, t))) == _ : Bool}
  Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, r => Ev.Eval.waits(r), nW(Ev.Eval.callWalk(ds, t)), nW(Ev.Eval.callWalk(ds, nrm(t))), call_walk(ds, t))

# Values
# ------

def vals_app(b: Bool, -a: Bool, -c: Bool, -r: Maybe<Maybe<Bk.Term>>, -s: Maybe<Maybe<Bk.Term>>, e: {a == c : Bool}, f: {Ev.Eval.waits(r) == Ev.Eval.waits(s) : Bool}) -> {Ev.Eval.vals.app(b, a, r) == Ev.Eval.vals.app(b, c, s) : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      and_eq(a, c, Ev.Eval.waits(r), Ev.Eval.waits(s), e, f)

# t is a value as nrm(t) is
def vals_same(t: Bk.Term, +ds: List<&2, Bk.Def>, b: Bool) -> {Ev.Eval.vals(ds, t, b) == Ev.Eval.vals(ds, nrm(t), b) : Bool}:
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
      vals_app(b, Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), Bool.and(Ev.Eval.vals(ds, nrm(z1), True{}), Bool.or(Bool.not(Ev.Quan.live(nq(z0))), Ev.Eval.vals(ds, nrm(z2), False{}))), Ev.Eval.callWalk(ds, t), Ev.Eval.callWalk(ds, nrm(t)), and_eq(Ev.Eval.vals(ds, z1, True{}), Ev.Eval.vals(ds, nrm(z1), True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{})), Bool.or(Bool.not(Ev.Quan.live(nq(z0))), Ev.Eval.vals(ds, nrm(z2), False{})), vals_same(z1, ds, True{}), or_eq(Ev.Quan.live(z0), Ev.Quan.live(nq(z0)), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.vals(ds, nrm(z2), False{}), live_nq(z0), vals_same(z2, ds, False{}))), waits_same(ds, t))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      match b:
        case True{}:
          {==}
        case False{}:
          and_eq(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, b)), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, nrm(z1), b)), Ev.Eval.vals(ds, z2, b), Ev.Eval.vals(ds, nrm(z2), b), or_eq(Ev.Quan.live(z0), Ev.Quan.live(z0), Ev.Eval.vals(ds, z1, b), Ev.Eval.vals(ds, nrm(z1), b), {==}, vals_same(z1, ds, b)), vals_same(z2, ds, b))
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
    case True{} Some{None{}}:
      {==}
    case True{} Some{Some{_}}:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{None{}}:
      {==}
    case False{} Some{Some{_}}:
      {==}

def call_same(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> {nM(Ev.Eval.call(ds, t)) == nM(Ev.Eval.call(ds, nrm(t))) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.call(ds, t)), Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), nW(Ev.Eval.callWalk(ds, t))), call_if(Ev.Eval.vals(ds, t, True{}), Ev.Eval.callWalk(ds, t))) : {_ == nM(Ev.Eval.call(ds, nrm(t))) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.call(ds, nrm(t))), Ev.Eval.call.if(Ev.Eval.vals(ds, nrm(t), True{}), nW(Ev.Eval.callWalk(ds, nrm(t)))), call_if(Ev.Eval.vals(ds, nrm(t), True{}), Ev.Eval.callWalk(ds, nrm(t)))) : {Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), nW(Ev.Eval.callWalk(ds, t))) == _ : Maybe<Bk.Term>}
  %vals_same(t, ds, True{}) : {Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), nW(Ev.Eval.callWalk(ds, t))) == Ev.Eval.call.if(_, nW(Ev.Eval.callWalk(ds, nrm(t)))) : Maybe<Bk.Term>}
  %call_walk(ds, t) : {Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), nW(Ev.Eval.callWalk(ds, t))) == Ev.Eval.call.if(Ev.Eval.vals(ds, t, True{}), _) : Maybe<Bk.Term>}
  {==}

def redex_if.at(b: Bool, -u: Bk.Term, -v: Bk.Term, h: {nrm(u) == nrm(v) : Bk.Term}) -> {nM(Ev.Eval.redex.if(b, u)) == nM(Ev.Eval.redex.if(b, v)) : Maybe<Bk.Term>}:
  match b:
    case True{}:
      %h : {Some{nrm(u)} == Some{_} : Maybe<Bk.Term>}
      {==}
    case False{}:
      {==}

def redex_if(+b: Bool, -c: Bool, -u: Bk.Term, -v: Bk.Term, e: {b == c : Bool}, h: {nrm(u) == nrm(v) : Bk.Term}) -> {nM(Ev.Eval.redex.if(b, u)) == nM(Ev.Eval.redex.if(c, v)) : Maybe<Bk.Term>}:
  %e : {nM(Ev.Eval.redex.if(b, u)) == nM(Ev.Eval.redex.if(_, v)) : Maybe<Bk.Term>}
  redex_if.at(b, u, v, h)

def split_same(+q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +a: Bk.Term, +b: Bk.Term) -> {nrm(Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}) == nrm(Bk.Term.App{nq(q), Bk.Term.App{Ev.Quan.fld(r, nq(q)), nrm(h), nrm(a)}, nrm(b)}) : Bk.Term}:
  %nq2(q) : {Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), nrm(h), nrm(a)}, nrm(b)} == Bk.Term.App{_, Bk.Term.App{nq(Ev.Quan.fld(r, nq(q))), nrm(nrm(h)), nrm(nrm(a))}, nrm(nrm(b))} : Bk.Term}
  %fld_nq(r, q) : {Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), nrm(h), nrm(a)}, nrm(b)} == Bk.Term.App{nq(q), Bk.Term.App{_, nrm(nrm(h)), nrm(nrm(a))}, nrm(nrm(b))} : Bk.Term}
  %nrm2(h) : {Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), nrm(h), nrm(a)}, nrm(b)} == Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), _, nrm(nrm(a))}, nrm(nrm(b))} : Bk.Term}
  %nrm2(a) : {Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), nrm(h), nrm(a)}, nrm(b)} == Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), nrm(h), _}, nrm(nrm(b))} : Bk.Term}
  %nrm2(b) : {Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), nrm(h), nrm(a)}, nrm(b)} == Bk.Term.App{nq(q), Bk.Term.App{nq(Ev.Quan.fld(r, q)), nrm(h), nrm(a)}, _} : Bk.Term}
  {==}

def pick_nrm(b: Bool, +h: Bk.Term, +q: Bk.Quan, +m: Bk.Term, +j: List<&2, Word(8n)>) -> {nrm(Ev.Eval.redex.pick(b, h, Bk.Term.App{q, m, Bk.Term.Lab{j}})) == nrm(Ev.Eval.redex.pick(b, nrm(h), Bk.Term.App{nq(q), nrm(m), Bk.Term.Lab{j}})) : Bk.Term}:
  match b:
    case True{}:
      nrm2(h)
    case False{}:
      %nq2(q) : {Bk.Term.App{nq(q), nrm(m), Bk.Term.Lab{j}} == Bk.Term.App{_, nrm(nrm(m)), Bk.Term.Lab{j}} : Bk.Term}
      %nrm2(m) : {Bk.Term.App{nq(q), nrm(m), Bk.Term.Lab{j}} == Bk.Term.App{nq(q), _, Bk.Term.Lab{j}} : Bk.Term}
      {==}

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
      redex_if(Ev.Quan.binds(z0, q, x), Ev.Quan.binds(z0, nq(q), nrm(x)), Ev.Term.inst(z1, x), Ev.Term.inst(nrm(z1), nrm(x)), binds_same(z0, q, x), inst_same(z1, x))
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
          redex_if(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(w0, q), z0, w1}, w2}, Bk.Term.App{nq(q), Bk.Term.App{Ev.Quan.fld(w0, nq(q)), nrm(z0), nrm(w1)}, nrm(w2)}, live_nq(q), split_same(q, w0, z0, w1, w2))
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
          redex_if(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.redex.pick(Sd.Name.is_eq(w0, z0), z1, Bk.Term.App{q, z2, x}), Ev.Eval.redex.pick(Sd.Name.is_eq(w0, z0), nrm(z1), Bk.Term.App{nq(q), nrm(z2), x}), live_nq(q), pick_nrm(Sd.Name.is_eq(w0, z0), z1, q, z2, w0))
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

def push_cast(e: Bk.Term, -f: Bk.Term) -> {nM(Ev.Eval.step.cast(e, f)) == Ev.Eval.step.cast(nrm(e), nrm(f)) : Maybe<Bk.Term>}:
  match e:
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

def push_rwt(+e: Bk.Term, -P: Bk.Term, -f: Bk.Term, se: Maybe<Bk.Term>, ve: Bool) -> {nM(Ev.Eval.step.rwt(e, P, f, se, ve)) == Ev.Eval.step.rwt(nrm(e), nrm(P), nrm(f), nM(se), ve) : Maybe<Bk.Term>}:
  match se ve:
    case Some{_} _:
      {==}
    case None{} True{}:
      push_cast(e, f)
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

def meet_same(a: Bk.Term, b: Bk.Term) -> {nM(Ev.Eval.meet(a, b)) == nM(Ev.Eval.meet(nrm(a), nrm(b))) : Maybe<Bk.Term>}:
  match a:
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
    case Bk.Term.Lab{_}:
      match b:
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
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.let(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1))), Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)), push_let(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1))) : {_ == nM(Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.fits(z0, nrm(z1)))) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.fits(z0, nrm(z1)))), Ev.Eval.step.let(z0, nrm(nrm(z1)), nrm(nrm(z2)), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.fits(z0, nrm(z1))), push_let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.fits(z0, nrm(z1)))) : {Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == _ : Maybe<Bk.Term>}
      %nrm2(z1) : {Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == Ev.Eval.step.let(z0, _, nrm(nrm(z2)), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.fits(z0, nrm(z1))) : Maybe<Bk.Term>}
      %nrm2(z2) : {Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == Ev.Eval.step.let(z0, nrm(z1), _, Ev.Quan.live(z0), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.fits(z0, nrm(z1))) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), _, Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.fits(z0, nrm(z1))) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), _, Ev.Quan.fits(z0, nrm(z1))) : Maybe<Bk.Term>}
      %fits_same(z0, z1) : {Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.fits(z0, z1)) == Ev.Eval.step.let(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.meet(z0, z1))), Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))), push_min(z0, z1, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.meet(z0, z1))) : {_ == nM(Ev.Eval.step.min(nrm(z0), nrm(z1), Ev.Eval.step(ds, nrm(z0)), Ev.Eval.vals(ds, nrm(z0), False{}), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Eval.meet(nrm(z0), nrm(z1)))) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.min(nrm(z0), nrm(z1), Ev.Eval.step(ds, nrm(z0)), Ev.Eval.vals(ds, nrm(z0), False{}), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Eval.meet(nrm(z0), nrm(z1)))), Ev.Eval.step.min(nrm(nrm(z0)), nrm(nrm(z1)), nM(Ev.Eval.step(ds, nrm(z0))), Ev.Eval.vals(ds, nrm(z0), False{}), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.meet(nrm(z0), nrm(z1)))), push_min(nrm(z0), nrm(z1), Ev.Eval.step(ds, nrm(z0)), Ev.Eval.vals(ds, nrm(z0), False{}), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Eval.meet(nrm(z0), nrm(z1)))) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == _ : Maybe<Bk.Term>}
      %nrm2(z0) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == Ev.Eval.step.min(_, nrm(nrm(z1)), nM(Ev.Eval.step(ds, nrm(z0))), Ev.Eval.vals(ds, nrm(z0), False{}), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.meet(nrm(z0), nrm(z1)))) : Maybe<Bk.Term>}
      %nrm2(z1) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == Ev.Eval.step.min(nrm(z0), _, nM(Ev.Eval.step(ds, nrm(z0))), Ev.Eval.vals(ds, nrm(z0), False{}), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.meet(nrm(z0), nrm(z1)))) : Maybe<Bk.Term>}
      %step_same(z0, ds) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == Ev.Eval.step.min(nrm(z0), nrm(z1), _, Ev.Eval.vals(ds, nrm(z0), False{}), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.meet(nrm(z0), nrm(z1)))) : Maybe<Bk.Term>}
      %vals_same(z0, ds, False{}) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), _, nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.meet(nrm(z0), nrm(z1)))) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), _, Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.meet(nrm(z0), nrm(z1)))) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), _, nM(Ev.Eval.meet(nrm(z0), nrm(z1)))) : Maybe<Bk.Term>}
      %meet_same(z0, z1) : {Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.meet(z0, z1))) == Ev.Eval.step.min(nrm(z0), nrm(z1), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{}), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2))), Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))), push_app(z0, z1, z2, Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), Ev.Eval.step(ds, z2), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.redex(ds, z0, z1, z2))) : {_ == nM(Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), Ev.Eval.step(ds, nrm(z2)), Ev.Eval.vals(ds, nrm(z2), False{}), Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), Ev.Eval.step(ds, nrm(z2)), Ev.Eval.vals(ds, nrm(z2), False{}), Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))), Ev.Eval.step.app(nq(nq(z0)), nrm(nrm(z1)), nrm(nrm(z2)), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), nM(Ev.Eval.step(ds, nrm(z2))), Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))), push_app(nq(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), Ev.Eval.step(ds, nrm(z2)), Ev.Eval.vals(ds, nrm(z2), False{}), Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == _ : Maybe<Bk.Term>}
      %nq2(z0) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(_, nrm(nrm(z1)), nrm(nrm(z2)), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), nM(Ev.Eval.step(ds, nrm(z2))), Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %nrm2(z1) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), _, nrm(nrm(z2)), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), nM(Ev.Eval.step(ds, nrm(z2))), Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %nrm2(z2) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), nrm(z1), _, nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), nM(Ev.Eval.step(ds, nrm(z2))), Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), _, Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Quan.live(nq(z0)), nM(Ev.Eval.step(ds, nrm(z2))), Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), _, Ev.Quan.live(nq(z0)), nM(Ev.Eval.step(ds, nrm(z2))), Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %live_nq(z0) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), _, nM(Ev.Eval.step(ds, nrm(z2))), Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %step_same(z2, ds) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), _, Ev.Eval.vals(ds, nrm(z2), False{}), nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %vals_same(z2, ds, False{}) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), _, nM(Ev.Eval.redex(ds, nq(z0), nrm(z1), nrm(z2)))) : Maybe<Bk.Term>}
      %redex_same(ds, z0, z1, z2) : {Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), nM(Ev.Eval.redex(ds, z0, z1, z2))) == Ev.Eval.step.app(nq(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z2)), Ev.Eval.vals(ds, z2, False{}), _) : Maybe<Bk.Term>}
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.tup(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.step(ds, z2))), Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2))), push_tup(z0, z1, z2, Ev.Quan.live(z0), Ev.Eval.step(ds, z1), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.step(ds, z2))) : {_ == nM(Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Eval.step(ds, nrm(z2)))) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Eval.step(ds, nrm(z2)))), Ev.Eval.step.tup(z0, nrm(nrm(z1)), nrm(nrm(z2)), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.step(ds, nrm(z2)))), push_tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), Ev.Eval.step(ds, nrm(z1)), Ev.Eval.vals(ds, nrm(z1), False{}), Ev.Eval.step(ds, nrm(z2)))) : {Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2))) == _ : Maybe<Bk.Term>}
      %nrm2(z1) : {Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2))) == Ev.Eval.step.tup(z0, _, nrm(nrm(z2)), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.step(ds, nrm(z2)))) : Maybe<Bk.Term>}
      %nrm2(z2) : {Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2))) == Ev.Eval.step.tup(z0, nrm(z1), _, Ev.Quan.live(z0), nM(Ev.Eval.step(ds, nrm(z1))), Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.step(ds, nrm(z2)))) : Maybe<Bk.Term>}
      %step_same(z1, ds) : {Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2))) == Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), _, Ev.Eval.vals(ds, nrm(z1), False{}), nM(Ev.Eval.step(ds, nrm(z2)))) : Maybe<Bk.Term>}
      %vals_same(z1, ds, False{}) : {Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2))) == Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), _, nM(Ev.Eval.step(ds, nrm(z2)))) : Maybe<Bk.Term>}
      %step_same(z2, ds) : {Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), nM(Ev.Eval.step(ds, z2))) == Ev.Eval.step.tup(z0, nrm(z1), nrm(z2), Ev.Quan.live(z0), nM(Ev.Eval.step(ds, z1)), Ev.Eval.vals(ds, z1, False{}), _) : Maybe<Bk.Term>}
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
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.rwt(z0, z1, z2, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}))), Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{})), push_rwt(z0, z1, z2, Ev.Eval.step(ds, z0), Ev.Eval.vals(ds, z0, False{}))) : {_ == nM(Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z0)), Ev.Eval.vals(ds, nrm(z0), False{}))) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z0)), Ev.Eval.vals(ds, nrm(z0), False{}))), Ev.Eval.step.rwt(nrm(nrm(z0)), nrm(nrm(z1)), nrm(nrm(z2)), nM(Ev.Eval.step(ds, nrm(z0))), Ev.Eval.vals(ds, nrm(z0), False{})), push_rwt(nrm(z0), nrm(z1), nrm(z2), Ev.Eval.step(ds, nrm(z0)), Ev.Eval.vals(ds, nrm(z0), False{}))) : {Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{})) == _ : Maybe<Bk.Term>}
      %nrm2(z0) : {Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{})) == Ev.Eval.step.rwt(_, nrm(nrm(z1)), nrm(nrm(z2)), nM(Ev.Eval.step(ds, nrm(z0))), Ev.Eval.vals(ds, nrm(z0), False{})) : Maybe<Bk.Term>}
      %nrm2(z1) : {Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{})) == Ev.Eval.step.rwt(nrm(z0), _, nrm(nrm(z2)), nM(Ev.Eval.step(ds, nrm(z0))), Ev.Eval.vals(ds, nrm(z0), False{})) : Maybe<Bk.Term>}
      %nrm2(z2) : {Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{})) == Ev.Eval.step.rwt(nrm(z0), nrm(z1), _, nM(Ev.Eval.step(ds, nrm(z0))), Ev.Eval.vals(ds, nrm(z0), False{})) : Maybe<Bk.Term>}
      %step_same(z0, ds) : {Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{})) == Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), _, Ev.Eval.vals(ds, nrm(z0), False{})) : Maybe<Bk.Term>}
      %vals_same(z0, ds, False{}) : {Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), Ev.Eval.vals(ds, z0, False{})) == Ev.Eval.step.rwt(nrm(z0), nrm(z1), nrm(z2), nM(Ev.Eval.step(ds, z0)), _) : Maybe<Bk.Term>}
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
          %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.run(m, ds, Ev.Eval.step(ds, t))), nM(Ev.Eval.run(m, ds, nM(Ev.Eval.step(ds, t)))), run_same(m, ds, Ev.Eval.step(ds, t))) : {_ == nM(Ev.Eval.run(m, ds, Ev.Eval.step(ds, nrm(t)))) : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.run(m, ds, Ev.Eval.step(ds, nrm(t)))), nM(Ev.Eval.run(m, ds, nM(Ev.Eval.step(ds, nrm(t))))), run_same(m, ds, Ev.Eval.step(ds, nrm(t)))) : {nM(Ev.Eval.run(m, ds, nM(Ev.Eval.step(ds, t)))) == _ : Maybe<Bk.Term>}
          %step_same(t, ds) : {nM(Ev.Eval.run(m, ds, nM(Ev.Eval.step(ds, t)))) == nM(Ev.Eval.run(m, ds, _)) : Maybe<Bk.Term>}
          {==}

def steps_same(+n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, e: {nrm(t) == nrm(u) : Bk.Term}) -> {nM(Ev.Eval.steps(n, ds, t)) == nM(Ev.Eval.steps(n, ds, u)) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.steps(n, ds, t)), nM(Ev.Eval.run(n, ds, Some{nrm(t)})), run_same(n, ds, Some{t})) : {_ == nM(Ev.Eval.steps(n, ds, u)) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, nM(Ev.Eval.steps(n, ds, u)), nM(Ev.Eval.run(n, ds, Some{nrm(u)})), run_same(n, ds, Some{u})) : {nM(Ev.Eval.run(n, ds, Some{nrm(t)})) == _ : Maybe<Bk.Term>}
  %e : {nM(Ev.Eval.run(n, ds, Some{nrm(t)})) == nM(Ev.Eval.run(n, ds, Some{_})) : Maybe<Bk.Term>}
  {==}

# Bytes and requests
# ------------------

def word_same(n: Nat, t: Bk.Term) -> {Pg.Program.unword(n, t) == Pg.Program.unword(n, nrm(t)) : Maybe<&2, Word(n)>}:
  match n:
    case 0n:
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
        case Bk.Term.Tup{+q11, +a11, +b11}:
          match q11:
            case Bk.Quan.Q0{}:
              {==}
            case Bk.Quan.Q1{}:
              match a11:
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
                case Bk.Term.Lab{_}:
                  match b11:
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
            case Bk.Quan.Q2{}:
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
    case 1n++p:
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
        case Bk.Term.Tup{+q11, +a11, +b11}:
          match q11:
            case Bk.Quan.Q0{}:
              {==}
            case Bk.Quan.Q1{}:
              match a11:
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
                case Bk.Term.Lab{+k25}:
                  match b11:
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
                    case Bk.Term.Tup{+q36, +a36, +b36}:
                      match q36:
                        case Bk.Quan.Q0{}:
                          {==}
                        case Bk.Quan.Q1{}:
                          match a36:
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
                            case Bk.Term.Tup{+q47, +a47, +b47}:
                              match q47:
                                case Bk.Quan.Q0{}:
                                  {==}
                                case Bk.Quan.Q1{}:
                                  match a47:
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
                                    case Bk.Term.Lab{+k61}:
                                      match b47:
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
                                        case Bk.Term.Lab{+k75}:
                                          match b36:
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
                                            case Bk.Term.Tup{+q86, +a86, +b86}:
                                              match q86:
                                                case Bk.Quan.Q0{}:
                                                  {==}
                                                case Bk.Quan.Q1{}:
                                                  match b86:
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
                                                    case Bk.Term.Lab{+k100}:
                                                      %word_same(p, a86) : {Pg.Program.unword.con(p, Sd.Name.is_eq(k25, Pg.Program.name.wcon()) && Sd.Name.is_eq(k75, Pg.Program.name.unit()) && Sd.Name.is_eq(k100, Pg.Program.name.unit()), Pg.Program.unbit(k61), Pg.Program.unword(p, a86)) == Pg.Program.unword.con(p, Sd.Name.is_eq(k25, Pg.Program.name.wcon()) && Sd.Name.is_eq(k75, Pg.Program.name.unit()) && Sd.Name.is_eq(k100, Pg.Program.name.unit()), Pg.Program.unbit(k61), _) : Maybe<&2, Word(1n+p)>}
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
                                                case Bk.Quan.Q2{}:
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
                                case Bk.Quan.Q2{}:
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
                        case Bk.Quan.Q2{}:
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
            case Bk.Quan.Q2{}:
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

def bytes_same(t: Bk.Term) -> {Pg.Program.unbytes(t) == Pg.Program.unbytes(nrm(t)) : Maybe<&2, List<&2, Word(8n)>>}:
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
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q1{}:
          match a11:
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
            case Bk.Term.Lab{+k25}:
              match b11:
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
                case Bk.Term.Tup{+q36, +a36, +b36}:
                  match q36:
                    case Bk.Quan.Q0{}:
                      {==}
                    case Bk.Quan.Q1{}:
                      match b36:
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
                        case Bk.Term.Tup{+q47, +a47, +b47}:
                          match q47:
                            case Bk.Quan.Q0{}:
                              {==}
                            case Bk.Quan.Q1{}:
                              match b47:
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
                                case Bk.Term.Lab{+k61}:
                                  %word_same(8n, a36) : {Pg.Program.unbytes.con(Sd.Name.is_eq(k25, Pg.Program.name.con()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unword(8n, a36), Pg.Program.unbytes(a47)) == Pg.Program.unbytes.con(Sd.Name.is_eq(k25, Pg.Program.name.con()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), _, Pg.Program.unbytes(nrm(a47))) : Maybe<&2, List<&2, Word(8n)>>}
                                  %bytes_same(a47) : {Pg.Program.unbytes.con(Sd.Name.is_eq(k25, Pg.Program.name.con()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unword(8n, a36), Pg.Program.unbytes(a47)) == Pg.Program.unbytes.con(Sd.Name.is_eq(k25, Pg.Program.name.con()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unword(8n, a36), _) : Maybe<&2, List<&2, Word(8n)>>}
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
                            case Bk.Quan.Q2{}:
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
                    case Bk.Quan.Q2{}:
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
        case Bk.Quan.Q2{}:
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

def nS(s: Maybe<&2, Ss.Session.Step>) -> Maybe<&2, Ss.Session.Step>:
  match s:
    case None{}:
      s
    case Some{Ss.Session.Step.halt{_}}:
      s
    case Some{Ss.Session.Step.do{x, k}}:
      Some{Ss.Session.Step.do{x, nrm(k)}}

def do_same(ok: Bool, m: Maybe<&2, List<&2, Word(8n)>>, +k: Bk.Term) -> {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.do(ok, m, k))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.do(ok, m, nrm(k)))) : Maybe<&2, Ss.Session.Step>}:
  match ok m:
    case True{} Some{+x}:
      %nrm2(k) : {Some{Ss.Session.Step.do{x, nrm(k)}} == Some{Ss.Session.Step.do{x, _}} : Maybe<&2, Ss.Session.Step>}
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def ask_same(t: Bk.Term) -> {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(t))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(nrm(t)))) : Maybe<&2, Ss.Session.Step>}:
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
    case Bk.Term.Tup{+q11, +a11, +b11}:
      match q11:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q1{}:
          match a11:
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
            case Bk.Term.Lab{+k25}:
              match b11:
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
                case Bk.Term.Tup{+q36, +a36, +b36}:
                  match q36:
                    case Bk.Quan.Q0{}:
                      {==}
                    case Bk.Quan.Q1{}:
                      match b36:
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
                        case Bk.Term.Tup{+q47, +a47, +b47}:
                          match q47:
                            case Bk.Quan.Q0{}:
                              {==}
                            case Bk.Quan.Q1{}:
                              match b47:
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
                                case Bk.Term.Lab{+k61}:
                                  %bytes_same(a36) : {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.do(Sd.Name.is_eq(k25, Ss.Session.name.do()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unbytes(a36), a47))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.do(Sd.Name.is_eq(k25, Ss.Session.name.do()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), _, nrm(a47)))) : Maybe<&2, Ss.Session.Step>}
                                  do_same(Sd.Name.is_eq(k25, Ss.Session.name.do()) && Sd.Name.is_eq(k61, Pg.Program.name.unit()), Pg.Program.unbytes(a36), a47)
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
                            case Bk.Quan.Q2{}:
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
                    case Bk.Quan.Q2{}:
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
        case Bk.Quan.Q2{}:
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

def or_same(m: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term) -> {nS(Ss.Session.unstep.or_do(m, t)) == nS(Ss.Session.unstep.or_do(m, nrm(t))) : Maybe<&2, Ss.Session.Step>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      ask_same(t)

def unstep_same(+t: Bk.Term) -> {nS(Ss.Session.unstep(t)) == nS(Ss.Session.unstep(nrm(t))) : Maybe<&2, Ss.Session.Step>}:
  %bytes_same(t) : {nS(Ss.Session.unstep(t)) == nS(Ss.Session.unstep.or_do(_, nrm(t))) : Maybe<&2, Ss.Session.Step>}
  or_same(Pg.Program.unbytes(t), t)

def stop_if(b: Bool, +t: Bk.Term) -> {nS(Ss.Session.step_of.if(b, t)) == nS(Ss.Session.step_of.if(b, nrm(t))) : Maybe<&2, Ss.Session.Step>}:
  match b:
    case True{}:
      unstep_same(t)
    case False{}:
      {==}

def stop_same(+ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) -> {nS(Ss.Session.step_of(ds, r)) == nS(Ss.Session.step_of(ds, nM(r))) : Maybe<&2, Ss.Session.Step>}:
  match r:
    case None{}:
      {==}
    case Some{+t}:
      %vals_same(t, ds, False{}) : {nS(Ss.Session.step_of.if(Ev.Eval.vals(ds, t, False{}), t)) == nS(Ss.Session.step_of.if(_, nrm(t))) : Maybe<&2, Ss.Session.Step>}
      stop_if(Ev.Eval.vals(ds, t, False{}), t)

def stops_same(+n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, e: {nrm(t) == nrm(u) : Bk.Term}) -> {nS(Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t))) == nS(Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, u))) : Maybe<&2, Ss.Session.Step>}:
  %Equal.sym(Maybe<&2, Ss.Session.Step>, nS(Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t))), nS(Ss.Session.step_of(ds, nM(Ev.Eval.steps(n, ds, t)))), stop_same(ds, Ev.Eval.steps(n, ds, t))) : {_ == nS(Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, u))) : Maybe<&2, Ss.Session.Step>}
  %Equal.sym(Maybe<&2, Ss.Session.Step>, nS(Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, u))), nS(Ss.Session.step_of(ds, nM(Ev.Eval.steps(n, ds, u)))), stop_same(ds, Ev.Eval.steps(n, ds, u))) : {nS(Ss.Session.step_of(ds, nM(Ev.Eval.steps(n, ds, t)))) == _ : Maybe<&2, Ss.Session.Step>}
  %steps_same(n, ds, t, u, e) : {nS(Ss.Session.step_of(ds, nM(Ev.Eval.steps(n, ds, t)))) == nS(Ss.Session.step_of(ds, _)) : Maybe<&2, Ss.Session.Step>}
  {==}

# Programs and sessions
# ---------------------

def bytes_if(b: Bool, +t: Bk.Term) -> {Pg.Program.result.if(b, t) == Pg.Program.result.if(b, nrm(t)) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      bytes_same(t)
    case False{}:
      {==}

def result_same(+ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) -> {Pg.Program.result(ds, r) == Pg.Program.result(ds, nM(r)) : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case None{}:
      {==}
    case Some{+t}:
      %vals_same(t, ds, False{}) : {Pg.Program.result.if(Ev.Eval.vals(ds, t, False{}), t) == Pg.Program.result.if(_, nrm(t)) : Maybe<&2, List<&2, Word(8n)>>}
      bytes_if(Ev.Eval.vals(ds, t, False{}), t)

# both terms give the same bytes
def results(+n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, e: {nrm(t) == nrm(u) : Bk.Term}) -> {Pg.Program.result(ds, Ev.Eval.steps(n, ds, t)) == Pg.Program.result(ds, Ev.Eval.steps(n, ds, u)) : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Ev.Eval.steps(n, ds, t)), Pg.Program.result(ds, nM(Ev.Eval.steps(n, ds, t))), result_same(ds, Ev.Eval.steps(n, ds, t))) : {_ == Pg.Program.result(ds, Ev.Eval.steps(n, ds, u)) : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Ev.Eval.steps(n, ds, u)), Pg.Program.result(ds, nM(Ev.Eval.steps(n, ds, u))), result_same(ds, Ev.Eval.steps(n, ds, u))) : {Pg.Program.result(ds, nM(Ev.Eval.steps(n, ds, t))) == _ : Maybe<&2, List<&2, Word(8n)>>}
  %steps_same(n, ds, t, u, e) : {Pg.Program.result(ds, nM(Ev.Eval.steps(n, ds, t))) == Pg.Program.result(ds, _) : Maybe<&2, List<&2, Word(8n)>>}
  {==}

def turn_two(-ds: List<&2, Bk.Def>, -as: List<&2, List<&2, Word(8n)>>, -ns: List<&2, Nat>, -a: Maybe<&2, Ss.Session.Step>, -b: Maybe<&2, Ss.Session.Step>, e: {nS(a) == nS(b) : Maybe<&2, Ss.Session.Step>}, ha: {Ss.Session.gives.turn(ds, as, a, ns) == Ss.Session.gives.turn(ds, as, nS(a), ns) : Maybe<&2, Ss.Session.Trace>}, hb: {Ss.Session.gives.turn(ds, as, b, ns) == Ss.Session.gives.turn(ds, as, nS(b), ns) : Maybe<&2, Ss.Session.Trace>}) -> {Ss.Session.gives.turn(ds, as, a, ns) == Ss.Session.gives.turn(ds, as, b, ns) : Maybe<&2, Ss.Session.Trace>}:
  %Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(ds, as, a, ns), Ss.Session.gives.turn(ds, as, nS(a), ns), ha) : {_ == Ss.Session.gives.turn(ds, as, b, ns) : Maybe<&2, Ss.Session.Trace>}
  %Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.turn(ds, as, b, ns), Ss.Session.gives.turn(ds, as, nS(b), ns), hb) : {Ss.Session.gives.turn(ds, as, nS(a), ns) == _ : Maybe<&2, Ss.Session.Trace>}
  %e : {Ss.Session.gives.turn(ds, as, nS(a), ns) == Ss.Session.gives.turn(ds, as, _, ns) : Maybe<&2, Ss.Session.Trace>}
  {==}

def resume_nrm(+k: Bk.Term, +r: List<&2, Word(8n)>) -> {nrm(Ss.Session.resume(k, r)) == nrm(Ss.Session.resume(nrm(k), r)) : Bk.Term}:
  %nrm2(k) : {nrm(Ss.Session.resume(k, r)) == Bk.Term.App{Bk.Quan.Q1{}, _, nrm(Pg.Program.bytes(r))} : Bk.Term}
  {==}

def turn_same(as: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, s: Maybe<&2, Ss.Session.Step>, ns: List<&2, Nat>) -> {Ss.Session.gives.turn(ds, as, s, ns) == Ss.Session.gives.turn(ds, as, nS(s), ns) : Maybe<&2, Ss.Session.Trace>}:
  match as s ns:
    case Nil{} None{} _:
      {==}
    case Nil{} Some{Ss.Session.Step.halt{_}} _:
      {==}
    case Nil{} Some{Ss.Session.Step.do{_, _}} _:
      {==}
    case Con{_, _} None{} _:
      {==}
    case Con{_, _} Some{Ss.Session.Step.halt{_}} _:
      {==}
    case Con{_, _} Some{Ss.Session.Step.do{_, _}} Nil{}:
      {==}
    case Con{+r, +rest} Some{Ss.Session.Step.do{+x, +k}} Con{+n, +ms}:
      %turn_two(ds, rest, ms, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, Ss.Session.resume(k, r))), Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, Ss.Session.resume(nrm(k), r))), stops_same(n, ds, Ss.Session.resume(k, r), Ss.Session.resume(nrm(k), r), resume_nrm(k, r)), turn_same(rest, ds, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, Ss.Session.resume(k, r))), ms), turn_same(rest, ds, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, Ss.Session.resume(nrm(k), r))), ms)) : {Ss.Session.trace.cons(x, Ss.Session.gives.turn(ds, rest, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, Ss.Session.resume(k, r))), ms)) == Ss.Session.trace.cons(x, _) : Maybe<&2, Ss.Session.Trace>}
      {==}

# both terms give the same trace
def traces(+as: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +ns: List<&2, Nat>, +n: Nat, +t: Bk.Term, +u: Bk.Term, e: {nrm(t) == nrm(u) : Bk.Term}) -> {Ss.Session.gives.turn(ds, as, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t)), ns) == Ss.Session.gives.turn(ds, as, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, u)), ns) : Maybe<&2, Ss.Session.Trace>}:
  turn_two(ds, as, ns, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t)), Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, u)), stops_same(n, ds, t, u, e), turn_same(as, ds, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, t)), ns), turn_same(as, ds, Ss.Session.step_of(ds, Ev.Eval.steps(n, ds, u)), ns))

# a function applied at another live quantity
def apps(q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, h: {Ev.Quan.live(q) == True{} : Bool}) -> {nrm(Bk.Term.App{q, f, x}) == nrm(Bk.Term.App{Bk.Quan.Q1{}, f, x}) : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({nrm(Bk.Term.App{q, f, x}) == nrm(Bk.Term.App{Bk.Quan.Q1{}, f, x}) : Bk.Term}, h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}
