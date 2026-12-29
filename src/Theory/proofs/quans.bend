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
import ./read_terms.bend as Rt

# The quantity of an application
# ==============================
#
# Eval does not tell quantity 1 from 2 in an application: two terms that are the same but for that
# run in step, to values that are the same but for that. The typing does tell them apart.

def nq(q: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q0{}:
      Bk.Quan.Q0{}
    case Bk.Quan.Q1{}:
      Bk.Quan.Q1{}
    case Bk.Quan.Q2{}:
      Bk.Quan.Q1{}

# t with the quantity 1 in each live application
def nrm(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Var{z0}:
      Bk.Term.Var{z0}
    case Bk.Term.Ref{z0}:
      Bk.Term.Ref{z0}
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
    case Bk.Term.Enu{z0}:
      Bk.Term.Enu{z0}
    case Bk.Term.Lab{z0}:
      Bk.Term.Lab{z0}
    case Bk.Term.Mat{z0, z1, z2}:
      Bk.Term.Mat{z0, nrm(z1), nrm(z2)}
    case Bk.Term.Efq{}:
      Bk.Term.Efq{}
    case Bk.Term.Eql{z0, z1, z2}:
      Bk.Term.Eql{nrm(z0), nrm(z1), nrm(z2)}
    case Bk.Term.Rfl{}:
      Bk.Term.Rfl{}
    case Bk.Term.Rwt{z0, z1, z2}:
      Bk.Term.Rwt{nrm(z0), nrm(z1), nrm(z2)}

def nE(e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{nrm(x), nE(rest)}

def nX(xs: List<&2, Ev.Arg>) -> List<&2, Ev.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Ev.Arg{q, x}, rest}:
      Con{Ev.Arg{nq(q), nrm(x)}, nX(rest)}

def nM(r: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match r:
    case None{}:
      None{}
    case Some{t}:
      Some{nrm(t)}

def nW(r: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match r:
    case None{}:
      None{}
    case Some{None{}}:
      Some{None{}}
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
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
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
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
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
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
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
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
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
    case Bk.Term.Ref{+z0}:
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
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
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
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      and_eq(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(nrm(z1))), Ev.Term.is_data(z2), Ev.Term.is_data(nrm(z2)), or_eq(Ev.Quan.live(z0), Ev.Quan.live(z0), Ev.Term.is_data(z1), Ev.Term.is_data(nrm(z1)), {==}, data_same(z1)), data_same(z2))
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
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
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Var{z0}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Var{z0}, nE(e), 0n)), leaf_same(Bk.Term.Var{z0}, e, xs))
    case Bk.Term.Ref{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Ref{z0}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Ref{z0}, nE(e), 0n)), leaf_same(Bk.Term.Ref{z0}, e, xs))
    case Bk.Term.Ann{+z0, +z1}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Ann{z0, z1}, nE(e), 0n)), leaf_same(Bk.Term.Ann{z0, z1}, e, xs))
    case Bk.Term.Let{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, nE(e), 0n)), leaf_same(Bk.Term.Let{z0, z1, z2}, e, xs))
    case Bk.Term.Typ{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Typ{z0}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Typ{z0}, nE(e), 0n)), leaf_same(Bk.Term.Typ{z0}, e, xs))
    case Bk.Term.Min{+z0, +z1}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Min{z0, z1}, nE(e), 0n)), leaf_same(Bk.Term.Min{z0, z1}, e, xs))
    case Bk.Term.All{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.All{z0, z1, z2}, nE(e), 0n)), leaf_same(Bk.Term.All{z0, z1, z2}, e, xs))
    case Bk.Term.Lam{+z0, +z1}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          if_same(Ev.Quan.binds(z0, q, x), Ev.Quan.binds(z0, nq(q), nrm(x)), Ev.Eval.walk(z1, Con{x, e}, rest), Ev.Eval.walk(z1, Con{nrm(x), nE(e)}, nX(rest)), binds_same(z0, q, x), walk_same(z1, Con{x, e}, rest))
    case Bk.Term.App{+z0, +z1, +z2}:
      match z2:
        case Bk.Term.Var{+w0}:
          app_same(Ev.Term.takes(Ev.Term.head(z1)), Ev.Eval.walk(z1, e, Con{Ev.Arg{z0, Ev.Env.sub(e, w0)}, xs}), Ev.Eval.walk(z1, nE(e), Con{Ev.Arg{z0, Ev.Env.sub(nE(e), w0)}, nX(xs)}), Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{w0}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Var{w0}}, nE(e), 0n)), near(z1, e, nE(e), Con{Ev.Arg{z0, Ev.Env.sub(e, w0)}, xs}, Con{Ev.Arg{z0, Ev.Env.sub(nE(e), w0)}, nX(xs)}, walk_same(z1, e, Con{Ev.Arg{z0, Ev.Env.sub(e, w0)}, xs}), walk_same(z1, nE(e), Con{Ev.Arg{z0, Ev.Env.sub(nE(e), w0)}, nX(xs)}), nE2(e), var_same(z0, e, w0, xs)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Var{w0}}, e, xs))
        case Bk.Term.Ref{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Ref{w0}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Ref{w0}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Ref{w0}}, e, xs))
        case Bk.Term.Ann{+w0, +w1}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Ann{w0, w1}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Ann{w0, w1}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Ann{w0, w1}}, e, xs))
        case Bk.Term.Let{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Let{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Let{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Let{w0, w1, w2}}, e, xs))
        case Bk.Term.Typ{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Typ{w0}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Typ{w0}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Typ{w0}}, e, xs))
        case Bk.Term.Min{+w0, +w1}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Min{w0, w1}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Min{w0, w1}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Min{w0, w1}}, e, xs))
        case Bk.Term.All{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.All{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.All{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.All{w0, w1, w2}}, e, xs))
        case Bk.Term.Lam{+w0, +w1}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Lam{w0, w1}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Lam{w0, w1}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Lam{w0, w1}}, e, xs))
        case Bk.Term.App{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.App{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.App{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.App{w0, w1, w2}}, e, xs))
        case Bk.Term.Sig{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Sig{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Sig{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Sig{w0, w1, w2}}, e, xs))
        case Bk.Term.Tup{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Tup{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Tup{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Tup{w0, w1, w2}}, e, xs))
        case Bk.Term.Prj{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Prj{w0}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Prj{w0}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Prj{w0}}, e, xs))
        case Bk.Term.Enu{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Enu{w0}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Enu{w0}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Enu{w0}}, e, xs))
        case Bk.Term.Lab{+w0}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Lab{w0}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Lab{w0}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Lab{w0}}, e, xs))
        case Bk.Term.Mat{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Mat{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Mat{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Mat{w0, w1, w2}}, e, xs))
        case Bk.Term.Efq{}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Efq{}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Efq{}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Efq{}}, e, xs))
        case Bk.Term.Eql{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Eql{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Eql{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Eql{w0, w1, w2}}, e, xs))
        case Bk.Term.Rfl{}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Rfl{}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Rfl{}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Rfl{}}, e, xs))
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Rwt{w0, w1, w2}}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.App{z0, z1, Bk.Term.Rwt{w0, w1, w2}}, nE(e), 0n)), leaf_same(Bk.Term.App{z0, z1, Bk.Term.Rwt{w0, w1, w2}}, e, xs))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, nE(e), 0n)), leaf_same(Bk.Term.Sig{z0, z1, z2}, e, xs))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, nE(e), 0n)), leaf_same(Bk.Term.Tup{z0, z1, z2}, e, xs))
    case Bk.Term.Prj{+z0}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Var{+w0}:
              {==}
            case Bk.Term.Ref{+w0}:
              {==}
            case Bk.Term.Ann{+w0, +w1}:
              {==}
            case Bk.Term.Let{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Typ{+w0}:
              {==}
            case Bk.Term.Min{+w0, +w1}:
              {==}
            case Bk.Term.All{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Lam{+w0, +w1}:
              {==}
            case Bk.Term.App{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Sig{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Tup{+w0, +w1, +w2}:
              if_same(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.walk(z0, e, Con{Ev.Arg{Ev.Quan.fld(w0, q), w1}, Con{Ev.Arg{q, w2}, rest}}), Ev.Eval.walk(z0, nE(e), Con{Ev.Arg{Ev.Quan.fld(w0, nq(q)), nrm(w1)}, Con{Ev.Arg{nq(q), nrm(w2)}, nX(rest)}}), live_nq(q), near(z0, e, nE(e), Con{Ev.Arg{Ev.Quan.fld(w0, q), w1}, Con{Ev.Arg{q, w2}, rest}}, Con{Ev.Arg{Ev.Quan.fld(w0, nq(q)), nrm(w1)}, Con{Ev.Arg{nq(q), nrm(w2)}, nX(rest)}}, walk_same(z0, e, Con{Ev.Arg{Ev.Quan.fld(w0, q), w1}, Con{Ev.Arg{q, w2}, rest}}), walk_same(z0, nE(e), Con{Ev.Arg{Ev.Quan.fld(w0, nq(q)), nrm(w1)}, Con{Ev.Arg{nq(q), nrm(w2)}, nX(rest)}}), nE2(e), fields_same(w0, q, w1, w2, rest)))
            case Bk.Term.Prj{+w0}:
              {==}
            case Bk.Term.Enu{+w0}:
              {==}
            case Bk.Term.Lab{+w0}:
              {==}
            case Bk.Term.Mat{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{+w0, +w1, +w2}:
              {==}
    case Bk.Term.Enu{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Enu{z0}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Enu{z0}, nE(e), 0n)), leaf_same(Bk.Term.Enu{z0}, e, xs))
    case Bk.Term.Lab{+z0}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Lab{z0}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Lab{z0}, nE(e), 0n)), leaf_same(Bk.Term.Lab{z0}, e, xs))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          match x:
            case Bk.Term.Var{+w0}:
              {==}
            case Bk.Term.Ref{+w0}:
              {==}
            case Bk.Term.Ann{+w0, +w1}:
              {==}
            case Bk.Term.Let{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Typ{+w0}:
              {==}
            case Bk.Term.Min{+w0, +w1}:
              {==}
            case Bk.Term.All{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Lam{+w0, +w1}:
              {==}
            case Bk.Term.App{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Sig{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Tup{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Prj{+w0}:
              {==}
            case Bk.Term.Enu{+w0}:
              {==}
            case Bk.Term.Lab{+w0}:
              if_same(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.walk.pick(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, Con{Ev.Arg{q, Bk.Term.Lab{w0}}, rest})), Ev.Eval.walk.pick(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, nE(e), nX(rest)), Ev.Eval.walk(z2, nE(e), Con{Ev.Arg{nq(q), Bk.Term.Lab{w0}}, nX(rest)})), live_nq(q), pick_same(Sd.Name.is_eq(w0, z0), Ev.Eval.walk(z1, e, rest), Ev.Eval.walk(z2, e, Con{Ev.Arg{q, Bk.Term.Lab{w0}}, rest}), Ev.Eval.walk(z1, nE(e), nX(rest)), Ev.Eval.walk(z2, nE(e), Con{Ev.Arg{nq(q), Bk.Term.Lab{w0}}, nX(rest)}), walk_same(z1, e, rest), walk_same(z2, e, Con{Ev.Arg{q, Bk.Term.Lab{w0}}, rest})))
            case Bk.Term.Mat{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{+w0, +w1, +w2}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{+w0, +w1, +w2}:
              {==}
    case Bk.Term.Efq{}:
      match xs:
        case Nil{}:
          {==}
        case Con{Ev.Arg{+q, +x}, +rest}:
          {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, nE(e), 0n)), leaf_same(Bk.Term.Eql{z0, z1, z2}, e, xs))
    case Bk.Term.Rfl{}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Rfl{}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Rfl{}, nE(e), 0n)), leaf_same(Bk.Term.Rfl{}, e, xs))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      some_same(Ev.Term.spine(xs, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)), Ev.Term.spine(nX(xs), Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, nE(e), 0n)), leaf_same(Bk.Term.Rwt{z0, z1, z2}, e, xs))

def head_nrm(t: Bk.Term) -> {nrm(Ev.Term.head(t)) == Ev.Term.head(nrm(t)) : Bk.Term}:
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      head_nrm(z1)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

def args_nrm(t: Bk.Term, +xs: List<&2, Ev.Arg>) -> {nX(Ev.Term.args(t, xs)) == Ev.Term.args(nrm(t), nX(xs)) : List<&2, Ev.Arg>}:
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      args_nrm(z1, Con{Ev.Arg{z0, z2}, xs})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

def call_def(m: Maybe<Bk.Def>, +xs: List<&2, Ev.Arg>) -> {nW(Ev.Eval.callWalk.def(m, xs)) == nW(Ev.Eval.callWalk.def(m, nX(xs))) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, +v, _}}:
      walk_same(v, Nil{}, xs)

def call_head(h: Bk.Term, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>) -> {nW(Ev.Eval.callWalk.head(ds, h, xs)) == nW(Ev.Eval.callWalk.head(ds, nrm(h), nX(xs))) : Maybe<Maybe<Bk.Term>>}:
  match h:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      call_def(Ev.Book.get(ds, z0), xs)
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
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
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      vals_app(b, Bool.and(Ev.Eval.vals(ds, z1, True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{}))), Bool.and(Ev.Eval.vals(ds, nrm(z1), True{}), Bool.or(Bool.not(Ev.Quan.live(nq(z0))), Ev.Eval.vals(ds, nrm(z2), False{}))), Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}), Ev.Eval.callWalk(ds, nrm(Bk.Term.App{z0, z1, z2})), and_eq(Ev.Eval.vals(ds, z1, True{}), Ev.Eval.vals(ds, nrm(z1), True{}), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z2, False{})), Bool.or(Bool.not(Ev.Quan.live(nq(z0))), Ev.Eval.vals(ds, nrm(z2), False{})), vals_same(z1, ds, True{}), or_eq(Ev.Quan.live(z0), Ev.Quan.live(nq(z0)), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.vals(ds, nrm(z2), False{}), live_nq(z0), vals_same(z2, ds, False{}))), waits_same(ds, Bk.Term.App{z0, z1, z2}))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      match b:
        case True{}:
          {==}
        case False{}:
          and_eq(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{})), Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, nrm(z1), False{})), Ev.Eval.vals(ds, z2, False{}), Ev.Eval.vals(ds, nrm(z2), False{}), or_eq(Ev.Quan.live(z0), Ev.Quan.live(z0), Ev.Eval.vals(ds, z1, False{}), Ev.Eval.vals(ds, nrm(z1), False{}), {==}, vals_same(z1, ds, False{})), vals_same(z2, ds, False{}))
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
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
      call_same(ds, Bk.Term.App{q, Bk.Term.Var{z0}, x})
    case Bk.Term.Ref{+z0}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Ref{z0}, x})
    case Bk.Term.Ann{+z0, +z1}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x})
    case Bk.Term.Let{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x})
    case Bk.Term.Typ{+z0}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Typ{z0}, x})
    case Bk.Term.Min{+z0, +z1}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, x})
    case Bk.Term.All{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, x})
    case Bk.Term.Lam{+z0, +z1}:
      redex_if(Ev.Quan.binds(z0, q, x), Ev.Quan.binds(z0, nq(q), nrm(x)), Ev.Term.inst(z1, x), Ev.Term.inst(nrm(z1), nrm(x)), binds_same(z0, q, x), inst_same(z1, x))
    case Bk.Term.App{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, x})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x})
    case Bk.Term.Prj{+z0}:
      match x:
        case Bk.Term.Var{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Var{w0}})
        case Bk.Term.Ref{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Ref{w0}})
        case Bk.Term.Ann{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Ann{w0, w1}})
        case Bk.Term.Let{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Let{w0, w1, w2}})
        case Bk.Term.Typ{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Typ{w0}})
        case Bk.Term.Min{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Min{w0, w1}})
        case Bk.Term.All{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.All{w0, w1, w2}})
        case Bk.Term.Lam{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Lam{w0, w1}})
        case Bk.Term.App{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.App{w0, w1, w2}})
        case Bk.Term.Sig{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Sig{w0, w1, w2}})
        case Bk.Term.Tup{+w0, +w1, +w2}:
          redex_if(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(w0, q), z0, w1}, w2}, Bk.Term.App{nq(q), Bk.Term.App{Ev.Quan.fld(w0, nq(q)), nrm(z0), nrm(w1)}, nrm(w2)}, live_nq(q), split_same(q, w0, z0, w1, w2))
        case Bk.Term.Prj{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Prj{w0}})
        case Bk.Term.Enu{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Enu{w0}})
        case Bk.Term.Lab{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Lab{w0}})
        case Bk.Term.Mat{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Mat{w0, w1, w2}})
        case Bk.Term.Efq{}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Efq{}})
        case Bk.Term.Eql{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Eql{w0, w1, w2}})
        case Bk.Term.Rfl{}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Rfl{}})
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, Bk.Term.Rwt{w0, w1, w2}})
    case Bk.Term.Enu{+z0}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Enu{z0}, x})
    case Bk.Term.Lab{+z0}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, x})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match x:
        case Bk.Term.Var{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Var{w0}})
        case Bk.Term.Ref{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Ref{w0}})
        case Bk.Term.Ann{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Ann{w0, w1}})
        case Bk.Term.Let{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Let{w0, w1, w2}})
        case Bk.Term.Typ{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Typ{w0}})
        case Bk.Term.Min{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Min{w0, w1}})
        case Bk.Term.All{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.All{w0, w1, w2}})
        case Bk.Term.Lam{+w0, +w1}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Lam{w0, w1}})
        case Bk.Term.App{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.App{w0, w1, w2}})
        case Bk.Term.Sig{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Sig{w0, w1, w2}})
        case Bk.Term.Tup{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Tup{w0, w1, w2}})
        case Bk.Term.Prj{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Prj{w0}})
        case Bk.Term.Enu{+w0}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Enu{w0}})
        case Bk.Term.Lab{+w0}:
          redex_if(Ev.Quan.live(q), Ev.Quan.live(nq(q)), Ev.Eval.redex.pick(Sd.Name.is_eq(w0, z0), z1, Bk.Term.App{q, z2, Bk.Term.Lab{w0}}), Ev.Eval.redex.pick(Sd.Name.is_eq(w0, z0), nrm(z1), Bk.Term.App{nq(q), nrm(z2), Bk.Term.Lab{w0}}), live_nq(q), pick_nrm(Sd.Name.is_eq(w0, z0), z1, q, z2, w0))
        case Bk.Term.Mat{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Mat{w0, w1, w2}})
        case Bk.Term.Efq{}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Efq{}})
        case Bk.Term.Eql{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Eql{w0, w1, w2}})
        case Bk.Term.Rfl{}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Rfl{}})
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          call_same(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, Bk.Term.Rwt{w0, w1, w2}})
    case Bk.Term.Efq{}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Efq{}, x})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, x})
    case Bk.Term.Rfl{}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Rfl{}, x})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      call_same(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x})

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
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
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
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      {==}
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      {==}
    case Bk.Term.App{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      match b:
        case Bk.Term.Var{+w0}:
          {==}
        case Bk.Term.Ref{+w0}:
          {==}
        case Bk.Term.Ann{+w0, +w1}:
          {==}
        case Bk.Term.Let{+w0, +w1, +w2}:
          {==}
        case Bk.Term.Typ{+w0}:
          {==}
        case Bk.Term.Min{+w0, +w1}:
          {==}
        case Bk.Term.All{+w0, +w1, +w2}:
          {==}
        case Bk.Term.Lam{+w0, +w1}:
          {==}
        case Bk.Term.App{+w0, +w1, +w2}:
          {==}
        case Bk.Term.Sig{+w0, +w1, +w2}:
          {==}
        case Bk.Term.Tup{+w0, +w1, +w2}:
          {==}
        case Bk.Term.Prj{+w0}:
          {==}
        case Bk.Term.Enu{+w0}:
          {==}
        case Bk.Term.Lab{+w0}:
          {==}
        case Bk.Term.Mat{+w0, +w1, +w2}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{+w0, +w1, +w2}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{+w0, +w1, +w2}:
          {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      {==}

# a step of t is one of nrm(t)
def step_same(t: Bk.Term, +ds: List<&2, Bk.Def>) -> {nM(Ev.Eval.step(ds, t)) == nM(Ev.Eval.step(ds, nrm(t))) : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      call_same(ds, Bk.Term.Ref{z0})
    case Bk.Term.Ann{+z0, +z1}:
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
    case Bk.Term.Typ{+z0}:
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
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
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
    case Bk.Term.Sig{+z0, +z1, +z2}:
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
    case Bk.Term.Prj{+z0}:
      {==}
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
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

def nrm.lab(+x: Bk.Term) -> {Rt.lab(x) == Rt.lab(nrm(x)) : Maybe<&2, List<&2, Word(8n)>>}:
  Rt.by(x, z => {Rt.lab(z) == Rt.lab(nrm(z)) : Maybe<&2, List<&2, Word(8n)>>}, _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => _ => {==}, {==}, _ => _ => _ => {==})

def nrm.pair(+x: Bk.Term) -> {Rt.Two.map(nrm, nrm, Rt.pair(x)) == Rt.pair(nrm(x)) : Maybe<&2, Rt.Two>}:
  Rt.by(x, z => {Rt.Two.map(nrm, nrm, Rt.pair(z)) == Rt.pair(nrm(z)) : Maybe<&2, Rt.Two>}, _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, +q => +a => +b => Rt.quan.by(q, z => {Rt.Two.map(nrm, nrm, Rt.pair(Bk.Term.Tup{z, a, b})) == Rt.pair(nrm(Bk.Term.Tup{z, a, b})) : Maybe<&2, Rt.Two>}, {==}, {==}, {==}), _ => {==}, _ => {==}, _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => _ => {==}, {==}, _ => _ => _ => {==})

def word_same.zero(+t: Bk.Term, s: Rt.Bare<t>) -> {Pg.Program.unword(0n, t) == Pg.Program.unword(0n, nrm(t)) : Maybe<&2, Word(0n)>}:
  match s:
    case Rt.Bare{+k, +u, +e}:
      %e : {Pg.Program.unword(0n, _) == Pg.Program.unword(0n, nrm(_)) : Maybe<&2, Word(0n)>}
      {==}
    case Rt.BareNo{+hs, +h}:
      Rt.nothing(Word(0n), Pg.Program.unword(0n, t), Pg.Program.unword(0n, nrm(t)), h, Rt.bare.none(nrm, t, Rt.is_bare(nrm(t)), nrm.lab, nrm.lab, nrm.pair, hs))

def word_same.s(+p: Nat, +t: Bk.Term, s: Rt.Bits<p, t>, ih: @+w: Bk.Term -> {Pg.Program.unword(p, w) == Pg.Program.unword(p, nrm(w)) : Maybe<&2, Word(p)>}) -> {Pg.Program.unword(1n+p, t) == Pg.Program.unword(1n+p, nrm(t)) : Maybe<&2, Word(1n+p)>}:
  match s:
    case Rt.Bits{+k, +b, +u1, +w, +u2, +e}:
      %e : {Pg.Program.unword(1n+p, _) == Pg.Program.unword(1n+p, nrm(_)) : Maybe<&2, Word(1n+p)>}
      %ih(w) : {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(b), Pg.Program.unword(p, w)) == Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()), Pg.Program.unbit(b), _) : Maybe<&2, Word(1n+p)>}
      {==}
    case Rt.BitsNo{+hs, +h}:
      Rt.nothing(Word(1n+p), Pg.Program.unword(1n+p, t), Pg.Program.unword(1n+p, nrm(t)), h, Rt.bits.none(p, nrm, t, Rt.is_bits(p, nrm(t)), nrm.lab, nrm.lab, nrm.lab, nrm.lab, nrm.pair, nrm.pair, nrm.pair, nrm.pair, hs))

def word_same(n: Nat, t: Bk.Term) -> {Pg.Program.unword(n, t) == Pg.Program.unword(n, nrm(t)) : Maybe<&2, Word(n)>}:
  match n:
    case 0n:
      Rt.with(t, z => {Pg.Program.unword(0n, z) == Pg.Program.unword(0n, nrm(z)) : Maybe<&2, Word(0n)>}, +x => word_same.zero(x, Rt.is_bare(x)))
    case 1n++p:
      Rt.with(t, z => {Pg.Program.unword(1n+p, z) == Pg.Program.unword(1n+p, nrm(z)) : Maybe<&2, Word(1n+p)>}, +x => word_same.s(p, x, Rt.is_bits(p, x), +w => word_same(p, w)))

def bytes_same.go(-t0: Bk.Term, s: Rt.Bytes<t0>, +t: Bk.Term, +et: {t == t0 : Bk.Term}) -> {Pg.Program.unbytes(t0) == Pg.Program.unbytes(nrm(t0)) : Maybe<&2, List<&2, Word(8n)>>}:
  match s:
    case Rt.Nought{+k, +u, +e}:
      %e : {Pg.Program.unbytes(_) == Pg.Program.unbytes(nrm(_)) : Maybe<&2, List<&2, Word(8n)>>}
      {==}
    case Rt.More{+k, +w, +r, +u, +e, s1}:
      %e : {Pg.Program.unbytes(_) == Pg.Program.unbytes(nrm(_)) : Maybe<&2, List<&2, Word(8n)>>}
      %word_same(8n, w) : {Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, w), Pg.Program.unbytes(r)) == Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), _, Pg.Program.unbytes(nrm(r))) : Maybe<&2, List<&2, Word(8n)>>}
      %bytes_same.go(r, s1, r, {==}) : {Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, w), Pg.Program.unbytes(r)) == Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unword(8n, w), _) : Maybe<&2, List<&2, Word(8n)>>}
      {==}
    case Rt.No{+he, +hc, +h}:
      %et : {Pg.Program.unbytes(_) == Pg.Program.unbytes(nrm(_)) : Maybe<&2, List<&2, Word(8n)>>}
      Rt.nothing(List<&2, Word(8n)>, Pg.Program.unbytes(t), Pg.Program.unbytes(nrm(t)), (%Equal.sym(Bk.Term, t, t0, et) : {Pg.Program.unbytes(_) == None{} : Maybe<&2, List<&2, Word(8n)>>}; h), Rt.bytes.none(nrm, t, Rt.bytes(nrm(t)), nrm.lab, nrm.lab, nrm.lab, nrm.lab, nrm.pair, nrm.pair, nrm.pair, nrm.pair, (%Equal.sym(Bk.Term, t, t0, et) : {Rt.end(_) == None{} : Maybe<&2, Rt.End>}; he), (%Equal.sym(Bk.Term, t, t0, et) : {Rt.cell(_) == None{} : Maybe<&2, Rt.Cell>}; hc)))

def bytes_same(t: Bk.Term) -> {Pg.Program.unbytes(t) == Pg.Program.unbytes(nrm(t)) : Maybe<&2, List<&2, Word(8n)>>}:
  Rt.with(t, z => {Pg.Program.unbytes(z) == Pg.Program.unbytes(nrm(z)) : Maybe<&2, List<&2, Word(8n)>>}, +x => bytes_same.go(x, Rt.bytes(x), x, {==}))

def nS(s: Maybe<&2, Ss.Session.Step>) -> Maybe<&2, Ss.Session.Step>:
  match s:
    case None{}:
      None{}
    case Some{Ss.Session.Step.halt{x}}:
      Some{Ss.Session.Step.halt{x}}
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

def ask_same.go(+t: Bk.Term, s: Rt.Do<t>) -> {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(t))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(nrm(t)))) : Maybe<&2, Ss.Session.Step>}:
  match s:
    case Rt.Do{+k, +w, +r, +u, +e}:
      %e : {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(_))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(nrm(_)))) : Maybe<&2, Ss.Session.Step>}
      %bytes_same(w) : {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.do(Sd.Name.is_eq(k, Ss.Session.name.do()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unbytes(w), r))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.do(Sd.Name.is_eq(k, Ss.Session.name.do()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), _, nrm(r)))) : Maybe<&2, Ss.Session.Step>}
      do_same(Sd.Name.is_eq(k, Ss.Session.name.do()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Pg.Program.unbytes(w), r)
    case Rt.DoNo{+hs, +h}:
      %Equal.sym(Maybe<&2, Ss.Session.DoPayload>, Ss.Session.unstep.as_do(t), None{}, h) : {nS(Ss.Session.unstep.from_do(_)) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(nrm(t)))) : Maybe<&2, Ss.Session.Step>}
      %Equal.sym(Maybe<&2, Ss.Session.DoPayload>, Ss.Session.unstep.as_do(nrm(t)), None{}, Rt.do.none(nrm, t, Rt.is_do(nrm(t)), nrm.lab, nrm.lab, nrm.pair, nrm.pair, nrm.pair, hs)) : {nS(Ss.Session.unstep.from_do(None{})) == nS(Ss.Session.unstep.from_do(_)) : Maybe<&2, Ss.Session.Step>}
      {==}

def ask_same(t: Bk.Term) -> {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(t))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(nrm(t)))) : Maybe<&2, Ss.Session.Step>}:
  Rt.with(t, z => {nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(z))) == nS(Ss.Session.unstep.from_do(Ss.Session.unstep.as_do(nrm(z)))) : Maybe<&2, Ss.Session.Step>}, +x => ask_same.go(x, Rt.is_do(x)))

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
      K.ff({nrm(Bk.Term.App{Bk.Quan.Q0{}, f, x}) == nrm(Bk.Term.App{Bk.Quan.Q1{}, f, x}) : Bk.Term}, h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}
