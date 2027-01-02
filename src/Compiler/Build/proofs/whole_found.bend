# Build: the bytes of a found book's run (O3b)
# ============================================
#
# When our solver finds ds, the value v at the end of its naive run gives the bytes o where its whole does
# (bytes.found of ./whole.bend). The run ends where Eval ends Pg.Program.start(i), at u (./whole_naive.bend), and so it
# does in the book es that the solver checked (Fp.Checked). There %main applies main to the bytes at a live quantity q;
# Sw.Main.at(q, i) runs as Pg.Program.start(i) but for the quantity of that application (Theory/proofs/quans.bend), to a
# value u2 of %main's codomain, with the data of u. A list main gives u2 the type F.Type.bytes, whose pairs that unbytes
# reads are of Q1 (./whole_q1.bend); a session or an Efq main ends at no bytes (./whole_session.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/proofs/quans.bend as QN
import ../../../Theory/proofs/swap_program.bend as SP
import ../../Naive/proofs/bytes.bend as By
import ../../../Shared/proofs/kit.bend as K
import ./whole_naive.bend as Wn

# Ends
# ----

def nf.nrm(t: Bk.Term) -> {By.nf(QN.nrm(t)) == By.nf(t) : Bk.Term}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, By.nf(QN.nrm(a)), By.nf(a), nf.nrm(a)) : {Bk.Term.Tup{q, _, By.nf(QN.nrm(b))} == Bk.Term.Tup{q, By.nf(a), By.nf(b)} : Bk.Term}
      %Equal.sym(Bk.Term, By.nf(QN.nrm(b)), By.nf(b), nf.nrm(b)) : {Bk.Term.Tup{q, By.nf(a), _} == Bk.Term.Tup{q, By.nf(a), By.nf(b)} : Bk.Term}
      {==}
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

# the end of a run of a term that runs as one that ends at u, but for the quantities of applications
type AtEnd<-r: Maybe<Bk.Term>, -u: Bk.Term> is Data:
  AtEnd{u2: Bk.Term, e: {r == Some{u2} : Maybe<Bk.Term>}, en: {QN.nrm(u2) == QN.nrm(u) : Bk.Term}}

def Mb.is(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Mb.or(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def at.end(r: Maybe<Bk.Term>, -u: Bk.Term, h: {QN.nM(Some{u}) == QN.nM(r) : Maybe<Bk.Term>}) -> AtEnd<r, u>:
  match r:
    case None{}:
      K.ft(AtEnd<r, u>, (%h : {Mb.is(Some{QN.nrm(u)}) == Mb.is(_) : Bool}; {==}))
    case Some{+u2}:
      AtEnd{u2, {==}, Equal.sym(Bk.Term, QN.nrm(u), QN.nrm(u2), (%h : {Mb.or(Some{QN.nrm(u)}, u2) == Mb.or(_, u2) : Bk.Term}; {==}))}

# The kinds of main
# -----------------

# The fact
# --------
