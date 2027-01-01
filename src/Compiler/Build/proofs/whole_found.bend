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

def nf.same(+u2: Bk.Term, +u: Bk.Term, en: {QN.nrm(u2) == QN.nrm(u) : Bk.Term}) -> {By.nf(u2) == By.nf(u) : Bk.Term}:
  Equal.trans(Bk.Term, By.nf(u2), By.nf(QN.nrm(u2)), By.nf(u), Equal.sym(Bk.Term, By.nf(QN.nrm(u2)), By.nf(u2), nf.nrm(u2)),
    Equal.trans(Bk.Term, By.nf(QN.nrm(u2)), By.nf(QN.nrm(u)), By.nf(u), Equal.cong(Bk.Term, Bk.Term, By.nf, QN.nrm(u2), QN.nrm(u), en), nf.nrm(u)))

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
      K.ft(AtEnd<None{}, u>, Equal.cong(Maybe<Bk.Term>, Bool, Mb.is, Some{QN.nrm(u)}, None{}, h))
    case Some{+u2}:
      AtEnd{u2, {==}, Equal.sym(Bk.Term, QN.nrm(u), QN.nrm(u2), Equal.cong(Maybe<Bk.Term>, Bk.Term, x => Mb.or(x, u2), Some{QN.nrm(u)}, Some{QN.nrm(u2)}, h))}

# where Eval ends Pg.Program.start(i) at u in es, it ends Sw.Main.at(q, i) for a live q
def main.end(+es: List<&2, Bk.Def>, +q: Bk.Quan, +i: List<&2, Word(8n)>, +m1: Nat, -u: Bk.Term, lq: {Ev.Quan.live(q) == True{} : Bool}, e: {Ev.Eval.steps(m1, es, Pg.Program.start(i)) == Some{u} : Maybe<Bk.Term>}) ->
  AtEnd<Ev.Eval.steps(m1, es, Sw.Main.at(q, i)), u>:
  at.end(Ev.Eval.steps(m1, es, Sw.Main.at(q, i)), u,
    Equal.trans(Maybe<Bk.Term>, QN.nM(Some{u}), QN.nM(Ev.Eval.steps(m1, es, Pg.Program.start(i))), QN.nM(Ev.Eval.steps(m1, es, Sw.Main.at(q, i))),
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, QN.nM, Some{u}, Ev.Eval.steps(m1, es, Pg.Program.start(i)), Equal.sym(Maybe<Bk.Term>, Ev.Eval.steps(m1, es, Pg.Program.start(i)), Some{u}, e)),
      QN.steps_same(m1, es, Pg.Program.start(i), Sw.Main.at(q, i), Equal.sym(Bk.Term, QN.nrm(Sw.Main.at(q, i)), QN.nrm(Pg.Program.start(i)), SP.start_nrm(q, i, lq)))))

# The kinds of main
# -----------------

# The fact
# --------
