# Build: the end of the naive run is the end of Eval's run (O3b, piece 1)
# =======================================================================
#
# Where the naive run of ds on the input i ends at the value v, Eval takes Pg.Program.start(i) to a value u, and the term
# of v is u's data (Naive/proofs/turn.bend's sound, with the ghost of v).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/eval.bend as E
import ../../Naive/proofs/turn.bend as Tn
import ../../Naive/proofs/final.bend as Fn
import ../../Naive/proofs/bytes.bend as By
import ../../Naive/proofs/ghost.bend as Gh

type NEnd<-ds: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, -v: Cd.Val> is Data:
  NEnd{m: Nat, u: Bk.Term, e: {Ev.Eval.run(m, ds, Some{Pg.Program.start(i)}) == Some{u} : Maybe<Bk.Term>}, vl: E.Vl(ds, u), t: {Sp.Term.of(v) == By.nf(u) : Bk.Term}}

def ends.term(+ds: List<&2, Bk.Def>, -v: Cd.Val, -u: Bk.Term, +h: Tn.Of(ds, v, u)) -> {Sp.Term.of(v) == By.nf(u) : Bk.Term}:
  (+g, _, +hw, +ev, +et) = h
  %ev : {Sp.Term.of(_) == By.nf(u) : Bk.Term}
  %et : {Sp.Term.of(Gh.val(Nv.Sigs.of(ds), g)) == By.nf(_) : Bk.Term}
  By.of.val(g, Nv.Sigs.of(ds), ds, hw)

def ends.of(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +v: Cd.Val, h: Sigma<&2, &2, Bk.Term, u => K.P2(Tn.Gets(ds, Pg.Program.start(i), u), Tn.Of(ds, v, u))>) -> NEnd<ds, i, v>:
  (+u, (+m, em), +hv) = h
  NEnd{m, u, em, Tn.vl(ds, v, u, hv), ends.term(ds, v, u, hv)}

# FACT: the naive run's end v is the term of the value at which Eval ends Pg.Program.start(i)
def naive.ends(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, h: {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step}) -> NEnd<ds, i, v>:
  ends.of(ds, i, v, Tn.sound(ds, Cd.State.run(2n, Nv.Book.code(ds), Sp.Book.begin(ds, i)), Pg.Program.start(i), Tn.first(ds, i), n, v, Fn.run0(i, ds, n, Cd.Step.done{v}, {==}, h)))
