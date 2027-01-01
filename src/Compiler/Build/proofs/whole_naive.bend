# Build: the end of the naive run is the end of Eval's run (O3b, piece 1)
# =======================================================================
#
# Where the naive run of ds on the input i ends at the value v, Eval takes Pg.Program.start(i) to a value u, and the term
# of v is u's data (Naive/proofs/turn.bend's sound, with the ghost of v).

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/turn.bend as Tn
import ../../Naive/proofs/final.bend as Fn
import ../../Naive/proofs/bytes.bend as By
import ../../Naive/proofs/ghost.bend as Gh

def ends.term(+ds: List<&2, Bk.Def>, -v: Cd.Val, -u: Bk.Term, +h: Tn.Of(ds, v, u)) -> {Sp.Term.of(v) == By.nf(u) : Bk.Term}:
  (+g, _, +hw, +ev, +et) = h
  %ev : {Sp.Term.of(_) == By.nf(u) : Bk.Term}
  %et : {Sp.Term.of(Gh.val(Nv.Sigs.of(ds), g)) == By.nf(_) : Bk.Term}
  By.of.val(g, Nv.Sigs.of(ds), ds, hw)
