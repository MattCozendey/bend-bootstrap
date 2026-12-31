# The law of the lanes on a real program
# ======================================
#
# `whole` of ./lanes_compiled.bend asks for a code of the compiler and a small book. The book of ./lanes_real_book.bend has both. So the law speaks of a program with a fork that there is.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../Model/impl.bend as Sv
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/rel.bend as Re
import ../../Machine/proofs/host/model.bend as Md
import ../impl.bend as Bui
import ./lanes_linked.bend as Lk
import ./lanes_loaded.bend as Ld
import ./lanes_compiled.bend as Lc
import ./lanes_real_book.bend as Rb

# there is a code for many lanes of the book ds, and it is that of a program of ds, stays there, and does on one lane what this program says
def Runs(+n: Nat, +ds: List<&2, Bk.Def>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, List<&2, U32>, code => Sigma<&2, &1, Lk.Coded(Ld.Got(n, ds), True{}, code), _ => Ld.Whole(n, ds, code, nf, rounds, grows, i, qs, most)>>

# ds is a variable here, so that nothing of the book is computed
def runs.of(+n: Nat, +ds: List<&2, Bk.Def>, +small: Lc.Small(ds), +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  t: Rb.Taken(ds, Bd.Known.of(~Tune.limits(), n, ds))) -> Runs(n, ds, nf, rounds, grows, i, qs, most):
  (_, (+code, +e)) = t
  +c = {(Bui.Locals.few(), e) : Lk.Coded(Ld.Got(n, ds), True{}, code)}
  (code, (c, Lc.whole(n, ds, small, code, nf, rounds, grows, i, qs, most, hm, c)))

# FACT: for each input, each driver that allows fewer than 2^16 pages, and any number of rounds
def runs(+nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}) -> Runs(1000n, Rb.Defs(), nf, rounds, grows, i, qs, most):
  runs.of(1000n, Rb.Defs(), {==}, nf, rounds, grows, i, qs, most, hm, Rb.taken())
