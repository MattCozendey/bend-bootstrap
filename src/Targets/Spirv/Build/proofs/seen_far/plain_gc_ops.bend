# gc_ops.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as Me0

def load(+own9: Gv9.Wide, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +i: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end), +lw: Sp.Le(Gv9.Lo(own9), Nat.add(i, a)), +hi9: Sp.Le(1n+Nat.add(i, a), Gv9.Hi(own9))) ->
  {Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  Gv9.load.of(own9, m, pages, Nt.Wd.adr{a}, i, Some{Nt.Mem.get(m, Nat.add(i, a))}, lw, hi9, Me0.load(m, pages, end, a, i, e, h))
