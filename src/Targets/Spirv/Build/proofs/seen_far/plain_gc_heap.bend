# gc_heap.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp

law more:
  for +own9: Gv9.Wide
  for +n: Nat
  for +k: Nat
  for +c: Nt.Ins
  for +ls: List<&2, Nt.Wd>
  for +s: Nt.State
  for +fs: List<&2, Nt.Fun>
  Sp.Alt({Gv9.Ins.run(own9, n, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(k, n), c, ls, s, fs) == Gv9.Ins.run(own9, n, c, ls, s, fs) : Nt.Res})
