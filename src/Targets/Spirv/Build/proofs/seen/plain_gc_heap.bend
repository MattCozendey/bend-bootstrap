# gc_heap.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

law more:
  for +own9: Ow.Own
  for +n: Nat
  for +k: Nat
  for +c: Nt.Ins
  for +ls: List<&2, Nt.Wd>
  for +s: Nt.State
  for +fs: List<&2, Nt.Fun>
  Sp.Alt({Gv9.Ins.run(own9, n, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(k, n), c, ls, s, fs) == Gv9.Ins.run(own9, n, c, ls, s, fs) : Nt.Res})
