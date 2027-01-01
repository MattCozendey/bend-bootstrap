# own_done_goal.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Select/proofs/own/own_done_goal.bend as Me0
import ../seen/own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

law output:
  for +own9: Ls.Lane()
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(Ls.own(own9), x)
  for +a: Nat
  for +z: Maybe<&2, Gc.Tree>
  for +st1: Nt.Wd
  for +h: Ss.Here
  for +ready: Me0.Ready(own9, x, h, a, z, Nil{})
  for +v: Fl.Val
  for +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w)
  for +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v)))
  for +n: Nat
  Me0.Goal(own9, x, z, st1, Nil{}, v, n, SsQ0.Helper.run(Ls.own(own9), x, n, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, st1], h))
