# last.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Select/proofs/own/last.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../seen/plain_gc_spec.bend as Sp0

def store(+l: Me0.Lane(), +y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Me0.Live(l, y, lq, max, r, g, new, old), +a: Nat, +w: Nt.Wd, +le: Sp.Lt(a, Sp.Regs.end(r)), +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}) ->
  {Gv9.State.store(Me0.own(l), Ow.state(Me0.own(l), m, r, g), a, w) == Some{Ow.state(Me0.own(l), Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}:
  Gv9.store(Me0.at(l, r, Hp.Eng.pages(g)), y, lq, max, m, r, g, new, old, Me0.block(l, y, lq, max, r, g, new, old, live), a, w,
    (%Me0.end.is(l, y, lq, max, r, g, new, old, live) : Sp.Lt(a, _); le), no)

def Ensure(+own9: Ow.Own, +o: Ow.Own, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Ow.state(o, m, r, g), fs)
