# sim_arm.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Me0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def Field.of(+own9: Ow.Own, h: Ss.Here, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  match h:
    case Ss.Here{ms, _, +g0, _, _}:
      Gv9.Exp.field.if(own9, True{}, ms, Hp.Eng.pages(g0), w, i)

def part.of(+own9: Ow.Own, w: Nt.Wd, +ms: List<&2, Nt.Wd>, +pages: Nat, +i: Nat, +y: Nt.Wd, e: {Nt.Wd.part(w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s: {Me0.Is.cell(w) == False{} : Bool}) -> {Gv9.Exp.field.if(own9, True{}, ms, pages, w, i) == Some{y} : Maybe<&2, Nt.Wd>}:
  Nv.wd.at.f(0n, Maybe<&2, Nt.Wd>, w, u => Gv9.Exp.field.if(own9, True{}, ms, pages, u, i), u => Nt.Wd.part(u, i),
    u => m => {Nt.Wd.part(u, i) == Some{y} : Maybe<&2, Nt.Wd>} -> {Me0.Is.cell(u) == False{} : Bool} -> {m == Some{y} : Maybe<&2, Nt.Wd>},
    _ => e0 => _ => e0, {==},
    +t1 => +d1 => +a1 => +u1 => _ => s0 => K.ft({Gv9.Exp.field.if(own9, True{}, ms, pages, Nt.Wd.ptr{t1, d1, a1, u1}, i) == Some{y} : Maybe<&2, Nt.Wd>}, s0))(e, s)

def part.eq(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, +i: Nat, +y: Nt.Wd, e: {Nt.Wd.part(w, i) == Some{y} : Maybe<&2, Nt.Wd>}, s: {Me0.Is.cell(w) == False{} : Bool}) -> {Field.of(own9, h, w, i) == Some{y} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+ms, +r, +g0, +new, +old}:
      part.of(own9, w, ms, Hp.Eng.pages(g0), i, y, e, s)
