# gc_ops.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

def load.seen(+own9: Gv9.Low, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +i: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end), +ok9: {Ck.Ok(Gv9.rule(own9), Nat.add(i, a)) == True{} : Bool}) ->
  {Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(Gv9.rule(own9), Nat.add(i, a)), True{}, ok9) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, Nt.Wd.adr{a}, i), None{}) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}
  Me0.load(m, pages, end, a, i, e, h)

def load(+own9: Gv9.Low, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +i: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end), +lw: Sp.Le(Gv9.Lo(own9), Nat.add(i, a)), +fl9: Gv9.Free(own9, Nat.add(i, a), 1n)) ->
  {Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  Gv9.load.of(own9, m, pages, Nt.Wd.adr{a}, i, Some{Nt.Mem.get(m, Nat.add(i, a))}, lw, fl9, Me0.load(m, pages, end, a, i, e, h))

def load.ptr(+own9: Gv9.Low, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +i: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end), +lw: Sp.Le(Gv9.Lo(own9), Nat.add(i, a)), +fl9: Gv9.Free(own9, Nat.add(i, a), 1n)) ->
  {Gv9.Mem.load(own9, m, pages, Nt.Wd.ptr{t, d, a, o}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  Gv9.load.of(own9, m, pages, Nt.Wd.ptr{t, d, a, o}, i, Some{Nt.Mem.get(m, Nat.add(i, a))}, lw, fl9, Me0.load.ptr(m, pages, end, t, d, a, o, i, e, h))

def store(+own9: Gv9.Low, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +end: Nat, +a: Nat, +w: Nt.Wd, e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, h: Sp.Le(1n+a, end), +two: Sp.Le(Gv9.Lo(own9), a), +fr9: Gv9.Free(own9, a, 1n)) ->
  {Gv9.State.store(own9, Hp.State.of(m, r, g), a, w) == Some{Hp.State.of(Nt.Wds.set(m, a, w), r, g)} : Maybe<&2, Nt.State>}:
  Gv9.store.of(own9, Hp.State.of(m, r, g), a, w, Some{Hp.State.of(Nt.Wds.set(m, a, w), r, g)}, two, fr9, Me0.store(m, r, g, end, a, w, e, h, Gv9.two(own9, a, two)))
