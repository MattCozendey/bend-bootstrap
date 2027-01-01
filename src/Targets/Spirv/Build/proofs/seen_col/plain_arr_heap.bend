# arr_heap.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_ops.bend as O0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_heap.bend as Me0

def load(+own9: Gv9.Low, +m: List<&2, Nt.Wd>, +pages: Nat, +x: Nat, +v: Nt.Wd, +in: Sp.Le(1n+x, Nat.mul(pages, Nt.Page.words())), hv: {Nt.Mem.get(m, x) == v : Nt.Wd}, +low9: Sp.Le(Gv9.Lo(own9), x), +fl9: Gv9.Free(own9, x, 1n)) -> {Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{x}, 0n) == Some{v} : Maybe<&2, Nt.Wd>}:
  Equal.trans(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{x}, 0n), Some{Nt.Mem.get(m, x)}, Some{v}, O0.load(own9, m, pages, Nat.mul(pages, Nt.Page.words()), x, 0n, {==}, in, low9, fl9), O.some(Nt.Wd, Nt.Mem.get(m, x), v, hv))

def store(+own9: Gv9.Low, +s: Nt.State, +x: Nat, +w: Nt.Wd, +in: Sp.Le(1n+x, Nat.mul(Me0.State.pages(s), Nt.Page.words())), +two: Sp.Le(Gv9.Lo(own9), x), +fr9: Gv9.Free(own9, x, 1n)) -> {Gv9.State.store(own9, s, x, w) == Some{Me0.Write(s, x, w)} : Maybe<&2, Nt.State>}:
  Gv9.store.of(own9, s, x, w, Some{Me0.Write(s, x, w)}, two, fr9, Me0.store(s, x, w, in, Gv9.two(own9, x, two)))
