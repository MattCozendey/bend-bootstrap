# gc_ops.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def load(+own9: Ow.Own, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +a: Nat, +i: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end)) ->
  {Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Mem.has(Nat.add(i, a), pages), True{}, K.le.lt(Nat.add(i, a), Nat.mul(pages, Nt.Page.words()), (%e : Sp.Le(1n+Nat.add(i, a), _); h : Sp.Le(1n+Nat.add(i, a), Nat.mul(pages, Nt.Page.words()))))) :
    {Nt.Mem.load.if(_, m, Nat.add(i, a)) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}
  {==}

def load.ptr(+own9: Ow.Own, +m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +i: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Sp.Le(1n+Nat.add(i, a), end)) ->
  {Gv9.Mem.load(own9, m, pages, Nt.Wd.ptr{t, d, a, o}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Mem.has(Nat.add(i, a), pages), True{}, K.le.lt(Nat.add(i, a), Nat.mul(pages, Nt.Page.words()), (%e : Sp.Le(1n+Nat.add(i, a), _); h : Sp.Le(1n+Nat.add(i, a), Nat.mul(pages, Nt.Page.words()))))) :
    {Nt.Mem.load.if(_, m, Nat.add(i, a)) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}
  {==}
