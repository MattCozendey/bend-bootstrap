# sim_array.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Af
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_array.bend as Me0
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

def Half.run(+own9: Ow.Own, +first: Bool, +w: Maybe<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, w, Some{Nt.Wd.none{}}), Nt.Exp.op.run(Af.Half.op(first), w, Some{Nt.Wd.none{}}), Gv9.Exp.load.run(own9, m, pages, w, Af.Half.i(first)))

def Loads(+own9: Ow.Own, +h: Ss.Here, +i: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  Gv9.Exp.load.run(own9, Me0.Here.mem(h), Me0.Here.pages(h), Some{w}, i)

def half.ptr(+own9: Ow.Own, +h: Ss.Here, first: Bool, +d: Bool, +a: Nat, +u: Bool) -> {Half.run(own9, first, Some{Nt.Wd.ptr{Me0.Node(), d, a, u}}, Me0.Here.mem(h), Me0.Here.pages(h)) == Loads(own9, h, Af.Half.i(first), Nt.Wd.ptr{Me0.Node(), d, a, u}) : Maybe<&2, Nt.Wd>}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

def half.point(+own9: Ow.Own, +h: Ss.Here, +first: Bool, +d: Bool, +w: Nt.Wd, p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Me0.Node(), d, a, u} : Nt.Wd}))) -> {Half.run(own9, first, Some{w}, Me0.Here.mem(h), Me0.Here.pages(h)) == Loads(own9, h, Af.Half.i(first), w) : Maybe<&2, Nt.Wd>}:
  (+a, (+u, e)) = p
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Me0.Node(), d, a, u}, e) : {Half.run(own9, first, Some{_}, Me0.Here.mem(h), Me0.Here.pages(h)) == Loads(own9, h, Af.Half.i(first), _) : Maybe<&2, Nt.Wd>}
  half.ptr(own9, h, first, d, a, u)
