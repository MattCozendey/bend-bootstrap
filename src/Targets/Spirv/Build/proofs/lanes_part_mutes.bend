# The code of Rt.done asks for no pages of the arrays
# ===================================================
#
# LEMMA milds: Rt.done and Rt.output, and each function that they call, are as Ways.quiet.law of ./lanes_part_laws.bend asks.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Gf
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_ends.bend as Le
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Shared/proofs/nums.bend as Nu
import ./lanes_part_laws.bend as Pl

def Fns() -> Data:
  List<&2, Nt.Fn>

# what the run goes through at the depth 1
def Tops() -> Fns():
  [Nt.Fn.rt{Sl.Rt.done()}, Nt.Fn.rt{Sl.Rt.output()}]

# what they call
def Calls() -> Fns():
  [Nt.Fn.rt{2n}, Nt.Fn.rt{8n}, Nt.Fn.rt{19n}, Nt.Fn.rt{20n}, Nt.Fn.rt{Nu.n28()}, Nt.Fn.rt{Nu.n29()}, Nt.Fn.rt{Nu.n30()}, Nt.Fn.rt{Nu.n31()}, Nt.Fn.rt{Nu.n72()}, Nt.Fn.rt{Nu.n73()}, Nt.Fn.rt{Nu.n74()}, Nt.Fn.rt{Nu.n84()}, Nt.Fn.rt{Nu.n85()}]

def whole(d: Nt.Fun, +fs: List<&2, Nt.Fun>, h: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, D.Fun.name(d)) == Some{Nt.Fun{D.Fun.name(d), D.Fun.takes(d), D.Fun.body(d)}} : Maybe<&2, Nt.Fun>}:
  match d h:
    case Nt.Fun{_, _, _} h0:
      h0

def one(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +new: Gc.Funs.in(W.Funs(y), fs), +i: Nat, +d: Nt.Fun, +top: Bool, +at: {Gf.Fun.at(W.Funs(y), i) == Some{d} : Maybe<&2, Nt.Fun>}, +m: {Pl.Mild(D.Fun.body(d), top, Calls()) == True{} : Bool}) ->
  Hp.Ex(Nat, n => Hp.Ex(Nt.Ins, c => Gc.And({Nt.Fun.find(fs, D.Fun.name(d)) == Some{Nt.Fun{D.Fun.name(d), n, c}} : Maybe<&2, Nt.Fun>}, {Pl.Mild(c, top, Calls()) == True{} : Bool}))):
  (D.Fun.takes(d), (D.Fun.body(d), (whole(d, fs, Gf.find(W.Funs(y), i, d, fs, new, at)), m)))

# LEMMA
def calls(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +new: Gc.Funs.in(W.Funs(y), fs)) -> Pl.Milds(Calls(), False{}, Calls(), fs):
  (one(y, fs, new, 2n, Rl.Fun.of(Rt.Fun.split(), y), False{}, {==}, {==}), (one(y, fs, new, 8n, Rl.Fun.of(Rt.Fun.ensure(y), y), False{}, {==}, {==}), (one(y, fs, new, 19n, Rl.Fun.of(Rt.Fun.fields(), y), False{}, {==}, {==}), (one(y, fs, new, 20n, Rl.Fun.of(Rt.Fun.chain(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n28(), Rl.Fun.of(Rt.Fun.byte(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n29(), Rl.Fun.of(Rt.Fun.bits(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n30(), Rl.Fun.of(Rt.Fun.bit(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n31(), Rl.Fun.of(Le.Strict.fun(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n72(), Rl.Fun.of(Rt.Fun.leaf(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n73(), Rl.Fun.of(Rt.Fun.array.get(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n74(), Rl.Fun.of(Rt.Fun.array.old(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n84(), Rl.Fun.of(Rt.Fun.array.find(), y), False{}, {==}, {==}), (one(y, fs, new, Nu.n85(), Rl.Fun.of(Rt.Fun.array.cell(), y), False{}, {==}, {==}), Unit{})))))))))))))

# LEMMA
def tops(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +new: Gc.Funs.in(W.Funs(y), fs)) -> Pl.Milds(Tops(), True{}, Calls(), fs):
  (one(y, fs, new, 0n, Rl.Fun.of(Rt.Fun.done(y), y), True{}, {==}, {==}), (one(y, fs, new, Nu.n27(), Rl.Fun.of(Rt.Fun.output(), y), True{}, {==}, {==}), Unit{}))
