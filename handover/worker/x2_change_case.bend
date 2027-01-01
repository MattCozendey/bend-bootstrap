# The checked core of the counterexample to Change.law of lanes_x2_ask.bend (./x2-change.txt): what the next dispatch finds (On.Fresh) has a leaf for the word 0 in the tree of control, as the host wrote it. So no u and n of X.Heard give buffers
# without this leaf, and no premise of Change.law reads the tree: a word without a leaf is 0 too

import Base
import ../../src/Targets/Spirv/src/Shared/proofs/kit.bend as K
import ../../src/Targets/Spirv/src/Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../src/Targets/Spirv/Model/impl.bend as Sv
import ../../src/Targets/Spirv/Model/shared/memory.bend as Mm
import ../../src/Targets/Spirv/Model/shared/shared/tree.bend as Tr
import ../../src/Targets/Spirv/Model/shared/shared/proofs/tree.bend as Tp
import ../../src/Targets/Spirv/Shader/proofs/meaning.bend as Me
import ../../src/Targets/Spirv/Machine/proofs/writes.bend as W
import ../../src/Targets/Spirv/Machine/proofs/together_writes.bend as Tw
import ../../src/Targets/Spirv/Machine/proofs/host/one.bend as On
import ../../src/Targets/Spirv/Machine/proofs/host/settle.bend as Se
import ../../src/Targets/Spirv/src/Targets/Spirv/Build/proofs/lanes_rides.bend as Ri

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def W32() -> Data:
  Maybe<&2, Word(32n)>

# the word 0 has a leaf, when there is a control
def Leaf(b: MB()) -> Data:
  match b:
    case None{}:
      Unit
    case Some{Mm.Buffer{_, +ws, _}}:
      Hp.Ex(Word(32n), x => {Tr.Tree.get(Word(32n), ws, 0) == Some{x} : W32()})

def word.zero(d: Mm.Buffer, +w: Word(32n)) -> Leaf(Some{Mm.Buffer.with_word(d, 0, w)}):
  match d:
    case Mm.Buffer{n, +ws, cs}:
      (w, Tp.set(Word(32n), 0, w, ws))

def word.two(d: Mm.Buffer, +w: Word(32n), h: Leaf(Some{d})) -> Leaf(Some{Mm.Buffer.with_word(d, 2, w)}):
  match d h:
    case Mm.Buffer{n, +ws, cs} Tuple{+x, +e}:
      (x, Equal.trans(W32(), Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, 2, w), 0), Tr.Tree.get(Word(32n), ws, 0), Some{x}, Tp.other(Word(32n), 0, 2, w, ws, {==}), e))

def zero.of(q: MB(), +m: Mm.Buffers, +w: Word(32n), +e: {Mm.Buffers.at(m, 0) == q : MB()}) -> Leaf(Mm.Buffers.at(Tw.Put(m, 0, 0, w), 0)):
  match q:
    case None{}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, 0, w), m, Tw.put.none(m, 0, 0, w, e)) : Leaf(Mm.Buffers.at(_, 0))
      %Equal.sym(MB(), Mm.Buffers.at(m, 0), None{}, e) : Leaf(_)
      Unit{}
    case Some{+d}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, 0, w), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, 0, w)), Tw.put.some(m, 0, 0, w, d, e)) : Leaf(Mm.Buffers.at(_, 0))
      %Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, 0, w)), 0), Some{Mm.Buffer.with_word(d, 0, w)}, W.with.same(m, 0, Mm.Buffer.with_word(d, 0, w))) : Leaf(_)
      word.zero(d, w)

def two.of(q: MB(), +m: Mm.Buffers, +w: Word(32n), +e: {Mm.Buffers.at(m, 0) == q : MB()}, h: Leaf(q)) -> Leaf(Mm.Buffers.at(Tw.Put(m, 0, 2, w), 0)):
  match q h:
    case None{} _:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, 2, w), m, Tw.put.none(m, 0, 2, w, e)) : Leaf(Mm.Buffers.at(_, 0))
      %Equal.sym(MB(), Mm.Buffers.at(m, 0), None{}, e) : Leaf(_)
      Unit{}
    case Some{+d} h:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, 2, w), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, 2, w)), Tw.put.some(m, 0, 2, w, d, e)) : Leaf(Mm.Buffers.at(_, 0))
      %Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, 2, w)), 0), Some{Mm.Buffer.with_word(d, 2, w)}, W.with.same(m, 0, Mm.Buffer.with_word(d, 2, w))) : Leaf(_)
      word.two(d, w, h)

def Puts(+m: Mm.Buffers, +x: U32) -> Mm.Buffers:
  Tw.Put(Tw.Put(m, 0, 0, Me.Word.of(0)), 0, 2, Me.Word.of(x))

# what the next dispatch finds
def fresh(+v: Mm.Buffers, +n: Nat) -> {Mm.Buffers.settle(On.Fresh(v, n)) == Puts(Mm.Buffers.settle(v), U32.from_nat(n)) : Mm.Buffers}:
  +x = U32.from_nat(n)
  +c = Mm.Buffers.settle(v)
  +v1 = Sv.Spirv.with_control(v, 0, 0)
  K.trans3(Mm.Buffers, Mm.Buffers.settle(On.Fresh(v, n)), Sv.Spirv.with_control(Mm.Buffers.settle(v1), 2, x), Sv.Spirv.with_control(Tw.Put(c, 0, 0, Me.Word.of(0)), 2, x), Puts(c, x),
    Equal.sym(Mm.Buffers, Sv.Spirv.with_control(Mm.Buffers.settle(v1), 2, x), Mm.Buffers.settle(On.Fresh(v, n)), Se.with_control(v1, 2, x)),
    Equal.cong(Mm.Buffers, Mm.Buffers, z => Sv.Spirv.with_control(z, 2, x), Mm.Buffers.settle(v1), Tw.Put(c, 0, 0, Me.Word.of(0)),
      Equal.trans(Mm.Buffers, Mm.Buffers.settle(v1), Sv.Spirv.with_control(c, 0, 0), Tw.Put(c, 0, 0, Me.Word.of(0)), Equal.sym(Mm.Buffers, Sv.Spirv.with_control(c, 0, 0), Mm.Buffers.settle(v1), Se.with_control(v, 0, 0)), Ri.puts(c, 0, 0))),
    Ri.puts(Tw.Put(c, 0, 0, Me.Word.of(0)), 2, x))

def leaf(+v: Mm.Buffers, +n: Nat) -> Leaf(Mm.Buffers.at(Mm.Buffers.settle(On.Fresh(v, n)), 0)):
  +m = Tw.Put(Mm.Buffers.settle(v), 0, 0, Me.Word.of(0))
  %Equal.sym(Mm.Buffers, Mm.Buffers.settle(On.Fresh(v, n)), Puts(Mm.Buffers.settle(v), U32.from_nat(n)), fresh(v, n)) : Leaf(Mm.Buffers.at(_, 0))
  two.of(Mm.Buffers.at(m, 0), m, Me.Word.of(U32.from_nat(n)), {==}, zero.of(Mm.Buffers.at(Mm.Buffers.settle(v), 0), Mm.Buffers.settle(v), Me.Word.of(0), {==}))

def no.leaf(+size: U32, +ws: Tr.Tree<Word(32n)>, +cl: Tr.Tree<Mm.Cell>, +e: {Tr.Tree.get(Word(32n), ws, 0) == None{} : W32()}, h: Leaf(Some{Mm.Buffer{size, ws, cl}})) -> Empty:
  match h:
    case Tuple{+x, +e2}:
      K.none.some(Word(32n), Empty, x, Equal.trans(W32(), None{}, Tr.Tree.get(Word(32n), ws, 0), Some{x}, Equal.sym(W32(), Tr.Tree.get(Word(32n), ws, 0), None{}, e), e2))

# CASE: the last clause of X.Heard is false for each v and n
def never(+bs: Mm.Buffers, +v: Mm.Buffers, +n: Nat, +size: U32, +ws: Tr.Tree<Word(32n)>, +cl: Tr.Tree<Mm.Cell>, +ec: {Mm.Buffers.at(bs, 0) == Some{Mm.Buffer{size, ws, cl}} : MB()}, +e: {Tr.Tree.get(Word(32n), ws, 0) == None{} : W32()}, +h: {bs == Mm.Buffers.settle(On.Fresh(v, n)) : Mm.Buffers}) -> Empty:
  no.leaf(size, ws, cl, e, (%ec : Leaf(_); (%Equal.sym(Mm.Buffers, bs, Mm.Buffers.settle(On.Fresh(v, n)), h) : Leaf(Mm.Buffers.at(_, 0)); leaf(v, n))))
