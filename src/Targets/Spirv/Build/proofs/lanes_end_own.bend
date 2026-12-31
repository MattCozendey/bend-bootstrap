# The words that a lane keeps, and its bank
# =========================================
#
# Six and Seven of ./lanes_end_step.bend have a meaning on each slice: what the slice had there before does not count.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_end_words.bend as Ew
import ./lanes_end_step.bend as St
import ./lanes_end_there.bend as Et

# the slice has some words there
def Olds(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(St.Own, a => Hp.Ex(U32, q => V.All(St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), Ln.Areas(half), Ln.Start(l, two), bs)))

def olds.of(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers, c0: Et.Cell(l, two, half, bs, 1n, 45), c1: Et.Cell(l, two, half, bs, 1n, 20), c2: Et.Cell(l, two, half, bs, 1n, 21), c3: Et.Cell(l, two, half, bs, 1n, 22), c4: Et.Cell(l, two, half, bs, 1n, 44), c5: Et.Cell(l, two, half, bs, 1n, 103), c6: Et.Cell(l, two, half, bs, 1n, 48)) -> Olds(l, two, half, bs):
  match c0 c1 c2 c3 c4 c5 c6:
    case Tuple{+a0, h0} Tuple{+a1, h1} Tuple{+a2, h2} Tuple{+a3, h3} Tuple{+a4, h4} Tuple{+a5, h5} Tuple{+a6, h6}:
      (St.Own{a0, a1, a2, a3, a4, a5}, (a6, (h0, (h1, (h2, (h3, (h4, (h5, (h6, Unit{})))))))))

def olds(+l: Nat, +two: Nat, +half: Nat, +bs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +h: Et.Longs(two, bs)) -> Olds(l, two, half, bs):
  olds.of(l, two, half, bs, Et.link(l, two, half, bs, 45n, eh, hl, {==}, {==}, h), Et.link(l, two, half, bs, 20n, eh, hl, {==}, {==}, h), Et.link(l, two, half, bs, 21n, eh, hl, {==}, {==}, h), Et.link(l, two, half, bs, 22n, eh, hl, {==}, {==}, h), Et.link(l, two, half, bs, 44n, eh, hl, {==}, {==}, h), Et.link(l, two, half, bs, 103n, eh, hl, {==}, {==}, h), Et.link(l, two, half, bs, 48n, eh, hl, {==}, {==}, h))

# the first six of them
def first(a: St.Own, +q: U32, +rs: Ar.Areas(), +s: U32, +bs: Mm.Buffers, h: V.All(St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), rs, s, bs)) -> V.All(St.Own.cells(a, Nil{}), rs, s, bs):
  match a h:
    case St.Own{_, _, _, _, _, _} Tuple{h0, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, _}}}}}}:
      (h0, (h1, (h2, (h3, (h4, (h5, Unit{}))))))

# Rel and Base are among what the variables have
def sure(o: St.Own, +ps: V.Cells(), +rs: Ar.Areas(), +s: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, h: L.Has.all(V.Un(St.Own.vars(o, s), rs), vs), al: V.All(ps, rs, s, bs)) -> R.Sure(Nil{}, vs, St.Own.vars(o, s), ps, bs, rs, s):
  match o h:
    case St.Own{_, _, _, _, _, _} Tuple{h0, Tuple{+h1, more}}:
      ((h0, (h1, more)), ({==}, (h1, al)))

# What the six words are after it
def Six(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({T.Code(St.Six(), n, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(St.Own.cells(o, Nil{}), Ln.Areas(half), Ln.Start(l, two), cs), Ew.But(l, St.Six.xs(), two, bs, cs)))

def six.end(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: St.Own, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs), +su: R.Sure(Nil{}, vs, St.Own.vars(o, Ln.Start(l, two)), St.Own.cells(a, Nil{}), bs, Ln.Areas(half), Ln.Start(l, two)), +r: St.Ran(St.Six.step(o, a, Ln.Start(l, two)), l, two, half, n, vs, bs, cs)) -> Six(o, l, two, half, n, vs, bs, cs):
  match r:
    case (e, al):
      (e, (al, St.but(St.Six.step(o, a, Ln.Start(l, two)), l, two, half, n, vs, bs, cs, eh, Et.all.fits(two, bs, g), hl, fi, rm, St.six(o, a, Ln.Start(l, two), half), su, r)))

def six.ran(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: St.Own, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs), +su: R.Sure(Nil{}, vs, St.Own.vars(o, Ln.Start(l, two)), St.Own.cells(a, Nil{}), bs, Ln.Areas(half), Ln.Start(l, two)), x: Sigma<&2, &2, Mm.Buffers, cs => St.Ran(St.Six.step(o, a, Ln.Start(l, two)), l, two, half, n, vs, bs, cs)>) -> Hp.Ex(Mm.Buffers, cs => Six(o, l, two, half, n, vs, bs, cs)):
  match x:
    case (+cs, +r):
      (cs, six.end(o, l, two, half, n, vs, bs, a, cs, eh, hl, fi, rm, g, h, su, r))

def six.of(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs), x: Olds(l, two, half, bs)) -> Hp.Ex(Mm.Buffers, cs => Six(o, l, two, half, n, vs, bs, cs)):
  match x:
    case (+a, (+q, al)):
      +su = {sure(o, St.Own.cells(a, Nil{}), Ln.Areas(half), Ln.Start(l, two), vs, bs, h, first(a, q, Ln.Areas(half), Ln.Start(l, two), bs, al)) : R.Sure(Nil{}, vs, St.Own.vars(o, Ln.Start(l, two)), St.Own.cells(a, Nil{}), bs, Ln.Areas(half), Ln.Start(l, two))}
      six.ran(o, l, two, half, n, vs, bs, a, eh, hl, fi, rm, g, h, su, St.ran(St.Six.step(o, a, Ln.Start(l, two)), l, two, half, n, vs, bs, fi, rm, St.six(o, a, Ln.Start(l, two), half), su))

# THE LANE KEEPS SIX WORDS
def six(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs)) -> Hp.Ex(Mm.Buffers, cs => Six(o, l, two, half, n, vs, bs, cs)):
  six.of(o, l, two, half, n, vs, bs, eh, hl, fi, rm, g, h, olds(l, two, half, bs, eh, hl, g))

# q: the word of the bank before
def Seven(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And({T.Code(St.Seven(), n, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Gc.And(V.All(St.Own.cells(o, [V.Cell{1n, G.At.parity(), Ar.Num{U32.xor(q, 1)}}]), Ln.Areas(half), Ln.Start(l, two), cs), Gc.And(Ew.But(l, St.Seven.xs(), two, bs, cs), V.Holds(1n, G.At.parity(), q, Ln.Areas(half), Ln.Start(l, two), bs))))

def seventh(a: St.Own, +q: U32, +rs: Ar.Areas(), +s: U32, +bs: Mm.Buffers, h: V.All(St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), rs, s, bs)) -> V.Holds(1n, G.At.parity(), q, rs, s, bs):
  match a h:
    case St.Own{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{h6, _}}}}}}}:
      h6

def seven.end(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: St.Own, +q: U32, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs), +su: R.Sure(Nil{}, vs, St.Own.vars(o, Ln.Start(l, two)), St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), bs, Ln.Areas(half), Ln.Start(l, two)), +r: St.Ran(St.Seven.step(o, a, q, Ln.Start(l, two)), l, two, half, n, vs, bs, cs)) -> Seven(o, l, two, half, n, vs, bs, cs, q):
  match r:
    case (e, al):
      (e, (al, (St.but(St.Seven.step(o, a, q, Ln.Start(l, two)), l, two, half, n, vs, bs, cs, eh, Et.all.fits(two, bs, g), hl, fi, rm, St.seven(o, a, q, Ln.Start(l, two), half), su, r), seventh(a, q, Ln.Areas(half), Ln.Start(l, two), bs, R.all.of(Nil{}, vs, St.Own.vars(o, Ln.Start(l, two)), St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), bs, Ln.Areas(half), Ln.Start(l, two), su)))))

def seven.ran(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: St.Own, +q: U32, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs), +su: R.Sure(Nil{}, vs, St.Own.vars(o, Ln.Start(l, two)), St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), bs, Ln.Areas(half), Ln.Start(l, two)), x: Sigma<&2, &2, Mm.Buffers, cs => St.Ran(St.Seven.step(o, a, q, Ln.Start(l, two)), l, two, half, n, vs, bs, cs)>) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Seven(o, l, two, half, n, vs, bs, cs, q))):
  match x:
    case (+cs, +r):
      (cs, (q, seven.end(o, l, two, half, n, vs, bs, a, q, cs, eh, hl, fi, rm, g, h, su, r)))

def seven.of(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs), x: Olds(l, two, half, bs)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Seven(o, l, two, half, n, vs, bs, cs, q))):
  match x:
    case (+a, (+q, al)):
      +su = {sure(o, St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), Ln.Areas(half), Ln.Start(l, two), vs, bs, h, al) : R.Sure(Nil{}, vs, St.Own.vars(o, Ln.Start(l, two)), St.Own.cells(a, [V.Cell{1n, G.At.parity(), Ar.Num{q}}]), bs, Ln.Areas(half), Ln.Start(l, two))}
      seven.ran(o, l, two, half, n, vs, bs, a, q, eh, hl, fi, rm, g, h, su, St.ran(St.Seven.step(o, a, q, Ln.Start(l, two)), l, two, half, n, vs, bs, fi, rm, St.seven(o, a, q, Ln.Start(l, two), half), su))

# THE SAME WITH THE BANK, which turns
def seven(+o: St.Own, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), +g: Et.Longs(two, bs), +h: L.Has.all(V.Un(St.Own.vars(o, Ln.Start(l, two)), Ln.Areas(half)), vs)) -> Hp.Ex(Mm.Buffers, cs => Hp.Ex(U32, q => Seven(o, l, two, half, n, vs, bs, cs, q))):
  seven.of(o, l, two, half, n, vs, bs, eh, hl, fi, rm, g, h, olds(l, two, half, bs, eh, hl, g))
