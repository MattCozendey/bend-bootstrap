# What the first lane saves before it decides changes six links only
# ==================================================================
#
# ds: the buffers after Kept.code of ./lanes_lane.bend, bs: those before it. By ../../Machine/proofs/known_writes.bend all written words are among six links; ./lanes_first_words.bend says which others stay. So what the state says of ds holds of bs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_law.bend as Kl
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/top_text.bend as To
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_lane.bend as L
import ../../Machine/proofs/writes.bend as W
import ./lanes_first_words.bend as Fw
import ./lanes_first_back.bend as Fb
import ./lanes_owner_writes.bend as Lw
import ./lanes_marks_shown.bend as Mr
import ./lanes_seen_entries.bend as Sn
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/areas_eval.bend as V

def Us() -> Data:
  List<&2, U32>

def Six() -> Kw.Places():
  [Kw.Place{0, [0], [20, 21, 22, 44, 45, 103]}]

def Wrote(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Kw.Wrote(Six(), Lw.Symbols(Lw.Rel(two), 0), bs, ds)

# LEMMA
def kept(+two: Nat, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +ds: Mm.Buffers, +h0: Bt.Vars.has(vs, G.Me(), 0), +h1: Bt.Vars.has(vs, G.Rel(), Lw.Rel(two)), +h2: Bt.Vars.has(vs, G.Base(), 0), +run: {T.Code(L.Kept.code(), 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> Wrote(two, bs, ds):
  Lw.wrote.of(Kw.Code.known(G.Group.slice(L.Kept.code()), Kn.Env{Lw.Lane.vars(), Nil{}}, Nil{}, Lw.Side(), Six()), L.Kept.code(), Lw.Lane.vars(), Nil{}, Six(), 0, vs, bs, ws, ds, Lw.Symbols(Lw.Rel(two), 0), {==}, {==}, run, Lw.lane(Lw.Rel(two), 0, vs, h0, h1, h2), Unit{}, Lw.shift(Lw.Rel(two), 0, bs))

# One word
# --------

def low(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +j: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Six(), Fw.Spot.low{j}) == True{} : Bool}, +w: Wrote(two, bs, ds), h: S.Control.is(ds, j, x)) -> S.Control.is(bs, j, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, j), Me.Read(ds, 0, j), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, j), Me.Read(bs, 0, j), Fw.same(Six(), Fw.Spot.low{j}, two, 0, bs, ds, sm, m, w)), h)

def link(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Six(), Fw.Spot.link{q}) == True{} : Bool}, +w: Wrote(two, bs, ds), h: S.Link.is(ds, two, q, x)) -> S.Link.is(bs, two, q, x):
  Equal.trans(Maybe<&2, U32>, S.Link(bs, two, q), S.Link(ds, two, q), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(ds, two, q), S.Link(bs, two, q), Fw.same(Six(), Fw.Spot.link{q}, two, 0, bs, ds, sm, m, w)), h)

# the other way
def link.on(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Six(), Fw.Spot.link{q}) == True{} : Bool}, +w: Wrote(two, bs, ds), h: S.Link.is(bs, two, q, x)) -> S.Link.is(ds, two, q, x):
  Equal.trans(Maybe<&2, U32>, S.Link(ds, two, q), S.Link(bs, two, q), Some{x}, Fw.same(Six(), Fw.Spot.link{q}, two, 0, bs, ds, sm, m, w), h)

def slot(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Six(), Fw.Spot.link{Gr.U(i)}) == True{} : Bool}, +w: Wrote(two, bs, ds), h: Bt.Slot.is(ds, two, 0n, i, x)) -> Bt.Slot.is(bs, two, 0n, i, x):
  Fb.to.slot(bs, two, i, Gr.U(i), x, {==}, link(two, bs, ds, Gr.U(i), x, sm, m, w, Fb.from.slot(ds, two, i, Gr.U(i), x, {==}, h)))

# a whole buffer: the memory, the arrays, or the program
def whole(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +c: U32, +k: {Fw.No.buffer(Six(), c) == True{} : Bool}, +w: Wrote(two, bs, ds)) -> Sc.Buffer.same(ds, bs, c):
  Fw.whole(Six(), Lw.Symbols(Lw.Rel(two), 0), bs, ds, c, k, w)

def read.same(+bs: Mm.Buffers, +ds: Mm.Buffers, +c: U32, +j: U32, e: Sc.Buffer.same(ds, bs, c)) -> {Me.Read(bs, c, j) == Me.Read(ds, c, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Read.at(m, j), Mm.Buffers.at(bs, c), Mm.Buffers.at(ds, c), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, c), Mm.Buffers.at(bs, c), e))

def read(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +c: U32, +j: U32, +x: U32, +k: {Fw.No.buffer(Six(), c) == True{} : Bool}, +w: Wrote(two, bs, ds), h: {Me.Read(ds, c, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, c, j) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, c, j), Me.Read(ds, c, j), Some{x}, read.same(bs, ds, c, j, whole(two, bs, ds, c, k, w)), h)

# What the lane reads of its entries
# ----------------------------------

def told(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +r: U32, +p: U32, +v: U32, +w: Wrote(two, bs, ds), h: D.Told(ds, b, fc, i, r, p, v)) -> D.Told(bs, b, fc, i, r, p, v):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{read(two, bs, ds, 1, U32.add(O.Right(r, 2n), U32.add(2, Me.Bit(b))), v, {==}, w, a)}

def Entry(+bs: Mm.Buffers, +two: Nat, +b: Bool, +fc: U32, +i: Nat, +r: U32, +q: U32, +v: U32) -> Data:
  Gc.And(Bt.Slot.is(bs, two, 0n, Mr.Rec(i), r), Gc.And(Bt.Slot.is(bs, two, 0n, Mr.Phase(i), q), D.Told(bs, b, fc, i, r, q, v)))

def entry(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +r: U32, +q: U32, +v: U32, +sm: Sw.Small(two), +m1: {Fw.Misses(Six(), Fw.Spot.link{Gr.U(Mr.Rec(i))}) == True{} : Bool}, +m2: {Fw.Misses(Six(), Fw.Spot.link{Gr.U(Mr.Phase(i))}) == True{} : Bool}, +w: Wrote(two, bs, ds), h: Entry(ds, two, b, fc, i, r, q, v)) -> Entry(bs, two, b, fc, i, r, q, v):
  match h:
    case (x, (y, z)):
      (slot(two, bs, ds, Mr.Rec(i), r, sm, m1, w, x), (slot(two, bs, ds, Mr.Phase(i), q, sm, m2, w, y), told(two, bs, ds, b, fc, i, r, q, v, w, z)))

# all numbers up to 8
def Outs(+i: Nat) -> Data:
  Gc.And({Fw.Misses(Six(), Fw.Spot.link{Gr.U(Mr.Rec(i))}) == True{} : Bool}, {Fw.Misses(Six(), Fw.Spot.link{Gr.U(Mr.Phase(i))}) == True{} : Bool})

def outs(i: Nat, h: Gc.Le(1n+i, 8n)) -> Outs(i):
  match i:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n:
      ({==}, {==})
    case 8n+(+j):
      K.ff(Outs(8n+j), h)

def one(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +r: U32, +q: U32, +v: U32, +sm: Sw.Small(two), +w: Wrote(two, bs, ds), o: Outs(i), h: Entry(ds, two, b, fc, i, r, q, v)) -> Entry(bs, two, b, fc, i, r, q, v):
  match o:
    case (+m1, +m2):
      entry(two, bs, ds, b, fc, i, r, q, v, sm, m1, m2, w, h)

# LEMMA
def seens(k: Nat, +j: Nat, xs: List<&2, D.Seen>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(k, j), 8n), +w: Wrote(two, bs, ds), h: Sn.Seens(k, j, xs, ds, two, 0n, b, fc)) -> Sn.Seens(k, j, xs, bs, two, 0n, b, fc):
  match k xs h:
    case 0n Nil{} _:
      Unit{}
    case 0n Con{+x, +more} n:
      n
    case 1n+(+p) Nil{} n:
      n
    case 1n+(+p) Con{D.Seen{+r, +q, +v}, +more} Tuple{a, rest}:
      (one(two, bs, ds, b, fc, j, r, q, v, sm, w, outs(j, K.le.trans(1n+j, 1n+Nat.add(p, j), 8n, K.le.right(p, j), h8)), a), seens(p, 1n+j, more, two, bs, ds, b, fc, sm, (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : Gc.Le(_, 8n); h8), w, rest))
