# What the first lane away reads of its entries, in the memory of the pass
# =======================================================================
#
# As seens of ./lanes_first_kept.bend, for the code that ends the pass of a lane with its pieces (Wrote of ./lanes_away_words.bend). LEMMAS theres, reads.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_first_words.bend as Fw
import ./lanes_first_back.bend as Fb
import ./lanes_marks_shown.bend as Mr
import ./lanes_seen_entries.bend as Sn
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/decide_text.bend as D
import ./lanes_away_words.bend as Aw
import ./lanes_away_own.bend as Ow

def slot(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +x: U32, +sm: Sw.Small(two), +m: {Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(i)}) == True{} : Bool}, +w: Aw.Wrote(two, bs, ds), h: Bt.Slot.is(ds, two, 0n, i, x)) -> Bt.Slot.is(bs, two, 0n, i, x):
  Fb.to.slot(bs, two, i, Gr.U(i), x, {==}, Aw.link(two, bs, ds, Gr.U(i), x, sm, m, w, Fb.from.slot(ds, two, i, Gr.U(i), x, {==}, h)))

# the other way
def slot.on(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +sm: Sw.Small(two), +m: {Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(i)}) == True{} : Bool}, +w: Aw.Wrote(two, bs, ds), h: Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, i, x))) -> Hp.Ex(U32, x => Bt.Slot.is(ds, two, 0n, i, x)):
  match h:
    case Tuple{+x, +a}:
      (x, Fb.to.slot(ds, two, i, Gr.U(i), x, {==}, Aw.link.on(two, bs, ds, Gr.U(i), x, sm, m, w, Fb.from.slot(bs, two, i, Gr.U(i), x, {==}, a))))

def told(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +r: U32, +p: U32, +v: U32, +w: Aw.Wrote(two, bs, ds), h: D.Told(ds, b, fc, i, r, p, v)) -> D.Told(bs, b, fc, i, r, p, v):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Aw.read(two, bs, ds, 1, U32.add(O.Right(r, 2n), U32.add(2, Me.Bit(b))), v, {==}, w, a)}

def Entry(+bs: Mm.Buffers, +two: Nat, +b: Bool, +fc: U32, +i: Nat, +r: U32, +q: U32, +v: U32) -> Data:
  Gc.And(Bt.Slot.is(bs, two, 0n, Mr.Rec(i), r), Gc.And(Bt.Slot.is(bs, two, 0n, Mr.Phase(i), q), D.Told(bs, b, fc, i, r, q, v)))

def entry(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +r: U32, +q: U32, +v: U32, +sm: Sw.Small(two), +m1: {Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(Mr.Rec(i))}) == True{} : Bool}, +m2: {Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(Mr.Phase(i))}) == True{} : Bool}, +w: Aw.Wrote(two, bs, ds), h: Entry(ds, two, b, fc, i, r, q, v)) -> Entry(bs, two, b, fc, i, r, q, v):
  match h:
    case (x, (y, z)):
      (slot(two, bs, ds, Mr.Rec(i), r, sm, m1, w, x), (slot(two, bs, ds, Mr.Phase(i), q, sm, m2, w, y), told(two, bs, ds, b, fc, i, r, q, v, w, z)))

# all numbers up to 8
def Outs(+i: Nat) -> Data:
  Gc.And({Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(Mr.Rec(i))}) == True{} : Bool}, {Fw.Misses(Aw.Pl(), Fw.Spot.link{Gr.U(Mr.Phase(i))}) == True{} : Bool})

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

def one(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +r: U32, +q: U32, +v: U32, +sm: Sw.Small(two), +w: Aw.Wrote(two, bs, ds), o: Outs(i), h: Entry(ds, two, b, fc, i, r, q, v)) -> Entry(bs, two, b, fc, i, r, q, v):
  match o:
    case (+m1, +m2):
      entry(two, bs, ds, b, fc, i, r, q, v, sm, m1, m2, w, h)

# LEMMA
def seens(k: Nat, +j: Nat, xs: List<&2, D.Seen>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +fc: U32, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(k, j), 8n), +w: Aw.Wrote(two, bs, ds), h: Sn.Seens(k, j, xs, ds, two, 0n, b, fc)) -> Sn.Seens(k, j, xs, bs, two, 0n, b, fc):
  match k xs h:
    case 0n Nil{} _:
      Unit{}
    case 0n Con{+x, +more} n:
      n
    case 1n+(+p) Nil{} n:
      n
    case 1n+(+p) Con{D.Seen{+r, +q, +v}, +more} Tuple{a, rest}:
      (one(two, bs, ds, b, fc, j, r, q, v, sm, w, outs(j, K.le.trans(1n+j, 1n+Nat.add(p, j), 8n, K.le.right(p, j), h8)), a), seens(p, 1n+j, more, two, bs, ds, b, fc, sm, (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : Gc.Le(_, 8n); h8), w, rest))

def there(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +sm: Sw.Small(two), +w: Aw.Wrote(two, bs, ds), o: Outs(i), h: Gc.And(Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, Mr.Rec(i), x)), Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, Mr.Phase(i), x)))) -> Gc.And(Hp.Ex(U32, x => Bt.Slot.is(ds, two, 0n, Mr.Rec(i), x)), Hp.Ex(U32, x => Bt.Slot.is(ds, two, 0n, Mr.Phase(i), x))):
  match o h:
    case Tuple{+m1, +m2} Tuple{+a, +b}:
      (slot.on(two, bs, ds, Mr.Rec(i), sm, m1, w, a), slot.on(two, bs, ds, Mr.Phase(i), sm, m2, w, b))

# LEMMA
def theres(k: Nat, +j: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(k, j), 8n), +w: Aw.Wrote(two, bs, ds), h: Sn.Theres(k, j, bs, two, 0n)) -> Sn.Theres(k, j, ds, two, 0n):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, rest}:
      (there(two, bs, ds, j, sm, w, outs(j, K.le.trans(1n+j, 1n+Nat.add(p, j), 8n, K.le.right(p, j), h8)), a), theres(p, 1n+j, two, bs, ds, sm, (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : Gc.Le(_, 8n); h8), w, rest))

# LEMMA
def reads(+es: List<&2, S.Entry>, +f: U32, +two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +b: Bool, +said: List<&2, Nat>, +sm: Sw.Small(two), +w: Aw.Wrote(two, bs, us), h: Ow.Seen(es, f, us, two, b, said)) -> Ow.Seen(es, f, bs, two, b, said):
  match h:
    case Tuple{+sn, Tuple{+a, +r}}:
      (sn, (seens(8n, 0n, sn, two, bs, us, b, f, sm, {==}, w, a), r))
