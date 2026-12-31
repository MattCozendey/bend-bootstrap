import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
# What a lane writes on its board
# ===============================
#
# At the end of a dispatch (../group.bend, Report). The areas: 0 the machine; 1 the links.

# the words 64, 66 .. 86 of the links. The first eight are the records of the entries, 0 for none. The last one is the epoch in which this lane started its piece, and one more
type Recs is Data:
  Recs{w0: U32, w1: U32, w2: U32, w3: U32, w4: U32, w5: U32, w6: U32, w7: U32, w8: U32, w9: U32, w10: U32, w11: U32}

def Rec(w: Recs, k: Nat) -> U32:
  match w k:
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 0n:
      w0
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 1n:
      w1
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 2n:
      w2
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 3n:
      w3
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 4n:
      w4
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 5n:
      w5
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 6n:
      w6
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 7n:
      w7
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 8n:
      w8
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 9n:
      w9
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 10n:
      w10
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 11n:
      w11
    case Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11} 12n+_:
      0

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# b: the bank of this dispatch. me: the lane. as: where the first lane parked its place, or 0. rp: the entries that are old enough. k: the first entry that nobody took. sp: whether it is alone with its work.
# lo: where its piece starts
def Facts(+s: U32, +b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Aside(), A.Num{as}}, V.Fact{G.Ripe(), A.Num{rp}}, V.Fact{G.Fc(), A.Num{U32.from_nat(k)}}, V.Fact{G.Spec(), A.Num{sp}}, V.Fact{G.Lo(), A.Num{lo}}]

# the board that the next dispatch reads
def Board(b: Bool) -> U32:
  Bool.pick(U32, b, 109, 114)

# wk: what the lane does. fl: whether its piece is full. ep: its epoch. old: where its old space starts. o0 to o4: the old words of the board
def Words(+b: Bool, +w: Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> V.Cells():
  +j = Board(b)
  [V.Cell{1n, 64, A.Num{Rec(w, 0n)}}, V.Cell{1n, 66, A.Num{Rec(w, 1n)}}, V.Cell{1n, 68, A.Num{Rec(w, 2n)}}, V.Cell{1n, 70, A.Num{Rec(w, 3n)}}, V.Cell{1n, 72, A.Num{Rec(w, 4n)}}, V.Cell{1n, 74, A.Num{Rec(w, 5n)}}, V.Cell{1n, 76, A.Num{Rec(w, 6n)}}, V.Cell{1n, 78, A.Num{Rec(w, 7n)}}, V.Cell{1n, 80, A.Num{Rec(w, 8n)}}, V.Cell{1n, 82, A.Num{Rec(w, 9n)}}, V.Cell{1n, 84, A.Num{Rec(w, 10n)}}, V.Cell{1n, 86, A.Num{Rec(w, 11n)}}, V.Cell{1n, 17, A.Num{wk}}, V.Cell{1n, G.At.full(), A.Num{fl}}, V.Cell{1n, G.At.epoch(), A.Num{ep}}, V.Cell{0n, G.Reg.old(), A.Num{old}},
    V.Cell{1n, U32.add(0, j), A.Num{o0}}, V.Cell{1n, U32.add(1, j), A.Num{o1}}, V.Cell{1n, U32.add(2, j), A.Num{o2}}, V.Cell{1n, U32.add(3, j), A.Num{o3}}, V.Cell{1n, U32.add(4, j), A.Num{o4}}]

# What it says
# ------------

# the first entry that can be offered: one without a record is left out
def Skip(+w: Recs, +k: Nat, +rp: U32) -> Nat:
  +i = U32.from_nat(k)
  Bool.pick(Nat, (U32.is_lt(i, rp) && U32.is_lt(i, 8)) && U32.is_eq(Rec(w, k), 0), 1n+k, k)

def Least(+x: U32, +y: U32) -> U32:
  Bool.pick(U32, U32.is_lt(x, y), x, y)

# the entries from k on that are old enough, while the lane is not alone with its work
def Open(+rp: U32, +k: Nat, +sp: U32) -> U32:
  +m = Least(rp, 8)
  Bool.pick(U32, U32.is_lt(U32.from_nat(k), m) && U32.is_eq(sp, 0), U32.sub(m, U32.from_nat(k)), 0)

# only the ones before the first without a record: x is the record of the offer i
def Cut(+i: U32, +t: U32, +x: U32) -> U32:
  Bool.pick(U32, U32.is_lt(i, t) && U32.is_eq(x, 0), i, t)

def Cuts(n: Nat, +w: Recs, +k: Nat, +t: U32) -> U32:
  match n:
    case 0n:
      t
    case 1n+(+p):
      Cut(U32.from_nat(p), Cuts(p, w, k, t), Rec(w, Nat.add(p, k)))

# the offers: at most 4
def Offers(+w: Recs, +k: Nat, +rp: U32, +sp: U32) -> U32:
  Cuts(4n, w, k, Least(Open(rp, k, sp), 4))

# it is free: it has no work, room in its piece, and is one of the lanes that have a piece. The first lane is free only while its place is parked. p: what the first lane says of the pieces
def Free(+me: U32, +as: U32, +wk: U32, +fl: U32, +p: U32) -> Bool:
  U32.is_ne(U32.or(me, as), 0) && ((U32.is_eq(wk, 0) && (U32.is_eq(me, 0) || U32.is_eq(fl, 0))) && U32.is_lt(me, U32.add(U32.and(O.Right(p, 16n), 255), 1)))

# the pages of its piece that it has used, once it has started in this epoch
def Pages(+me: U32, +made: U32, +ep: U32, +old: U32, +lo: U32) -> U32:
  Bool.pick(U32, U32.is_ne(me, 0), Bool.pick(U32, U32.is_eq(made, U32.add(ep, 1)), O.Right(U32.add(U32.sub(old, lo), 65535), 16n), 0), 0)

def Full(+me: U32, +fl: U32) -> U32:
  Bool.pick(U32, U32.is_ne(me, 0), fl, 0)

def Said(+free: Bool, +t: U32, +full: U32, +pages: U32, +ep: U32) -> U32:
  U32.or(Me.Bit(free), U32.or(O.Left(t, 2n), U32.or(O.Left(full, 1n), U32.or(O.Left(pages, 5n), O.Left(ep, 16n)))))

def Put(+i: U32, +t: U32, +x: U32, +o: U32) -> U32:
  Bool.pick(U32, U32.is_lt(i, t), x, o)

# the board has the word, and the records of the offers after it. k: the first of them
def Written(+b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +w: Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +free: Bool) -> V.Cells():
  +t = Offers(w, k, rp, sp)
  Words(b, w, wk, fl, ep, old, Said(free, t, Full(me, fl), Pages(me, Rec(w, 11n), ep, old, lo), ep), Put(0, t, Rec(w, k), o1), Put(1, t, Rec(w, 1n+k), o2), Put(2, t, Rec(w, 2n+k), o3), Put(3, t, Rec(w, 3n+k), o4))

# the variables that it set: the last one first
def Sets(+b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +w: Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +free: Bool) -> V.Facts():
  +l = Least(rp, 8)
  +go = Open(rp, k, sp)
  +f = Least(go, 4)
  [V.Fact{G.J(), A.Num{Board(b)}}, V.Fact{G.U0(), A.Num{Pages(me, Rec(w, 11n), ep, old, lo)}}, V.Fact{G.T2(), A.Num{Cuts(4n, w, k, f)}}, V.Fact{G.T2(), A.Num{Cuts(3n, w, k, f)}}, V.Fact{G.T2(), A.Num{Cuts(2n, w, k, f)}}, V.Fact{G.T2(), A.Num{Cuts(1n, w, k, f)}}, V.Fact{G.T2(), A.Num{f}}, V.Fact{G.T2(), A.Num{go}}, V.Fact{G.T2(), A.Num{l}},
    V.Fact{G.T(), A.Num{Me.Bit(free)}}, V.Fact{G.Fc(), A.Num{U32.from_nat(k)}}]

# k: the first entry that can be offered
def Done(+b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +w: Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +free: Bool) -> R.State:
  R.State{Sets(b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, free), Written(b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, free)}

def After(+b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +w: Recs, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32) -> R.State:
  Done(b, me, as, rp, Skip(w, k, rp), sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, Free(me, as, wk, fl, p))

# the word of the first lane
def Pieces() -> Sh.Exp:
  G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank())))

# STATEMENT. i and j: any other word
def Reports() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+me: U32 -> @+as: U32 -> @+rp: U32 -> @+k: Nat -> @+sp: U32 -> @+lo: U32 -> @+w: Recs -> @+wk: U32 -> @+fl: U32 -> @+ep: U32 -> @+old: U32 -> @+o0: U32 -> @+o1: U32 -> @+o2: U32 -> @+o3: U32 -> @+o4: U32 -> @+p: U32 -> @+i: U32 -> @+j: U32 -> L.Yes(Nat.is_le(k, 8n)) -> {V.Num(Pieces(), n, vs, bs) == Some{p} : Maybe<&2, U32>} ->
    A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, me, as, rp, k, sp, lo), Areas(links)), vs) -> V.All(Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Areas(links), s, bs) -> R.Miss(Words(b, w, wk, fl, ep, old, o0, o1, o2, o3, o4), Areas(links), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Report()), n, 0, 0, vs, bs), After(b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), vs, Facts(s, b, me, as, rp, k, sp, lo), bs, Areas(links), s, i, j)
