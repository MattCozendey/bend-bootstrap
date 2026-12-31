import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# A lane that said that it leaves
# ===============================
#
# Leave.end, in the dispatch after the one in which the lane left. The record of its last entry is there: the work that it waits for has a result now, or has not. The areas: 0 the machine; 1 the links;
# 2 that record. b: the bank of this dispatch; n: how many entries the lane has.

# what the record says in the bank of this dispatch: nothing; that it has a value; that it never will have one
type Heard is Data:
  Heard.none{}
  Heard.value{}
  Heard.never{}

def Heard.word(h: Heard) -> U32:
  match h:
    case Heard.none{}:
      0
    case Heard.value{}:
      2
    case Heard.never{}:
      3

def Heard.is_some(h: Heard) -> Bool:
  match h:
    case Heard.none{}:
      False{}
    case _:
      True{}

# d: what the lane does, 4: it leaves; t0, t1: that somebody left this work, in the two banks; u0, u1: what the record says in them
def Words(+n: Nat, +d: U32, +u0: U32, +u1: U32, +t0: U32, +t1: U32) -> V.Cells():
  [V.Cell{1n, 17, A.Num{d}}, V.Cell{1n, U32.add(62, U32.shln(U32.from_nat(n), 1n)), A.Ptr{2n, 0}}, V.Cell{2n, 2, A.Num{u0}}, V.Cell{2n, 3, A.Num{u1}}, V.Cell{2n, 6, A.Num{t0}}, V.Cell{2n, 7, A.Num{t1}}]

def Areas(+links: Nat, +o: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}]

def Facts(+s: U32, +b: Bool, +n: Nat) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Ent(), A.Num{U32.from_nat(n)}}]

# x in the bank b, and y in the other one
def At0(b: Bool, +x: U32, +y: U32) -> U32:
  Bool.pick(U32, b, y, x)

# With a result the lane works again (1), with all its entries. Without one it is free (0), and the record says in the other bank too that this work was left
def After(+n: Nat, +b: Bool, +h: Heard, +y: U32, +t0: U32, +t1: U32) -> R.State:
  +w = Heard.word(h)
  +got = Heard.is_some(h)
  R.State{Bool.pick(V.Facts(), got, [V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}]),
    Bool.pick(V.Cells(), got, Words(n, 1, At0(b, w, y), At0(Bool.not(b), w, y), t0, t1), Words(n, 0, At0(b, w, y), At0(Bool.not(b), w, y), At0(Bool.not(b), 1, t0), At0(b, 1, t1)))}

# STATEMENT. v and j: any other word
def Leaves() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+s: U32 -> @+l: U32 -> @+n: Nat -> @+b: Bool -> @+h: Heard -> @+d: U32 -> @+y: U32 -> @+t0: U32 -> @+t1: U32 -> @+v: U32 -> @+j: U32 ->
    L.Yes(Nat.is_le(1n, n)) -> L.Yes(Nat.is_le(n, 8n)) -> A.Areas.fine(Areas(links, o)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, n), Areas(links, o)), vs) -> V.All(Words(n, d, At0(b, Heard.word(h), y), At0(Bool.not(b), Heard.word(h), y), t0, t1), Areas(links, o), s, bs) ->
      R.Miss(Words(n, d, At0(b, Heard.word(h), y), At0(Bool.not(b), Heard.word(h), y), t0, t1), Areas(links, o), s, v, j) ->
        R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), l, 0, 0, vs, bs), After(n, b, h, y, t0, t1), vs, Facts(s, b, n), bs, Areas(links, o), s, v, j)
