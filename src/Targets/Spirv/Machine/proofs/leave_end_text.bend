import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# A lane that said that it leaves
# ===============================
#
# Leave.end, in a dispatch after the one in which the lane left. The record of its last entry is there: the work that it waits for has a result now, or has not. The areas: 0 the machine; 1 the links;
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

# x in the bank b, and y in the other one
def At0(b: Bool, +x: U32, +y: U32) -> U32:
  Bool.pick(U32, b, y, x)

# d: what the lane does, 4: it leaves. x, y: what the record says in the bank b and in the other one. t, z: that somebody left this work, in these banks
def Words(+n: Nat, +b: Bool, +d: U32, +x: U32, +y: U32, +t: U32, +z: U32) -> V.Cells():
  [V.Cell{1n, 17, A.Num{d}}, V.Cell{1n, U32.add(62, U32.shln(U32.from_nat(n), 1n)), A.Ptr{2n, 0}}, V.Cell{2n, 2, A.Num{At0(b, x, y)}}, V.Cell{2n, 3, A.Num{At0(Bool.not(b), x, y)}}, V.Cell{2n, 6, A.Num{At0(b, t, z)}}, V.Cell{2n, 7, A.Num{At0(Bool.not(b), t, z)}}]

def Areas(+links: Nat, +o: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}]

# me: the lane
def Facts(+s: U32, +b: Bool, +n: Nat, +me: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Ent(), A.Num{U32.from_nat(n)}}, V.Fact{G.Me(), A.Num{me}}]

# how many lanes the last dispatch had: a word of the first lane
def Lanes() -> Sh.Exp:
  G.First(Ma.Add(G.K(G.At.width()), G.V(G.Bank())))

# the lane was in the last dispatch, of w lanes
def Here(+me: U32, +w: U32) -> Bool:
  U32.is_eq(me, 0) || U32.is_lt(me, w)

# With a result the lane works again (1), with all its entries. Without one, when it was in the last dispatch and lf: the bank b says that it left, it is free (0), and the other bank says so too. Else it waits
def After(+n: Nat, +b: Bool, h: Heard, +me: U32, +w: U32, +lf: Bool, +d: U32, +y: U32, +t: U32) -> R.State:
  match h:
    case Heard.none{}:
      +q = Here(me, w) && lf
      R.State{Bool.pick(V.Facts(), q, [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], [V.Fact{G.T(), A.Ptr{2n, 0}}]), Words(n, b, Bool.pick(U32, q, 0, d), 0, y, Me.Bit(lf), Bool.pick(U32, q, 1, t))}
    case Heard.value{}:
      R.State{[V.Fact{G.T(), A.Ptr{2n, 0}}], Words(n, b, 1, 2, y, Me.Bit(lf), t)}
    case Heard.never{}:
      R.State{[V.Fact{G.T(), A.Ptr{2n, 0}}], Words(n, b, 1, 3, y, Me.Bit(lf), t)}

# STATEMENT. v and j: any other word
def Leaves() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+s: U32 -> @+l: U32 -> @+n: Nat -> @+b: Bool -> @+h: Heard -> @+me: U32 -> @+w: U32 -> @+lf: Bool -> @+d: U32 -> @+y: U32 -> @+t: U32 -> @+v: U32 -> @+j: U32 ->
    L.Yes(Nat.is_le(1n, n)) -> L.Yes(Nat.is_le(n, 8n)) -> {V.Num(Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>} -> A.Areas.fine(Areas(links, o)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, n, me), Areas(links, o)), vs) -> V.All(Words(n, b, d, Heard.word(h), y, Me.Bit(lf), t), Areas(links, o), s, bs) ->
      R.Miss(Words(n, b, d, Heard.word(h), y, Me.Bit(lf), t), Areas(links, o), s, v, j) ->
        R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), l, 0, 0, vs, bs), After(n, b, h, me, w, lf, d, y, t), vs, Facts(s, b, n, me), bs, Areas(links, o), s, v, j)
