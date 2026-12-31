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

import ./areas_then.bend as T
# The work of a lane has its value
# ================================
#
# Finish: the value goes to the record of the work, or the lane goes on in place of the one that offered it, when that one has left. The areas: 0 the machine; 1 the links; 2 the record of the own
# work; 3 the frame of the machine with the value. b: the bank of this dispatch.

# d: what the lane does; ec, ev: the word that it says again in the next dispatch, and what it says; u0, u1: what the record says, in the two banks; x, y: the value there; t0, t1: that the lane that
# offered has left, in the two banks; kl, kh: the value
def Words(+d: U32, +ec: A.Val, +ev: U32, +u0: U32, +u1: U32, +x: A.Val, +y: A.Val, +t0: U32, +t1: U32, +kl: A.Val, +kh: A.Val) -> V.Cells():
  [V.Cell{1n, 17, A.Num{d}}, V.Cell{1n, G.At.own(), A.Ptr{2n, 0}}, V.Cell{1n, G.At.echo(), ec}, V.Cell{1n, U32.inc(G.At.echo()), A.Num{ev}}, V.Cell{2n, 2, A.Num{u0}}, V.Cell{2n, 3, A.Num{u1}}, V.Cell{2n, 4, x}, V.Cell{2n, 5, y},
    V.Cell{2n, 6, A.Num{t0}}, V.Cell{2n, 7, A.Num{t1}}, V.Cell{3n, 0, kl}, V.Cell{3n, 1, kh}]

def Areas(+links: Nat, +o: Nat, +alt: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}, A.Area{True{}, alt, 2}]

def Facts(+s: U32, +b: Bool) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{Ma.Alt(), A.Hlf{3n}}]

# the lane has read the value
def Read(+kl: A.Val, +kh: A.Val) -> V.Facts():
  [V.Fact{G.KH(), kh}, V.Fact{G.KL(), kl}, V.Fact{G.U0(), A.Wrd{3n, 0}}]

# x in the bank b, and y in the other one
def At0(b: Bool, +x: U32, +y: U32) -> U32:
  Bool.pick(U32, b, y, x)

# the record has the value, and says so in the bank of the next dispatch. The lane does nothing (17), has no entry, and will say it again in the other bank
def Given(+u0: U32, +u1: U32, +t0: U32, +t1: U32, +kl: A.Val, +kh: A.Val, +b: Bool) -> R.State:
  R.State{Con{V.Fact{Ma.Run(), A.Num{0}}, Con{V.Fact{G.Taken(), A.Num{1}}, Con{V.Fact{G.Ent(), A.Num{0}}, Read(kl, kh)}}}, Words(0, A.Ptr{2n, U32.add(2, Me.Bit(b))}, 2, At0(b, u0, 2), At0(Bool.not(b), u1, 2), kl, kh, t0, t1, kl, kh)}

# what comes after that: the lane shows its cells
def Rest() -> Sh.Code:
  G.Seq(G.Show(), G.Tops())

# STATEMENT, when the lane that offered has not left: its flag in the bank b is 0. i and j: any other word
def Gives() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+alt: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+d: U32 -> @+ec: A.Val -> @+ev: U32 -> @+u0: U32 -> @+u1: U32 -> @+x: A.Val -> @+y: A.Val -> @+t0: U32 -> @+t1: U32 -> @+kl: A.Val -> @+kh: A.Val -> @+i: U32 -> @+j: U32 ->
    {Bool.pick(U32, b, t1, t0) == 0 : U32} -> A.Areas.fine(Areas(links, o, alt)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b), Areas(links, o, alt)), vs) -> V.All(Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), Areas(links, o, alt), s, bs) -> R.Miss(Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), Areas(links, o, alt), s, i, j) ->
      T.Until(Me.Code.run(G.Group.slice(G.Finish()), l, 0, 0, vs, bs), Rest(), Given(u0, u1, t0, t1, kl, kh, b), l, vs, Facts(s, b), bs, Areas(links, o, alt), s, i, j)

# STATEMENT, when it has left: its flag is 1. Then the lane does what ./adopt_text.bend says, with the value in KL and KH
def Takes() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+alt: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+d: U32 -> @+ec: A.Val -> @+ev: U32 -> @+u0: U32 -> @+u1: U32 -> @+x: A.Val -> @+y: A.Val -> @+t0: U32 -> @+t1: U32 -> @+kl: A.Val -> @+kh: A.Val -> @+i: U32 -> @+j: U32 ->
    {Bool.pick(U32, b, t1, t0) == 1 : U32} -> A.Areas.fine(Areas(links, o, alt)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b), Areas(links, o, alt)), vs) -> V.All(Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), Areas(links, o, alt), s, bs) -> R.Miss(Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh), Areas(links, o, alt), s, i, j) ->
      T.Until(Me.Code.run(G.Group.slice(G.Finish()), l, 0, 0, vs, bs), G.Adopt(), R.State{Read(kl, kh), Words(d, ec, ev, u0, u1, x, y, t0, t1, kl, kh)}, l, vs, Facts(s, b), bs, Areas(links, o, alt), s, i, j)
