import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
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
# The program goes back to its checkpoint
# ======================================
#
# Back.go of ../group.bend: no lane helps from now on, and the program makes the call of the checkpoint again, with the memory of one lane. Here for a program without flat arrays. The areas: 0 the machine; 1 the links;
# 2 the frame of the machine that the call reads.

# b0 to b5: the checkpoint: the frame that the call has, the function, and the registers 20 to 26. All other words get the value of a program that has one lane
def Words(+qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32) -> V.Cells():
  [V.Cell{1n, G.At.short(), A.Num{qs}}, V.Cell{1n, G.At.last(), A.Num{la}}, V.Cell{1n, G.At.park(), A.Num{pk}}, V.Cell{1n, G.At.solo(), A.Num{so}}, V.Cell{1n, 17, A.Num{wk}}, V.Cell{1n, G.At.epoch(), A.Num{ep}}, V.Cell{1n, G.At.mode(), A.Num{md}}, V.Cell{1n, G.At.ground(), A.Num{gd}}, V.Cell{1n, G.At.hole(), A.Num{ho}}, V.Cell{1n, G.At.echo(), A.Num{ec}}, V.Cell{1n, G.At.used(), A.Num{us}}, V.Cell{1n, U32.inc(G.At.used()), A.Num{fu}}, V.Cell{1n, G.At.away.now(), A.Num{aw}}, V.Cell{1n, G.At.back(), A.Num{b0}}, V.Cell{1n, U32.add(G.At.back(), 1), A.Num{b1}}, V.Cell{1n, U32.add(G.At.back(), 2), A.Num{b2}}, V.Cell{1n, U32.add(G.At.back(), 3), A.Num{b3}}, V.Cell{1n, U32.add(G.At.back(), 4), A.Num{b4}}, V.Cell{1n, U32.add(G.At.back(), 5), A.Num{b5}},
    V.Cell{0n, G.Host.stops(), A.Num{st}}, V.Cell{0n, G.Reg.start(), A.Num{sa}}, V.Cell{0n, G.Reg.lim(), A.Num{li}}, V.Cell{0n, 16, A.Num{r16}}, V.Cell{0n, 18, A.Num{r18}}, V.Cell{0n, G.Reg.slide(), A.Num{sl}}, V.Cell{0n, G.Reg.old(), A.Num{ol}}, V.Cell{0n, G.Reg.gaps(), A.Num{ga}}, V.Cell{0n, 20, A.Num{r20}}, V.Cell{0n, 22, A.Num{r22}}, V.Cell{0n, 23, A.Num{r23}}, V.Cell{0n, 24, A.Num{r24}}, V.Cell{0n, 26, A.Num{r26}}, V.Cell{0n, 27, A.Num{r27}}, V.Cell{2n, 0, A.Num{f0}}, V.Cell{2n, 1, A.Num{f1}}, V.Cell{2n, 2, A.Num{f2}}, V.Cell{2n, 3, A.Num{f3}}]

# two: the words of the two frames of a depth. The call is at the depth 1
def Areas(+links: Nat, +two: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{True{}, Nat.add(64n, two), 4}]

def Facts(+s: U32, +two: Nat) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{Ma.Two(), A.Num{Gr.U(two)}}, V.Fact{G.Flat(), A.Num{0}}]

# the lane has no entries, no offers, no parked place and no wish, and is done with this dispatch; the mode is the one without lanes
def Sets() -> V.Facts():
  [V.Fact{Ma.Sp(), A.Num{1}}, V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Ready(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Late.var(), A.Num{0}}, V.Fact{G.Spec(), A.Num{0}}, V.Fact{G.Aged(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Early.var(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.Wish(), A.Num{0}}, V.Fact{G.Allowed(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.off()}}, V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Aside(), A.Num{0}}]

# where the other frame of the depth is
def Alt(+two: Nat) -> U32:
  U32.add(Gr.U(Nat.add(64n, two)), O.Right(Gr.U(two), 1n))

# z: the place of the code for the function
def Back(+two: Nat, +z: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32) -> R.State:
  R.State{Con{V.Fact{Ma.Next(), A.Num{U32.add(z, 1)}}, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, Sets()}}}}}}, Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920)}

# STATEMENT. tb, k, z: the words of the code that lead to the function b1: the table, its line, and the place. i and j: any other word
def Backs() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+two: Nat -> @+s: U32 -> @+n: U32 -> @+tb: U32 -> @+k: U32 -> @+z: U32 -> @+qs: U32 -> @+la: U32 -> @+pk: U32 -> @+so: U32 -> @+wk: U32 -> @+ep: U32 -> @+md: U32 -> @+gd: U32 -> @+ho: U32 -> @+ec: U32 -> @+us: U32 -> @+fu: U32 -> @+aw: U32 -> @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> @+b4: U32 -> @+b5: U32 -> @+st: U32 -> @+sa: U32 -> @+li: U32 -> @+r16: U32 -> @+r18: U32 -> @+sl: U32 -> @+ol: U32 -> @+ga: U32 -> @+r20: U32 -> @+r22: U32 -> @+r23: U32 -> @+r24: U32 -> @+r26: U32 -> @+r27: U32 -> @+f0: U32 -> @+f1: U32 -> @+f2: U32 -> @+f3: U32 -> @+i: U32 -> @+j: U32 -> {Me.Read(bs, 3, 1) == Some{tb} : Maybe<&2, U32>} -> {Me.Read(bs, 3, b1) == Some{k} : Maybe<&2, U32>} -> {Me.Read(bs, 3, U32.add(tb, U32.add(k, 42))) == Some{z} : Maybe<&2, U32>} ->
    A.Areas.fine(Areas(links, two)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, two), Areas(links, two)), vs) -> V.All(Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), Areas(links, two), s, bs) -> R.Miss(Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), Areas(links, two), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Back.go()), n, 0, 0, vs, bs), Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, Facts(s, two), bs, Areas(links, two), s, i, j)
