import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ./cells.bend as C
import ./stores.bend as Sx
import ./writes.bend as Wr
import ./back_text.bend as Y

# The program goes back to its checkpoint, and has flat arrays
# ============================================================
#
# As back_text.bend, but the program made arrays since the checkpoint, where it has none. So the words that say which arrays there are start again: 0 to 13 of the buffer of the arrays, but not 2 and 3, which
# say how much memory they have: the host gave that, and it stays.

# the words that get 0, the last one first
def Zeros() -> Sx.Stores():
  [Sx.Store{2, 13, 0}, Sx.Store{2, 12, 0}, Sx.Store{2, 11, 0}, Sx.Store{2, 10, 0}, Sx.Store{2, 9, 0}, Sx.Store{2, 8, 0}, Sx.Store{2, 7, 0}, Sx.Store{2, 6, 0}, Sx.Store{2, 5, 0}, Sx.Store{2, 4, 0}, Sx.Store{2, 1, 0}, Sx.Store{2, 0, 0}]

# cs has no array, and as much memory for them as bs
def Clean(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  K.P2({Me.Read(cs, 2, 0) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 1) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 4) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 5) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 6) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 7) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 8) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 9) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 10) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 11) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 12) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 13) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 2) == Me.Read(bs, 2, 2) : Maybe<&2, U32>}, K.P2({Me.Read(cs, 2, 3) == Me.Read(bs, 2, 3) : Maybe<&2, U32>}, {Wr.Size(cs, 2) == Wr.Size(bs, 2) : Maybe<&2, U32>}))))))))))))))

def Facts(+s: U32, +two: Nat) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{Ma.Two(), A.Num{Gr.U(two)}}, V.Fact{G.Flat(), A.Num{1}}]

def Sets() -> V.Facts():
  [V.Fact{Ma.Sp(), A.Num{1}}, V.Fact{G.Flat(), A.Num{0}}, V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Ready(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Late.var(), A.Num{0}}, V.Fact{G.Spec(), A.Num{0}}, V.Fact{G.Aged(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Early.var(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.Wish(), A.Num{0}}, V.Fact{G.Allowed(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.off()}}, V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Aside(), A.Num{0}}]

def Back(+two: Nat, +z: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32) -> R.State:
  R.State{Con{V.Fact{Ma.Next(), A.Num{U32.add(z, 1)}}, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, Sets()}}}}}}, Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920)}

def Ends(+m: Maybe<&2, Me.St>, z: R.State, +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32) -> Data:
  match z:
    case R.State{+us, +ps}:
      Sigma<&2, &2, Mm.Buffers, cs => K.P2({m == Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}} : Maybe<&2, Me.St>}, K.P2(R.Sure(us, vs, fs, ps, cs, rs, s), K.P2(R.Miss(ps, rs, s, b, j), K.P2(C.Kept(bs, cs, b, j), Clean(bs, cs)))))>

# STATEMENT. As in back_text.bend. az: how many words the buffer of the arrays has. i and j: any other word
def Backs() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+two: Nat -> @+s: U32 -> @+n: U32 -> @+tb: U32 -> @+k: U32 -> @+z: U32 -> @+qs: U32 -> @+la: U32 -> @+pk: U32 -> @+so: U32 -> @+wk: U32 -> @+ep: U32 -> @+md: U32 -> @+gd: U32 -> @+ho: U32 -> @+ec: U32 -> @+us: U32 -> @+fu: U32 -> @+aw: U32 -> @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> @+b4: U32 -> @+b5: U32 -> @+st: U32 -> @+sa: U32 -> @+li: U32 -> @+r16: U32 -> @+r18: U32 -> @+sl: U32 -> @+ol: U32 -> @+ga: U32 -> @+r20: U32 -> @+r22: U32 -> @+r23: U32 -> @+r24: U32 -> @+r26: U32 -> @+r27: U32 -> @+f0: U32 -> @+f1: U32 -> @+f2: U32 -> @+f3: U32 -> @+i: U32 -> @+j: U32 -> @+az: U32 -> {Me.Read(bs, 3, 1) == Some{tb} : Maybe<&2, U32>} -> {Me.Read(bs, 3, b1) == Some{k} : Maybe<&2, U32>} -> {Me.Read(bs, 3, U32.add(tb, U32.add(k, 42))) == Some{z} : Maybe<&2, U32>} -> {Wr.Size(bs, 2) == Some{az} : Maybe<&2, U32>} -> {U32.is_lt(13, az) == True{} : Bool} -> {Sx.Not(Zeros(), i, j) == True{} : Bool} ->
    A.Areas.fine(Y.Areas(links, two)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, two), Y.Areas(links, two)), vs) -> V.All(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), Y.Areas(links, two), s, bs) -> R.Miss(Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), Y.Areas(links, two), s, i, j) ->
      Ends(Me.Code.run(G.Group.slice(G.Back.go()), n, 0, 0, vs, bs), Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, Facts(s, two), bs, Y.Areas(links, two), s, i, j)
