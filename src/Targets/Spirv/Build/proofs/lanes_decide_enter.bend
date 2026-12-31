# The pass in which a free lane takes an offer
# ============================================
#
# The code for Decide.law(enters) of ./lanes_lane.bend: the pass of stage 9 is Group.decide. A lane l > 0 with no entries finds no results; it sees where its cells start; and then ./lanes_takes_on.bend goes on, from the board
# to the end of Top.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_over_text.bend as O
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_links.bend as Ln
import ./lanes_decide_left.bend as Dl
import ./lanes_takes_on.bend as To

# what the lane has when it decides. en: its entries. pc: the pages of a piece
def Vars(+s: U32, +b: Bool, +me: U32, +pc: U32, +en: U32, +rd: U32, +lt: U32) -> V.Facts():
  Con{V.Fact{G.Ent(), Ar.Num{en}}, Con{V.Fact{G.Me(), Ar.Num{me}}, Con{V.Fact{G.Piece(), Ar.Num{pc}}, D.Facts(s, b, 0, rd, lt)}}}

# where its work starts. f: the free lanes, as the first lane said. p: the word of the pieces
def Met(+vs: List<&2, U32>, +en: U32, +f: U32, +rd: U32, +p: U32, +me: U32, +pc: U32) -> List<&2, U32>:
  Me.With(U32, Y.Met(vs, en, f, rd), G.Lo(), 0, Y.Low(p, me, pc))

# LEMMA: up to the start of the work
def start(+l: Nat, +two: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +b: Bool, +me: U32, +pc: U32, +en: U32, +rd: U32, +lt: U32, +f: U32, +p: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +r: L.Room(vs), +nz: {U32.is_ne(me, 0) == True{} : Bool},
    +hs: Bt.Vars.has(vs, G.Stage(), 9), +hp: {Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +ha: L.Has.all(V.Un(Vars(Ln.Start(l, two), b, me, pc, en, rd, lt), To.Rs(two)), vs)) -> {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == T.Code(Y.Rest(), n, Met(vs, en, f, rd, p, me, pc), bs) : Maybe<&2, Me.St>}:
  +al = {(To.read(bs, two, l, v, 64n, 64, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 65n, 65, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 66n, 66, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 67n, 67, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 68n, 68, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 69n, 69, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 70n, 70, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 71n, 71, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 72n, 72, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 73n, 73, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 74n, 74, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 75n, 75, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 76n, 76, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 77n, 77, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 78n, 78, sm, vw, {==}, {==}, {==}), (To.read(bs, two, l, v, 79n, 79, sm, vw, {==}, {==}, {==}), Unit{})))))))))))))))) : V.All(D.Words(To.Val(v, two, 64), To.Val(v, two, 65), To.Val(v, two, 66), To.Val(v, two, 67), To.Val(v, two, 68), To.Val(v, two, 69), To.Val(v, two, 70), To.Val(v, two, 71), To.Val(v, two, 72), To.Val(v, two, 73), To.Val(v, two, 74), To.Val(v, two, 75), To.Val(v, two, 76), To.Val(v, two, 77), To.Val(v, two, 78), To.Val(v, two, 79)), To.Rs(two), Ln.Start(l, two), bs)}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), n, 0, 0, vs, bs), T.Code(Y.Rest(), n, Met(vs, en, f, rd, p, me, pc), bs), Dl.nine(n, vs, bs, r, hs),
    Ds.helper()(vs, bs, Ln.Halves(two), Ln.Start(l, two), n, b, 0, rd, lt, To.Val(v, two, 64), To.Val(v, two, 65), To.Val(v, two, 66), To.Val(v, two, 67), To.Val(v, two, 68), To.Val(v, two, 69), To.Val(v, two, 70), To.Val(v, two, 71), To.Val(v, two, 72), To.Val(v, two, 73), To.Val(v, two, 74), To.Val(v, two, 75), To.Val(v, two, 76), To.Val(v, two, 77), To.Val(v, two, 78), To.Val(v, two, 79), 0, 0, 0, 0, 0, 0, 0, 0, en, me, pc, f, p, nz, hp, Inl{{==}}, Inl{{==}}, Inl{{==}}, Inl{{==}}, Inl{{==}}, Inl{{==}}, Inl{{==}}, Inl{{==}}, hf, Ln.fine(two, sm), r, ha, al))

def zero.if(q: Bool, h: {Bool.not(q) == True{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)

def not.zero(+me: U32, +nz: {U32.is_ne(me, 0) == True{} : Bool}) -> {U32.is_eq(me, 0) == False{} : Bool}:
  zero.if(U32.is_eq(me, 0), nz)

# LEMMA: the whole pass. The premises on the runs are those of To.takes, from where the work starts
def pass(+l: Nat, +two: Nat, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +us: List<&2, U32>, +ws: List<&2, U32>, +u: Mm.Buffers, +xs: List<&2, U32>, +y: Mm.Buffers, +id: Nat, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +sa: U32, +pc: U32, +en: U32, +rd: U32, +lt0: U32, +f: U32, +p: U32,
    +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_ne(me, 0) == True{} : Bool}, +r0: L.Room(vs), +hs: Bt.Vars.has(vs, G.Stage(), 9), +hp: {Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Y.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +ha0: L.Has.all(V.Un(Vars(Ln.Start(l, two), b, me, pc, en, rd, lt0), To.Rs(two)), vs), +r: L.Room(ws), +fi: Ar.Areas.fine(O.Areas(Ln.Halves(two), id)), +ba: Sc.Based(us, Ln.Start(l, two)), +ha: L.Has.all(V.Un(To.Vars(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), ws), +se: To.Seen(u, two, id, b, sa),
    +first: {T.Code(X.First(), n, Met(vs, en, f, rd, p, me, pc), bs) == T.Code(G.Enter(), n, us, bs) : Maybe<&2, Me.St>}, +enter: J.Runs(G.Enter(), us, v, ws, u), +top: J.Runs(G.Top(), Ee.Runs(ws), u, xs, y)) -> To.Ran(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), l, two, bs, xs, y):
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Code(Y.Rest(), n, Met(vs, en, f, rd, p, me, pc), bs), start(l, two, n, vs, bs, v, b, me, pc, en, rd, lt0, f, p, sm, vw, r0, nz, hs, hp, hf, ha0)) : To.Ran(_, l, two, bs, xs, y)
  To.takes(l, two, n, Met(vs, en, f, rd, p, me, pc), v, bs, us, ws, u, xs, y, id, b, me, md, lt, fl, sa, sm, vw, not.zero(me, nz), r, fi, ba, ha, se, first, enter, top)
