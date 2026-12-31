import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_whole_text.bend as X2
import ./lanes_kept_same.bend as Ks
import ./lanes_left_again.bend as La
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waits.bend as Lw

# What a lane that left reads, before it saved what it keeps
# ==========================================================
#
# The state of Decides (./lanes_lane.bend) is that after Kept.code, in the buffers cs. The lane reads the buffers before it, bs, and all words are the same there (./lanes_kept_same.bend).

def Xs() -> Data:
  List<&2, U32>

def all(ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: V.All(ps, rs, s, cs)) -> V.All(ps, rs, s, bs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{Tuple{+a, +b}, more}:
      ((Ks.read(bs, cs, A.Buf(rs, r), A.Addr(rs, s, r, q), A.Real(v, rs), k, a), b), all(rest, rs, s, bs, cs, k, more))

def told(+b: Bool, +fc: U32, +i: Nat, +r: U32, +p: U32, +v: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: D.Told(cs, b, fc, i, r, p, v)) -> D.Told(bs, b, fc, i, r, p, v):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{+a}:
      Inr{Ks.read(bs, cs, 1, U32.add(O.Right(r, 2n), U32.add(2, Me.Bit(b))), v, k, a)}

def slot(+two: Nat, +l: Nat, +i: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: Bt.Slot.is(cs, two, l, i, x)) -> Bt.Slot.is(bs, two, l, i, x):
  Ks.read(bs, cs, 0, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), x, k, h)

def shown(xs: Xs(), +l: Nat, +two: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: Bt.Shown(xs, l, cs, two, b, e)) -> Bt.Shown(xs, l, bs, two, b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+w, Tuple{+a, +c}}, more}:
      ((w, (slot(two, l, Bt.Place(b, 0n), w, bs, cs, k, a), c)), shown(rest, 1n+l, two, b, e, bs, cs, k, more))

def board(+two: Nat, +l: Nat, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: Lp.Board(two, l, b, bw, e, xs, vs, cs)) -> Lp.Board(two, l, b, bw, e, xs, vs, bs):
  match h:
    case Tuple{+w, Inl{+z}}:
      (slot(two, l, Bt.Place(b, 0n), bw, bs, cs, k, w), Inl{z})
    case Tuple{+w, Inr{Tuple{+n, Tuple{Tuple{+s, +r}, Tuple{+sh, +q}}}}}:
      (slot(two, l, Bt.Place(b, 0n), bw, bs, cs, k, w), Inr{(n, ((slot(two, l, 47n, e, bs, cs, k, s), r), (shown(xs, 0n, two, b, e, bs, cs, k, sh), q)))})

# LEMMAS. There is no result
def waits(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: Lw.Found(i, vs, cs)) -> Lw.Found(i, vs, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{+h1, Tuple{+ha, Tuple{+fi, Tuple{Tuple{+hp, Tuple{+hf, Tuple{+al, Tuple{+t0, Tuple{+t1, Tuple{+t2, Tuple{+t3, Tuple{+t4, Tuple{+t5, Tuple{+t6, +t7}}}}}}}}}}, Tuple{+bo, Tuple{+hw, Tuple{+h8, Tuple{+wo, +rs}}}}}}}}:
      (h1, (ha, (fi, ((Ks.read(bs, cs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b), p, k, hp), (Ks.read(bs, cs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b), f, k, hf), (all(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(Y.Halves(two)), Lp.At(l, two), bs, cs, k, al), (told(b, Gr.U(fc), 0n, r0, p0, v0, bs, cs, k, t0), (told(b, Gr.U(fc), 1n, r1, p1, v1, bs, cs, k, t1), (told(b, Gr.U(fc), 2n, r2, p2, v2, bs, cs, k, t2), (told(b, Gr.U(fc), 3n, r3, p3, v3, bs, cs, k, t3), (told(b, Gr.U(fc), 4n, r4, p4, v4, bs, cs, k, t4), (told(b, Gr.U(fc), 5n, r5, p5, v5, bs, cs, k, t5), (told(b, Gr.U(fc), 6n, r6, p6, v6, bs, cs, k, t6), told(b, Gr.U(fc), 7n, r7, p7, v7, bs, cs, k, t7))))))))))), (board(two, l, b, bw, e, xs, vs, bs, cs, k, bo), (Ks.read(bs, cs, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.width(), Me.Bit(b))), w, k, hw), (h8, (all(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lp.At(l, two), bs, cs, k, wo), Ks.read(bs, cs, 0, U32.add(Lp.At(l, two), G.Reg.start()), sa, k, rs)))))))))

# there is one, and nobody needs the own work
def rests(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: Lp.Found(i, vs, cs)) -> Lp.Found(i, vs, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{+h1, Tuple{+ha, Tuple{+fi, Tuple{Tuple{+hp, Tuple{+hf, Tuple{+al, Tuple{+t0, Tuple{+t1, Tuple{+t2, Tuple{+t3, Tuple{+t4, Tuple{+t5, Tuple{+t6, +t7}}}}}}}}}}, Tuple{+bo, Tuple{+hw, Tuple{+h8, Tuple{+wo, +rs}}}}}}}}:
      (h1, (ha, (fi, ((Ks.read(bs, cs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b), p, k, hp), (Ks.read(bs, cs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b), f, k, hf), (all(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(Y.Halves(two)), Lp.At(l, two), bs, cs, k, al), (told(b, Gr.U(fc), 0n, r0, p0, v0, bs, cs, k, t0), (told(b, Gr.U(fc), 1n, r1, p1, v1, bs, cs, k, t1), (told(b, Gr.U(fc), 2n, r2, p2, v2, bs, cs, k, t2), (told(b, Gr.U(fc), 3n, r3, p3, v3, bs, cs, k, t3), (told(b, Gr.U(fc), 4n, r4, p4, v4, bs, cs, k, t4), (told(b, Gr.U(fc), 5n, r5, p5, v5, bs, cs, k, t5), (told(b, Gr.U(fc), 6n, r6, p6, v6, bs, cs, k, t6), told(b, Gr.U(fc), 7n, r7, p7, v7, bs, cs, k, t7))))))))))), (board(two, l, b, bw, e, xs, vs, bs, cs, k, bo), (Ks.read(bs, cs, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.width(), Me.Bit(b))), w, k, hw), (h8, (all(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), bs, cs, k, wo), Ks.read(bs, cs, 0, U32.add(Lp.At(l, two), G.Reg.start()), sa, k, rs)))))))))

# there is one, and the lane works again
def works(i: Lp.Words, j: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Ks.Same(bs, cs), h: La.Found(i, j, vs, cs)) -> La.Found(i, j, vs, bs):
  match i j h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} La.Tops{+a, +o0, +o1, +wa, +ph} Tuple{+h1, Tuple{+ha, Tuple{+fi, Tuple{Tuple{+hp, Tuple{+hf, Tuple{+al, Tuple{+t0, Tuple{+t1, Tuple{+t2, Tuple{+t3, Tuple{+t4, Tuple{+t5, Tuple{+t6, +t7}}}}}}}}}}, Tuple{+bo, Tuple{+hw, Tuple{+h8, Tuple{+wo, Tuple{+rs, Tuple{+s0, +tw}}}}}}}}}}:
      (h1, (ha, (fi, ((Ks.read(bs, cs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b), p, k, hp), (Ks.read(bs, cs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b), f, k, hf), (all(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), D.Areas(Y.Halves(two)), Lp.At(l, two), bs, cs, k, al), (told(b, Gr.U(fc), 0n, r0, p0, v0, bs, cs, k, t0), (told(b, Gr.U(fc), 1n, r1, p1, v1, bs, cs, k, t1), (told(b, Gr.U(fc), 2n, r2, p2, v2, bs, cs, k, t2), (told(b, Gr.U(fc), 3n, r3, p3, v3, bs, cs, k, t3), (told(b, Gr.U(fc), 4n, r4, p4, v4, bs, cs, k, t4), (told(b, Gr.U(fc), 5n, r5, p5, v5, bs, cs, k, t5), (told(b, Gr.U(fc), 6n, r6, p6, v6, bs, cs, k, t6), told(b, Gr.U(fc), 7n, r7, p7, v7, bs, cs, k, t7))))))))))), (board(two, l, b, bw, e, xs, vs, bs, cs, k, bo), (Ks.read(bs, cs, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.width(), Me.Bit(b))), w, k, hw), (h8, (all(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), Lg.Rs(Y.Halves(two), o, own), Lp.At(l, two), bs, cs, k, wo), (Ks.read(bs, cs, 0, U32.add(Lp.At(l, two), G.Reg.start()), sa, k, rs), (s0, all(To.Words(m, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), Lp.At(l, two), bs, cs, k, tw)))))))))))
