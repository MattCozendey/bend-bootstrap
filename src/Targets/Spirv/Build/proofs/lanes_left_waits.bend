import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start_text.bend as Wt
import ../../Machine/proofs/work_whole_text.bend as X2
import ./lanes_decide_left.bend as Dl
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_looks.bend as Lo
import ./lanes_lane_other.bend as Ot
import ./lanes_left_pass.bend as Lp
import ./lanes_left_quiet.bend as Lq
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S

# The whole pass of a lane that left, when there is no result
# ==========================================================
#
# As ./lanes_left_pass.bend. There is nothing in the record that it waits for, so it does not look at its own work: it may have none any more (N.Lane.gone of ./lanes_now.bend).

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Lp.At(l, two)

# WHAT THE LANE HAS, AND WHAT IT READS. Of the numbers hd, x and own say nothing
def Found(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Gc.And(Gc.And(Le.Enough(vs), Gc.And(Se.Small(l), {U32.is_eq(Gr.U(l), 0) == False{} : Bool})), Gc.And(L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp), vs), Gc.And(Gc.And(A.Areas.fine(Y.Areas(two)), A.Areas.fine(Lt.Areas(Y.Halves(two), o))),
        Gc.And(Dl.Told(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs), Gc.And(Lp.Board(two, l, b, bw, e, xs, vs, bs), Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), Gc.And(Gc.And(L.Yes(Nat.is_le(1n, m)), L.Yes(Nat.is_le(m, 8n))),
          Gc.And(V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), At(l, two), bs), {Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}))))))))

# THE END, in the variables and the memory. ws: before Work.start ends
def Ready(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +rv: U32, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ws => K.P2(L.Has.all(Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), ws), K.P2(L.Room(ws), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Lr.None.after(Lt.Here(Gr.U(l), w) && lf, m, b, lf, y, t), ws, Lr.None.facts(At(l, two), b, m, Gr.U(l)), bs, Lt.Areas(Y.Halves(two), o), At(l, two), wb, wj))))

def Done(i: Lp.Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Ready(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, lf, y, t, o, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), wb, wj, vs, bs)

# Its proof
# ---------

def drop(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fs: V.Facts(), +rs: A.Areas(), +ws: Xs(), h: L.Has.all(Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs), ws)) -> K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(fs, rs), ws)):
  (a, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, g)))))))))))) = h
  (a, g)

# Work.start and the end, from ws
def rest(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +rv: U32, +wb: U32, +wj: U32, +mi: R.Miss(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), At(l, two), wb, wj), +vs: Xs(), +bs: Mm.Buffers, +sa: U32, +vz: Xs(), +ws: Xs(), +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}, +e: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>},
    +rw: L.Room(ws), +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lt.Areas(Y.Halves(two), o)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +h1: L.Yes(Nat.is_le(1n, m)), +h8: L.Yes(Nat.is_le(m, 8n)), +al: V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +hk: L.Has.all(Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), ws), g: K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(Lr.None.facts(At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), ws))) -> Ready(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, lf, y, t, o, rv, wb, wj, vs, bs):
  match g:
    case Tuple{+st, Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, +more}}}}}}}:
      +fs = Lr.None.facts(At(l, two), b, m, Gr.U(l))
      +ar = Lt.Areas(Y.Halves(two), o)
      +hw2 = Lp.told(fs, ws, bs, two, l, b, w, fi, rw, a3, a4, a5, hw)
      (ws, (hk, (rw, R.ends.from(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Lr.None.after(Lt.Here(Gr.U(l), w) && lf, m, b, lf, y, t), ws, fs, bs, bs, ar, At(l, two), wb, wj, one, ({==}, {==}),
        Lr.none()(vz)(bs)(ws)(Y.Halves(two))(o)(At(l, two))(Gr.U(l))(b)(Gr.U(l))(w)(m)(lf)(y)(t)(sa)(wb)(wj)(e)(Lp.lent(Gr.U(l), ne))(h1)(h8)(hw2)(fa)(rw)(st)((a0, (a1, (a2, (a3, (a4, (a5, more)))))))(al)(re)(mi)))))

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +rv: U32, +wb: U32, +wj: U32, +mi: R.Miss(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), At(l, two), wb, wj), +vs: Xs(), +bs: Mm.Buffers, +sa: U32, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Maybe<&2, Me.St>}, +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lt.Areas(Y.Halves(two), o)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +h1: L.Yes(Nat.is_le(1n, m)), +h8: L.Yes(Nat.is_le(m, 8n)), +al: V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, q: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), Gr.U(fc))) -> Ready(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, lf, y, t, o, rv, wb, wj, vs, bs):
  match q:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{_, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      rest(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, lf, y, t, o, rv, wb, wj, mi, vs, bs, sa, vz, ws, one, e, Lp.many(vs, ws, en, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs))), en, ne, fi, fa, hw, h1, h8, al, re, hk, drop(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o), ws, hk))

# the word wj of the buffer wb is none that the lane writes
def Other(i: Lp.Words, +wb: U32, +wj: U32) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      R.Miss(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), At(l, two), wb, wj)

# LEMMA. The pass, whole
def passes(i: Lp.Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, vs, bs), mi: Other(i, wb, wj)) -> Done(i, wb, wj, vs, bs):
  match i h mi:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{+ha, Tuple{Tuple{+fi, +fa}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{Tuple{+h1, +h8}, Tuple{+al, +re}}}}}}}} +mi:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kn = Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o))
      +one = Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, lf, y, t, o, rv, wb, wj, mi, vs, bs, sa, one, en, ne, fi, fa, hw, h1, h8, al, re, Lp.quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))), bo))

# the start of the room is none of them
def Reg(i: Lp.Words) -> U32:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      U32.add(At(l, two), G.Reg.start())

def start.other(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, vs, bs)) -> Other(i, 0, Reg(i)):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{_, Tuple{_, Tuple{Tuple{_, +fa}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+al, _}}}}}}}}:
      Lr.missed(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), At(l, two), bs, fa, {==}, al, Lr.none.off(m, b, y, Me.Bit(lf), t))

def Rest.of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Lp.Rests(Gr.U(l), vs, bs)

def rests.of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, d: Done(i, 0, Reg(i), vs, bs)) -> Rest.of(i, vs, bs):
  match i d:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{+ws, Tuple{Tuple{+st, _}, Tuple{+rw, +go}}}:
      Lp.rests.from(Lr.None.after(Lt.Here(Gr.U(l), w) && lf, m, b, lf, y, t), Gr.U(l), vs, bs, ws, Lr.None.facts(At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o), At(l, two), 0, U32.add(At(l, two), G.Reg.start()), Lr.none.rested(Lt.Here(Gr.U(l), w) && lf, m, b, lf, y, t, ws, Lt.Areas(Y.Halves(two), o), rw, st), go)

# LEMMA. Run is 0 at the end of the pass
def rests(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +h: Found(i, vs, bs)) -> Rest.of(i, vs, bs):
  rests.of(i, vs, bs, passes(i, 0, Reg(i), vs, bs, h, start.other(i, vs, bs, h)))
