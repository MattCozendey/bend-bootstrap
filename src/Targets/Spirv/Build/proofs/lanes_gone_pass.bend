# The pass of a lane that left, and whose own work nobody needs
# =============================================================
#
# As ./lanes_back_pass.bend, for a lane that hears of its offer while the record of its own work says that nobody waits for it. LEMMA gone: the pass ends with Run 0 and Fail 1. It writes 5 at the link 17, and each other word of control and of the cells is
# as it was. The save that follows gives the own work back.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_whole_text.bend as X2
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_decide_left.bend as Dl
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_pass.bend as Lp
import ./lanes_left_quiet.bend as Lq
import ./lanes_left_same.bend as Ls
import ./lanes_rests_known.bend as Rk
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns


def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# The variables
# -------------

# what is known before the end: as Then of ./lanes_left_pass.bend, and how many variables there are
def Kn(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +vs: Xs()) -> L.Sets():
  Con{L.Known{G.Vars(), Ns.D(vs, G.Vars())}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own))}

# what the state after it speaks of
def Stay(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +rv: U32, +vs: Xs()) -> L.Sets():
  L.And.more(Lv.Where(l, two, tn), L.And.more(Rk.Lent(l, b, p), [L.Known{G.Ready(), rv}, L.Known{G.Fc(), Gr.U(fc)}, L.Known{G.Vars(), Ns.D(vs, G.Vars())}]))

def sort(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +vs: Xs(), +ws: Xs(), hf: Bt.Vars.has(ws, G.Fc(), Gr.U(fc)), h: L.Has.all(Kn(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, vs), ws)) -> L.Has.all(Stay(l, two, tn, b, p, fc, rv, vs), ws):
  match h:
    case Tuple{+va, Tuple{_, Tuple{+lo, Tuple{+rd1, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ht, Tuple{+h2, Tuple{+on, Tuple{+md, Tuple{+pc, Tuple{_, Tuple{+me, Tuple{+re, Tuple{+ba, Tuple{+bk, Tuple{+as, _}}}}}}}}}}}}}}}}}}}:
      (me, (ba, (ht, (h2, ((%Fs.rel(two) : Bt.Vars.has(ws, G.Rel(), _); re), (on, (bk, (md, (as, (pc, (lo, (rd1, (hf, (va, Unit{}))))))))))))))

def drop(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +vs: Xs(), +ws: Xs(), h: L.Has.all(Kn(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, vs), ws)) -> L.Has.all(Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws):
  match h:
    case Tuple{_, r}:
      r

# The end of the pass, before it is known what it says
# ----------------------------------------------------

def Ending(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ws => Gc.And(Gc.And(L.Room(ws), L.Has.all(Stay(l, two, tn, b, p, fc, rv, vs), ws)), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj)))

def rest(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +sa: U32, +rv: U32, +wb: U32, +wj: U32, +mi: R.Miss(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj), +vs: Xs(), +bs: Mm.Buffers, +vz: Xs(), +ws: Xs(), +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}, +e: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, bs}} : Out()},
    +rw: L.Room(ws), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +ft: X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), +wt: Lr.Waits(hd, x),
    +al: V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), bs), +rs: {Me.Read(bs, 0, U32.add(Lp.At(l, two), G.Reg.start())) == Some{sa} : Mu()}, +hk: L.Has.all(Stay(l, two, tn, b, p, fc, rv, vs), ws), g: K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws))) -> Ending(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, wb, wj, vs, bs):
  match g:
    case Tuple{+st, Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +more}}}}}}:
      +hw2 = Lp.told(X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), ws, bs, two, l, b, w, fi, rw, a2, a3, a4, hw)
      (ws, ((rw, hk), R.ends.from(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), bs, bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj, one, ({==}, {==}),
        Lr.left()(vz)(bs)(ws)(Y.Halves(two))(o)(own)(Lp.At(l, two))(Gr.U(l))(b)(Gr.U(l))(w)(m)(hd)(lf)(y)(t)(x)(sa)(wb)(wj)(e)(Lp.lent(Gr.U(l), ne))(ft)(wt)(hw2)(fa)(rw)(st)((a0, (a1, (a2, (a3, (a4, more))))))(al)(rs)(mi))))

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +sa: U32, +rv: U32, +wb: U32, +wj: U32, +mi: R.Miss(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj), +vs: Xs(), +bs: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Out()},
    +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +ft: X2.Fits(X2.Does.left{m, hd, lf, y, t, x}), +wt: Lr.Waits(hd, x),
    +al: V.All(X2.Words(X2.Does.left{m, hd, lf, y, t, x}, b), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), bs), +rs: {Me.Read(bs, 0, U32.add(Lp.At(l, two), G.Reg.start())) == Some{sa} : Mu()}, q: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Kn(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, vs), Gr.U(fc))) -> Ending(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, wb, wj, vs, bs):
  match q:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      rest(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, sa, rv, wb, wj, mi, vs, bs, vz, ws, one, e, Lp.many(vs, ws, en, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs))), ne, fi, fa, hw, ft, wt, al, rs, sort(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, vs, ws, hf, hk),
        Lp.drop(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), ws, drop(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, vs, ws, hk)))

def Ended(i: Lp.Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Ending(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), wb, wj, vs, bs)

# LEMMA. wj of the buffer wb: any word that the pass does not read among those it writes
def passes(i: Lp.Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), h: Lp.Found(i, vs, bs), mi: Lp.Other(i, wb, wj)) -> Ended(i, wb, wj, vs, bs):
  match i h mi:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{+ha, Tuple{Tuple{+fi, +fa}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{Tuple{+ft, +wt}, Tuple{+al, +rs}}}}}}}} +mi:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kn = Kn(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, rv, vs)
      +one = Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, sa, rv, wb, wj, mi, vs, bs, one, en, ne, fi, fa, hw, ft, wt, al, rs, Lp.quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (hv, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))), bo))

# What it says
# ------------

# it hears, and nobody needs its own work
def Gone(i: Lp.Words) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Gc.And(Lg.Now(hd), {U32.is_ne(x, 0) == True{} : Bool})

def Ends3(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs()) -> Data:
  R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), R.State{[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Fail(), A.Num{1}}, V.Fact{G.T(), A.Ptr{2n, 0}}], X2.Both(m, b, 5, Lt.Heard.word(hd), y, Me.Bit(lf), t, x)}, ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj)

def over(two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), no: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}, h: R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), X2.Left(m, b, hd, Gr.U(l), w, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj)) -> Ends3(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, wb, wj, vs, bs, ws):
  match hd no h:
    case Lt.Heard.none{} no h:
      Empty.absurd(Ends3(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, Lt.Heard.none{}, lf, y, t, x, o, own, wb, wj, vs, bs, ws), no)
    case Lt.Heard.value{} _ h:
      (%nx : R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), X2.Worked(_, m, b, 2, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, Lt.Heard.value{}, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, Lt.Heard.value{}, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj); h)
    case Lt.Heard.never{} _ h:
      (%nx : R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), X2.Worked(_, m, b, 3, lf, y, t, x), ws, X2.Facts(X2.Does.left{m, Lt.Heard.never{}, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, Lt.Heard.never{}, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), wb, wj); h)

def Lane(i: Lp.Words) -> Nat:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      l

def Twos(i: Lp.Words) -> Nat:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      two

def Ran(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers) -> Data:
  {Me.Code.run(Pa.Pass(), Gr.U(Lane(i)), 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Out()}

# the words that it reads, when the link 17 is d
def Known(i: Lp.Words, +d: U32, +cs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      V.All(X2.Both(m, b, d, Lt.Heard.word(hd), y, Me.Bit(lf), t, x), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), cs)

def Vars(i: Lp.Words, +vs: Xs(), +ys: Xs()) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Gc.And(L.Has.all(Stay(l, two, tn, b, p, fc, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), vs), ys), Gc.And(Bt.Vars.has(ys, Ma.Run(), 0), Bt.Vars.has(ys, G.Fail(), 1)))

def Got(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And(Ran(i, vs, bs, ys, cs), Gc.And(Known(i, 5, cs), Vars(i, vs, ys)))))

def before(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Lp.Found(i, vs, bs)) -> Known(i, 4, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{al, _}}}}}}}}:
      al

def Three() -> V.Facts():
  [V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Fail(), A.Num{1}}, V.Fact{G.T(), A.Ptr{2n, 0}}]

def vars(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +vs: Xs(), +ws: Xs(), +r: L.Room(ws), +h: L.Has.all(Stay(l, two, tn, b, p, fc, rv, vs), ws)) -> Gc.And(L.Has.all(Stay(l, two, tn, b, p, fc, rv, vs), L.Puts(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws)), Gc.And(Bt.Vars.has(L.Puts(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), Ma.Run(), 0), Bt.Vars.has(L.Puts(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), G.Fail(), 1))):
  (L.keep(Stay(l, two, tn, b, p, fc, rv, vs), V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), [Ma.Run(), G.Fail(), G.T()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))),
    (L.knows(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws, Ma.Run(), 0, r, {==}, {==}), L.knows(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws, G.Fail(), 1, r, {==}, {==})))

def got.end(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +o: Nat, +own: Nat, +rv: U32, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +va: Gc.And(L.Has.all(Stay(l, two, tn, b, p, fc, rv, vs), L.Puts(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws)), Gc.And(Bt.Vars.has(L.Puts(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), Ma.Run(), 0), Bt.Vars.has(L.Puts(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), G.Fail(), 1))), h: Ends3(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, wb, wj, vs, bs, ws)) ->
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Out()}, Gc.And(V.All(X2.Both(m, b, 5, Lt.Heard.word(hd), y, Me.Bit(lf), t, x), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), cs), Gc.And(L.Has.all(Stay(l, two, tn, b, p, fc, rv, vs), ys), Gc.And(Bt.Vars.has(ys, Ma.Run(), 0), Bt.Vars.has(ys, G.Fail(), 1))))))):
  match h:
    case Tuple{+cs, Tuple{+go, Tuple{Tuple{_, Tuple{_, Tuple{_, +al}}}, _}}}:
      (L.Puts(V.Un(Three(), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own)), ws), (cs, (go, (al, va))))

def got.of(i: Lp.Words, +wb: U32, +wj: U32, +vs: Xs(), +bs: Mm.Buffers, g: Gone(i), h: Ended(i, wb, wj, vs, bs)) -> Got(i, vs, bs):
  match i g h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{+no, +nx} Tuple{+ws, Tuple{Tuple{+r, +hk}, +en}}:
      got.end(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), wb, wj, vs, bs, ws, vars(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), vs, ws, r, hk), over(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, wb, wj, vs, bs, ws, no, nx, en))

# LEMMA
def got(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +g: Gone(i), +h: Lp.Found(i, vs, bs)) -> Got(i, vs, bs):
  got.of(i, 0, Lp.Reg(i), vs, bs, g, passes(i, 0, Lp.Reg(i), vs, bs, hv, h, Lp.start.other(i, vs, bs, h)))

# The words
# ---------

def kept.of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +c: U32, +q: U32, g: Gone(i), go: Ran(i, vs, bs, ys, cs), h: Ended(i, c, q, vs, bs)) -> Ls.Stays(bs, cs, c, q):
  match i g go h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{+no, +nx} +go Tuple{+ws, Tuple{_, +en}}:
      +e3 = over(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, hd, lf, y, t, x, o, own, c, q, vs, bs, ws, no, nx, en)
      Ls.kept(bs, cs, c, q, Ls.snd(V.All(X2.Both(m, b, 5, Lt.Heard.word(hd), y, Me.Bit(lf), t, x), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), cs), C.Kept(bs, cs, c, q), Ls.ends(Three(), X2.Both(m, b, 5, Lt.Heard.word(hd), y, Me.Bit(lf), t, x), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), ws, X2.Facts(X2.Does.left{m, hd, lf, y, t, x}, Lp.At(l, two), b, Gr.U(l), 0, 0, 0), bs, X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), c, q, ys, cs, go, e3)))

# the address of the link 17, as the pass has it
def At17(+two: Nat, +l: Nat) -> U32:
  A.Addr(Lg.Rs(Y.Halves(two), 0n, 0n), Lp.At(l, two), 1n, 17)

def each.of(i: Lp.Words, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +q: U32, k: Lp.Other(i, c, q) -> Ls.Stays(bs, cs, c, q), h: Known(i, 4, bs), g: Known(i, 5, cs), +ap: {W.Apart(0, At17(Twos(i), Lane(i)), c, q) == True{} : Bool}) -> Ls.Stays(bs, cs, c, q):
  match i k h g ap:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} k Tuple{_, +h} Tuple{_, +g} +ap:
      Ls.word(Lg.Others(m, b, Lt.Heard.word(hd), lf, y, t, x), X2.Areas(X2.Does.left{m, hd, lf, y, t, x}, Y.Halves(two), o, own), Lp.At(l, two), bs, cs, c, q, mi => k((ap, mi)), h, g)

# LEMMA. Each word but the link 17
def each(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers, +c: U32, +q: U32, +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +gn: Gone(i), +h: Lp.Found(i, vs, bs), +go: Ran(i, vs, bs, ys, cs), +kn: Known(i, 5, cs), +ap: {W.Apart(0, At17(Twos(i), Lane(i)), c, q) == True{} : Bool}) -> Ls.Stays(bs, cs, c, q):
  each.of(i, bs, cs, c, q, mi => kept.of(i, vs, bs, ys, cs, c, q, gn, go, passes(i, c, q, vs, bs, hv, h, mi)), before(i, vs, bs, h), kn, ap)
