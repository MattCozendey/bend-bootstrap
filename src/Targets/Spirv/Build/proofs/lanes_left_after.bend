# After.law of a lane that left
# =============================
#
# LAW after: After.law of ./lanes_left_law.bend from the three premises of ./lanes_left_case.bend. As ./lanes_left_read_law.bend, but the state stays opened to the end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_bridge.bend as Br
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_board.bend as Lb
import ./lanes_left_case.bend as Ca
import ./lanes_left_decided.bend as De
import ./lanes_left_facts.bend as Fa
import ./lanes_left_given.bend as Gv
import ./lanes_left_law.bend as Ll
import ./lanes_left_read_law.bend as Rl
import ./lanes_left_shared.bend as Sh
import ./lanes_left_way.bend as Lw
import ./lanes_left_ways_join.bend as Lj
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_ready_save.bend as Sv
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_on.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_went.bend as We

def Xs() -> Data:
  List<&2, U32>

# The links of the lane, in the memory of the state
def says(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v))) -> Lh.Says(cs, N.Prog.two(g), 1n+k):
  Sh.link(N.Prog.two(g), 1n+k, bs, cs, 17n, 17, 4, Rl.small(N.Prog.two(g), wd, bs, gv), K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), {==}, {==}, vx, sa)

def seen(+two: Nat, +l: Nat, +cs: Mm.Buffers, h: Ca.Right(two, l, cs)) -> Hp.Ex(Mm.Buffers, v => S.View.of(cs, l, two, v)):
  match h:
    case Tuple{+v, Tuple{+vw, _}}:
      (v, vw)

def pre(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +b: Bool, +cl: S.Cells, +ri: Ca.Right(N.Prog.two(g), 1n+k, cs), +re: Rd.State(a, g, cl, cs), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl):
  +two = N.Prog.two(g)
  ((Qs.room(d, two, wd, bs, fi), (l64, (tw, (ep, (kn, rs))))), (ho, ((Rl.small(two, wd, bs, gv), ((Lj.whole(two, wd, bs, cs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv), K.p2.snd(M.Whole(bs, 1), Gc.Le(wd, 64n), Wn.whole.of(d, two, wd, bs, fi))), (says(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, seen(two, 1n+k, cs, ri)), re))), mo)))

# All lanes work in this epoch
# ----------------------------

def on(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +cl: S.Cells, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: Wz.Mid.on(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs, cl), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, Tuple{Tuple{+ot, +mr}, Tuple{Tuple{+rn, +dl}, +fb}}}}}}:
      +two = N.Prog.two(g)
      +ri = {Ca.one(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, N.All.tasks(a), cl, cs, p, n, z, l64, ot) : Ca.Right(two, 1n+k, cs)}
      Ca.split(stay, gives, back, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl, tn, pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, rs, fi, ho, True{}, cl, ri, Ca.state(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, Lj.whole(two, wd, bs, cs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv), ot), (m0, (p, (n, (z, ((ot, mr), ((rn, dl), fb))))))), ri,
        Lj.reads(Some{j}, g, q, s, c, e, wd, k, w0, a, N.All.tasks(a), cl, cs, p, n, z, tn, vs, bs, hw, l64, n64, Rl.small(two, wd, bs, gv), K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv, dc, sy, sa, ep, rd, (Inl{{==}}, (ot, rn))), m)

# The first lane has begun a new one
# ----------------------------------

def off(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, +cl: S.Cells, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: Wz.Mid.off(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs, cl), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+p, Tuple{+n, Tuple{+z, Tuple{_, Tuple{+ot, Tuple{Tuple{+bk, +bq}, Tuple{Tuple{+rn, Tuple{+dl, +op}}, Tuple{+st, Tuple{+er, Tuple{+ft, Tuple{+ba, Tuple{+lt, +ls}}}}}}}}}}}}:
      +two = N.Prog.two(g)
      +ri = {Ca.one(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, l64, ot) : Ca.Right(two, 1n+k, cs)}
      Ca.split(stay, gives, back, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, False{}, cl, tn, pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, rs, fi, ho, False{}, cl, ri, Ca.state(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, Lj.whole(two, wd, bs, cs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv), ot),
          (p, (n, (z, (ot, ((rn, dl), (((bk, bq), ft), (op, (st, (er, (ba, (lt, ls)))))))))))), ri,
        Lj.reads(None{}, g, q, s, c, e, wd, k, w0, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, tn, vs, bs, hw, l64, n64, Rl.small(two, wd, bs, gv), K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv, dc, sy, sa, ep, rd, (Inr{({==}, Rl.once(None{}, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, ot))}, (ot, rn))), m)

def modes(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +tn: U32, +cs: Mm.Buffers, wc: Wz.Cells(), +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +tw: Sv.Twin(cs, bs), +gv: Gv.Given(N.Prog.two(g), wd, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +fi: M.Fits(d, N.Prog.two(g), wd, bs), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: Wz.Mid.cells(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, wc, cs):
  match wc h:
    case Some{+cl} Inl{+x}:
      on(stay, gives, back, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, cl, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, rs, fi, ho, x, m)
    case Some{+cl} Inr{+x}:
      off(stay, gives, back, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, cl, hw, l64, n64, tw, gv, dc, sy, sa, ep, rd, kn, rs, fi, ho, x, m)
    case None{} +x:
      Empty.absurd(Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, None{}, cs), Rl.stop(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, hw, l64, n64, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), gv, dc, sy, sa, ep, rd, x))

# From Decides
# ------------

def given(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +l64: Gc.Le(2n+k, 64n), +gv: Gv.Given(N.Prog.two(g), wd, bs), +bd: La.Boarded(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +ec: La.Echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +y: Me.St, +wc: Wz.Cells(), +run: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>},
  +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +fi: M.Fits(d, N.Prog.two(g), wd, bs), h: De.Start(k, N.Prog.two(g), Bool.not(c), vs, bs), wi: Wz.Mid(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, C.St.bs(y)), +nr: We.Near(most, j), +si: La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), C.St.bs(y)), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, wc, C.St.bs(y)):
  match h wi:
    case Tuple{+tn, Tuple{+dc, Tuple{+sy, +sa}}} Tuple{Tuple{+md, Inr{Tuple{+qs, +ak}}}, Tuple{+n64, +ld}}:
      +cs = {C.St.bs(y) : Mm.Buffers}
      +tw = {(Rl.same(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, y, dc, sa, run), Sv.shared(Gr.U(1n+k), vs, bs, y, run)) : Sv.Twin(cs, bs)}
      modes(stay, gives, back, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, tn, cs, wc, hw, l64, n64, tw, gv, dc, sy, sa, ep, Sh.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, bd), kn, rs, fi, ((hw, n64), (fi, (tw, (ec, (ep, (nr, (si, (ld, (qs, ak))))))))), md, m)
    case _ Tuple{Tuple{_, Inl{+no}}, _}:
      K.ft(Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, wc, C.St.bs(y)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, no)))

def Hh(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a, j, us}

# what is read twice, for some cells. u: what the lane has saved
def Given(+wc: Wz.Cells(), +h: La.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And({La.Way.of(h, x) == La.Way.leaves{} : La.Way}, Wz.Decides(wc, h, x, u))

def lane(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd), h: Given(wc, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs}, u), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ca.Run(Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), vs, bs, wc, C.St.bs(u)):
  match l le h:
    case 0n _ Tuple{+way, Tuple{Tuple{_, Tuple{+kn, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ft, _}}}}}}}, _}}:
      +hh = {Hh(g, q, s, Me.Bit(c), e, wd, d, 0n, w0, most, a, j, us) : La.Here}
      Empty.absurd(Ca.Run(hh, vs, bs, wc, C.St.bs(u)), Rl.none.of(hh, vs, bs, N.Prog.two(g), wd, {==}, Lv.room(hh, Me.St{vs, bs}, kn), way, Rl.fixed(hh, Me.St{vs, bs}, kn), Gv.given(d, N.Prog.two(g), wd, bs, ft)))
    case 1n+(+k) +le Tuple{+way, Tuple{Tuple{Tuple{+st, Tuple{+ru, +fr}}, Tuple{+kn, Tuple{+lo, Tuple{+bd, Tuple{+ec, Tuple{+ep, Tuple{+ft, _}}}}}}}, Tuple{+run, Tuple{+wi, Tuple{+nr, +si}}}}}:
      +gv = Gv.given(d, N.Prog.two(g), wd, bs, ft)
      +l64 = {K.le.trans(2n+k, wd, 64n, le, Rl.width(N.Prog.two(g), wd, bs, gv)) : Gc.Le(2n+k, 64n)}
      given(stay, gives, back, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, le, l64, gv, bd, ec, ep, u, wc, run, kn, K.p2.fst(Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), Gc.And(La.Stays(La.Fresh.code(), Gr.U(1n+k), Me.St{vs, bs}), La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs})), fr), ft, De.start(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, l64, gv, way, st, ru, fr, kn, lo, ep), wi, nr, si, m)

def Both(+wc: Wz.Cells(), +h: La.Here, +x: Me.St, +u: Me.St) -> Type:
  Given(wc, h, x, u) & N.Means(La.Here.t(h), La.Here.a(h))

def both(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd), h: Both(wc, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs}, u)) -> Ca.Run(Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), vs, bs, wc, C.St.bs(u)):
  match h:
    case Tuple{x, m}:
      lane(stay, gives, back, g, q, s, c, e, wd, d, l, w0, most, a, j, us, vs, bs, u, wc, le, x, m)

def go(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law(), h: La.Here, x: Me.St, +u: Me.St, +wc: Wz.Cells(), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +k: Given(wc, h, x, u), m: N.Means(La.Here.t(h), La.Here.a(h))) -> Ca.Run(h, C.St.vs(x), C.St.bs(x), wc, C.St.bs(u)):
  match h x le k m:
    case La.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +us} Me.St{+vs, +bs} +le Tuple{+way, +sn} m:
      +c = U32.is_eq(r, 1)
      +hh = {Hh(g, q, s, r, e, w, d, l, w0, most, a, j, us) : La.Here}
      +er = {Br.bit.of(r, Rl.banks(hh, Me.St{vs, bs}, g, q, s, r, e, w, {==}, Ll.seen(hh, Me.St{vs, bs}, u, wc, sn))) : {Me.Bit(c) == r : U32}}
      %er : Ca.Run(Hh(g, q, s, _, e, w, d, l, w0, most, a, j, us), vs, bs, wc, C.St.bs(u))
      both(stay, gives, back, g, q, s, c, e, w, d, l, w0, most, a, j, us, vs, bs, u, wc, le, (%Equal.sym(U32, Me.Bit(c), r, er) : Both(wc, Hh(g, q, s, _, e, w, d, l, w0, most, a, j, us), Me.St{vs, bs}, u); ((way, sn), m)))

def run(x: Me.St, +h: La.Here, +wc: Wz.Cells(), +u0: Mm.Buffers, r: Ca.Run(h, C.St.vs(x), C.St.bs(x), wc, u0), +y: Me.St, e: {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, +q: Bool, v: La.Var(y, Ma.Run(), Me.Bit(q))) -> Ll.Now(q, h, y, wc, u0):
  match x r e:
    case Me.St{_, _} r e:
      r(y)(e)(q)(v)

# LAW
def after(stay: Ca.Stay.law(), gives: Ca.Gives.law(), back: Ca.Back.law()) -> Ll.After.law():
  +h => +x => +u => +wc => right => +le => +way => m => +d => +y => e => +q => v => run(x, h, wc, C.St.bs(u), go(stay, gives, back, h, x, u, wc, le, (way, d), m), y, e, q, v)
