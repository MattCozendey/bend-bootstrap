# A lane that left waits on
# =========================
#
# LAW stay: Stay.law of ./lanes_left_case.bend. There is no result, and the lane did not give its work up in the last dispatch: its pass only reads, and behind the save (./lanes_waits_done.bend) the state is whole.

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
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_after_at.bend as At
import ./lanes_lane.bend as La
import ./lanes_left_case.bend as Ca
import ./lanes_left_found.bend as Lx
import ./lanes_left_law.bend as Ll
import ./lanes_left_ways_join.bend as Lj
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_waits_done.bend as Wd
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_old.bend as Od
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd

def Xs() -> Data:
  List<&2, U32>

# What the mode says
# ------------------

def kept(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), h: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Wd.Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, Ca.Ix(b, j), Ca.Ts(b, a), cl):
  match b h:
    case True{} Tuple{Tuple{+ro, _}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{+wh, _}}, Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, +x}}}}}}}:
      +w => mv => kp => ow => On.saves(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, m0, p, n, z, w, ro, sm, wh, (v, vw), mv, kp, ow, m, ho, ho, x)
    case False{} Tuple{Tuple{+ro, _}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{+wh, _}}, Tuple{+p, Tuple{+n, Tuple{+z, +x}}}}}}:
      +w => mv => kp => ow => Od.saves(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, p, n, z, w, ro, sm, wh, (v, vw), mv, kp, ow, m, ho, x)

def tasks.of(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +n: U32, +z: U32, h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, wd}, o, a, us, cl, cs, p, n, z)) -> N.Tasks.now.far(ix, us, N.Turn{g, q, s, r, e, wd}, o, S.Said.ids(N.All.said(a)), cl, cs):
  match h:
    case Tuple{_, Tuple{x, _}}:
      x

def tasks(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> N.Tasks.now.far(Ca.Ix(b, j), Ca.Ts(b, a), O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(N.All.said(a)), cl, cs):
  match b h:
    case True{} Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, Tuple{Tuple{+ot, _}, _}}}}}:
      tasks.of(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, ot)
    case False{} Tuple{+p, Tuple{+n, Tuple{+z, Tuple{+ot, _}}}}:
      tasks.of(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, ot)

def inside(b: Bool, +a: S.All) -> Rd.All.in(Ca.Ts(b, a), N.All.tasks(a)):
  match b:
    case True{}:
      Rd.in.self(N.All.tasks(a))
    case False{}:
      Rd.in.rest(N.All.tasks(a))

# The two lanes
# -------------

def mine.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +pp: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), pr: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +s0: S.Control.is(v, 0, 0), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +cp: Lj.Cpu(cs, 1n+k, N.Prog.two(g)), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Wd.Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match pr:
    case Tuple{Tuple{+ro, Tuple{+l64, Tuple{+tw, Tuple{+ep, Tuple{+kn, +rs}}}}}, Tuple{_, Tuple{Tuple{+sm, Tuple{_, Tuple{+sy, +st}}}, +mo}}}:
      Wd.mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, Ca.Ix(b, j), Ca.Ts(b, a), cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ro, l64, tw, ep, kn, rs, s0, ba, hs, rc, hq, sm, sy, st, inside(b, a), cp, tasks(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo), kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, Ca.view(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ba), pp, m))

def gone.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +pp: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), pr: Ca.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +s0: S.Control.is(v, 0, 0), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +on: N.Offers.none(N.Prog.two(g), v), +no: {S.Nats.has(S.Tasks.lanes(Ca.Ts(b, a)), 1n+k) == False{} : Bool}, +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Wd.Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match pr:
    case Tuple{Tuple{+ro, Tuple{+l64, Tuple{+tw, Tuple{+ep, Tuple{+kn, +rs}}}}}, Tuple{_, Tuple{Tuple{+sm, _}, _}}}:
      Wd.gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, Ca.Ix(b, j), Ca.Ts(b, a), cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ro, l64, tw, ep, kn, rs, s0, ba, hs, rc, hq, sm, on, no, kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, Ca.view(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ba), pp, m))

def mine(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), cb: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), h: Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Wd.Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match cb h:
    case Tuple{+pr, Tuple{+s0, +ba}} Tuple{+own, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{_, Tuple{_, Tuple{_, +cp}}}}}}}}:
      mine.of(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, pr, pr, s0, ba, cp, hs, rc, hq, m)

def gone(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, cb: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), h: Ca.Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, id), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Wd.Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match cb h:
    case Tuple{+pr, Tuple{+s0, +ba}} Tuple{Tuple{_, Tuple{+on, _}}, Tuple{_, +no}}:
      gone.of(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, pr, pr, s0, ba, on, no, hs, rc, hq, m)

def done(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), h: Gc.Alt(Ca.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), Ca.Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, id)), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}, m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Wd.Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Inl{+x}:
      mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ca, ca, x, hs, rc, hq, m)
    case Inr{+x}:
      gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ca, x, hs, rc, hq, m)

# The law
# -------

def run(+h: La.Here, +wc: Wz.Cells(), +u0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, d: Wd.Done(h, vs, bs, wc, u0), +y: Me.St, +e: {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>}, +q: Bool, +v: La.Var(y, Ma.Run(), Me.Bit(q))) -> Ll.Now(q, h, y, wc, u0):
  match d:
    case Tuple{+zs, Tuple{Tuple{+go, +r0}, w}}:
      Wn.ended(h, wc, u0, La.Here.n(h), vs, bs, zs, y, q, go, r0, e, v, w)

# LAW
def stay() -> Ca.Stay.law():
  +g => +q => +s => +c => +e => +wd => +d => +k => +w0 => +most => +a => +j => +us => +vs => +bs => +cs => +b => +cl => +tn => +v => +p => +f => +w => +bw => +xs => +i => +id => +sa => +lf => +t => +y => +ca => wh => hs => rc => hq => m => +yy => ex => +qq => va =>
    run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, vs, bs, done(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ca, wh, hs, rc, hq, m), yy, ex, qq, va)
