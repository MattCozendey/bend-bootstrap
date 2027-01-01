# A lane from 1 on that only saved: the state after it
# ====================================================
#
# Home is what the law gives of the turn, over the memory of the state (cs) and the one of the pass (bs). LEMMA opens: with the state whole in w (./lanes_waits_turn.bend), and what the save leaves (./lanes_rests_first.bend), After.open of
# ./lanes_lane.bend holds. No task changes, and the lane made no progress.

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
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/group.bend as Sg
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_after_at.bend as At
import ./lanes_boots.bend as Bo
import ./lanes_give.bend as Gv
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_left_decided.bend as De
import ./lanes_left_shared.bend as Sh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_rests_went.bend as Wn
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wy
import ./lanes_still.bend as Q
import ./lanes_still_end.bend as Se
import ./lanes_waits_turn.bend as Tu
import ./lanes_went.bend as We
import ./lanes_rests_slice.bend as W

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def H(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers) -> La.Here:
  De.H(g, q, s, c, e, wd, d, 1n+k, w0, most, a, j, us)

def T(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(c), e, wd}

# x: the state before the pass. cs: its memory with the words of the lane that the pass did not write
def Home(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(2n+k, wd), Gc.Le(w0, 64n)), Gc.And(M.Fits(d, N.Prog.two(g), wd, bs), Gc.And(Sv.Twin(cs, bs), Gc.And(La.Echoed(H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), Gc.And(N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e),
    Gc.And(We.Near(most, j), Gc.And(La.Since(H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), Gc.And(N.Loaded(T(g, q, s, c, e, wd), cs), Gc.And(N.Question.now(cs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, cs))))))))))

# The two memories
# ----------------

def one(+bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(cs, bs), +p: Nat) -> Q.Same.at(cs, bs, p):
  Sv.read(cs, bs, 0, Gr.U(p), ks)

def words(n: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(cs, bs)) -> Q.Words.sim(n, False{}, False{}, Sg.Slice.links(two), bs, cs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{one(bs, cs, ks, p)}, words(p, two, bs, cs, ks))

def twin(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Sv.Twin(cs, bs)) -> Q.Sim(False{}, False{}, two, bs, cs):
  match h:
    case Tuple{+ks, +sh}:
      (words(Sg.Slice.size(two), two, bs, cs, ks), (Inl{(one(bs, cs, ks, 4n), (one(bs, cs, ks, 3n), (one(bs, cs, ks, 2n), (one(bs, cs, ks, 1n), (one(bs, cs, ks, 0n), Unit{})))))}, sh))

def fits.cs(+d: M.Disp, +two: Nat, +wd: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Sv.Twin(cs, bs), f: M.Fits(d, two, wd, bs)) -> M.Fits(d, two, wd, cs):
  F.fits(d, two, wd, bs, cs, twin(two, bs, cs, h), Ks.size(bs, cs, 0, Ks.flip(cs, bs, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), h))), K.p2.snd(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), h), f)

# The epoch of the lane
# ---------------------

def epoch.of(+two: Nat, +l: Nat, +e: U32, +v: Mm.Buffers, +w: Mm.Buffers, +a: S.Link.is(v, two, G.At.epoch(), e), h: Mw.Seen(two, l, v, w)) -> N.Lane.link(w, two, l, G.At.epoch(), e):
  match h:
    case Tuple{+x, Tuple{+vx, +m}}:
      (x, (vx, W.link(two, v, x, 47n, e, m, {==}, {==}, a)))

def epoch(+two: Nat, +l: Nat, +e: U32, +u: Mm.Buffers, +w: Mm.Buffers, +mv: Mw.Moved(two, l, u, w), h: N.Lane.link(u, two, l, G.At.epoch(), e)) -> N.Lane.link(w, two, l, G.At.epoch(), e):
  match h:
    case Tuple{+v, Tuple{+vw, +a}}:
      epoch.of(two, l, e, v, w, a, Mw.any(two, l, u, w, v, vw, mv))

# The question of the host
# ------------------------

def over(+a: S.All, +k: Nat, +n: Nat, h: N.Is.over(a)) -> N.Is.over(Gv.All.give(1n+k, n, a)):
  match h:
    case Tuple{+v, +e}:
      (v, (%Equal.sym(S.All, a, N.Alone(Ss.Call.done{v}, None{}), e) : {Gv.All.give(1n+k, n, _) == N.Alone(Ss.Call.done{v}, None{}) : S.All}; {==}))

def asks(-p: Data, +two: Nat, +a: S.All, +k: Nat, +n: Nat, +w: Mm.Buffers, h: N.Asks.fit(p, two, a, w)) -> N.Asks.fit(p, two, Gv.All.give(1n+k, n, a), w):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{x, m}}:
      Inr{(over(a, k, n, x), m)}

# The state after it
# ------------------

# ds: the cells
def Kinds(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +b: S.All, +j: N.Far, +w: Mm.Buffers, +ds: S.Cells) -> Data:
  Gc.Alt(Lc.On.with(Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, b, w, ds), Lc.Off.with(Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, b, w, ds))

def kinds(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +b: S.All, +j: N.Far, +w: Mm.Buffers, +ds: S.Cells, h: Kinds(g, q, s, c, e, wd, k, w0, b, j, w, ds)) ->
  Gc.Alt(La.Open.on.far(Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, b, w), Gc.Alt(La.Open.off.far(Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, b, w), La.Open.stop.far(Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, b, w))):
  match h:
    case Inl{x}:
      Inl{(ds, x)}
    case Inr{x}:
      Inr{Inl{(ds, x)}}

def far(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +a: S.All, +j: N.Far, +n: Nat, +cs: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +h0: Gc.Le(w0, 64n), +ep: N.Lane.link(w, N.Prog.two(g), 1n+k, G.At.epoch(), e), +ld: N.Loaded(T(g, q, s, c, e, wd), cs), +qs: N.Question.now(cs, N.Prog.two(g)), +ak: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, cs), r: F.Rest(N.Prog.two(g), cs, w), +st: Kinds(g, q, s, c, e, wd, k, w0, Gv.All.give(1n+k, n, a), j, w, ds)) ->
  La.Open.far(Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, Gv.All.give(1n+k, n, a), w):
  match r:
    case Tuple{+m, Tuple{_, +sh}}:
      ((kinds(g, q, s, c, e, wd, k, w0, Gv.All.give(1n+k, n, a), j, w, ds, st), (Se.question(False{}, N.Prog.two(g), cs, w, m, qs), asks(N.Stuck(g, s), N.Prog.two(g), a, k, n, w, Se.fit(N.Stuck(g, s), False{}, N.Prog.two(g), cs, w, a, m, ak)))), (ep, (h0, F.loaded(g, q, s, Me.Bit(c), e, wd, cs, w, m, sh, ld))))

def fits(+d: M.Disp, +two: Nat, +wd: Nat, +cs: Mm.Buffers, +w: Mm.Buffers, r: F.Rest(two, cs, w), h: M.Fits(d, two, wd, cs)) -> M.Fits(d, two, wd, w):
  match r:
    case Tuple{+m, Tuple{+z, +sh}}:
      F.fits(d, two, wd, cs, w, m, z, sh, h)

def Left(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +n: Nat, +w: Mm.Buffers) -> Data:
  Gc.And(Bo.Sizes(us, w), La.Went.now(True{}, T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, us), We.Left(most, j), us, We.Seen(N.Prog.two(g), Gv.All.give(1n+k, n, a), w), We.Left(most, j), w))

def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +n: Nat, +cs: Mm.Buffers, +w: Mm.Buffers, +on: S.All.once(a), +r: F.Rest(N.Prog.two(g), cs, w), h: F.Rest(N.Prog.two(g), cs, w), +si: La.Since(H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs)) -> Left(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, w):
  match h:
    case Tuple{+m, Tuple{+z, +sh}}:
      Wn.since(True{}, H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), 1n+k, n, cs, w, {==}, on, F.still(N.Prog.two(g), cs, w, m, sh), F.short(N.Prog.two(g), cs, w, r), F.sizes(cs, w, z, sh), si)

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +n: Nat, +w: Mm.Buffers, +cl: S.Cells, +ds: S.Cells, +cs: Mm.Buffers, +st: Kinds(g, q, s, c, e, wd, k, w0, Gv.All.give(1n+k, n, a), j, w, ds), +mc: Wy.Moved(Some{cl}, Some{ds}, H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), m: N.Means(T(g, q, s, c, e, wd), a), fa: La.Open.far(Some{j}, T(g, q, s, c, e, wd), 1n+k, w0, Gv.All.give(1n+k, n, a), w), fi: M.Fits(d, N.Prog.two(g), wd, w), nr: We.Near(most, j), l: Left(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, w)) -> At.After(True{}, H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match l:
    case Tuple{sz, we}:
      (Gv.All.give(1n+k, n, a), (j, (Gv.means(T(g, q, s, c, e, wd), a, 1n+k, n, m), ((fa, (fi, (sz, ((nr, Unit{}), we)))), (Some{ds}, ((st, mc), At.gives(a, cl, 1n+k, n)))))))

# LEMMA. n: how many of its offers are given
def opens(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Nat, +w: Mm.Buffers, +cl: S.Cells, +ds: S.Cells, +mc: Wy.Moved(Some{cl}, Some{ds}, H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), +sm: Sw.Small(N.Prog.two(g)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +on: S.All.once(a), +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +r: F.Rest(N.Prog.two(g), cs, w), +st: Kinds(g, q, s, c, e, wd, k, w0, Gv.All.give(1n+k, n, a), j, w, ds),
  m: N.Means(T(g, q, s, c, e, wd), a), h: Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> At.After(True{}, H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{Tuple{_, +h0}, Tuple{+fi, Tuple{+tw, Tuple{_, Tuple{+ep, Tuple{+nr, Tuple{+si, Tuple{+ld, Tuple{+qs, +ak}}}}}}}}}:
      +two = N.Prog.two(g)
      +ks = {K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw) : Ks.Same(cs, bs)}
      join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, w, cl, ds, cs, st, mc, m, far(g, q, s, c, e, wd, k, w0, a, j, n, cs, w, ds, h0, epoch(two, 1n+k, e, cs, w, mv, Sh.link(two, 1n+k, bs, cs, 47n, G.At.epoch(), e, sm, ks, {==}, {==}, vx, ep)), ld, qs, ak, r, st),
        fits(d, two, wd, cs, w, r, fits.cs(d, two, wd, bs, cs, tw, fi)), nr, went(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, cs, w, on, r, r, si))
