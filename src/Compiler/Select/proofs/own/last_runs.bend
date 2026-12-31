# A turn in the program of a lane
# ===============================
#
# The lemmas on the end of a turn (own_done_ends.bend) speak of the program for one lane, with the numbers of the places of the lane in its code. Here fs is the program of the lane itself, with its places in the registers us
# behind the first eight. LEMMA ends: Rt.done ends the turn there in the same way, with us behind the registers. LEMMA starts: Rt.run on an input that Rt.alloc made goes to the code of Rt.turn (own_turn_spec.bend). No block of
# the program matters for either.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/lanes.bend as Rl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_does.bend as D
import ../../../Runtime/proofs/gc_funs.bend as Fu
import ../../../Runtime/proofs/lane_regs.bend as R
import ../../../Runtime/proofs/lane_room.bend as Lm
import ../../../Runtime/proofs/lane_reserve.bend as Rv
import ../../../Runtime/proofs/lane_whole.bend as W
import ../../../Runtime/proofs/lane_ends.bend as Ln
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Flow/impl.bend as Fl
import ../../impl.bend as Sl
import ../sim_spec.bend as Ss
import ../sim_linked.bend as Sk
import ../rel.bend as Re
import ../rt_kit.bend as Rk
import ../turn_spec.bend as Ts
import ./sim_spec.bend as SsQ
import ./rt_fields.bend as RfQ
import ./deep.bend as Dp
import ./last.bend as Ls
import ./last_code.bend as Le
import ./own_done_later.bend as DlN
import ./own_done_ends.bend as DeN
import ./own_turn_spec.bend as TsN
import ./begin_found.bend as Bf

def Funs() -> Data:
  List<&2, Nt.Fun>

def Words() -> Data:
  List<&2, Nt.Wd>

# The end
# -------

# the program with no block
def Bare(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat) -> Ss.Fix:
  Ss.Fix{y, lq, max, Nil{}, Nil{}}

def bare.fine(+lq: Gc.Lim, -o: Ow.Own, +y: Rt.Layout, +max: Nat, fine: Gc.Layout.fine(y)) -> SsQ.Fix.fine(o, Bare(lq, y, max)):
  (fine, Unit{})

# the state of the lane with its registers us
def At(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words()) -> Nt.State:
  Lm.St(m, r, g, us)

def state.eq(+l: Ls.Lane(), +m: Words(), r: Gc.Regs, +g: Hp.Eng) -> {Ow.state(Ls.own(l), m, r, g) == Hp.State.of(m, r, g) : Nt.State}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def Done.run(+n: Nat, +w: Nt.Wd, +v0: Nt.Wd, +s: Nt.State, +fs: Funs()) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], s, fs)

def Ends(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +v: Fl.Val, +n: Nat, +us: Words(), +r0: Nt.Res) -> Data:
  Hp.Ex(Nt.Res, r => Gc.And({r0 == R.Res.wide(r, us) : Nt.Res}, DeN.Goal(l, Bare(lq, y, max), v, n, r)))

# LEMMA ends
def ends(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +max: Nat, +us: Words(), +placed: R.Placed(us, Ls.q(l)), +fs: Funs(), +linked: Gc.Funs.in(W.Funs(y), fs), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})),
  +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Here.live(l, Bare(lq, y, max), Ss.Here{m, r, g, new, old}), +a: Nat, +frame: DlN.Frame(l, Bare(lq, y, max), Ss.Here{m, r, g, new, old}, a, None{}), +w: Nt.Wd, +v0: Nt.Wd,
  +holds: SsQ.Here.holds(Ls.own(l), Ss.Here{m, r, g, new, old}, Re.Tree.of(v), w), +need: Ls.Need.of(y, lq, max, a, Gc.Tree.words(Re.Tree.of(v)))) -> Ends(lq, l, y, max, v, n, us, Done.run(n, w, v0, At(m, r, g, us), fs)):
  +x = Bare(lq, y, max)
  +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
  +ws = {[w, v0] : Words()}
  +f0 = Ss.Fix.fs(x)
  +c = Rl.Ins.at(D.Fun.body(Rt.Fun.done(y)), y)
  +r1 = RfQ.Runs(Ls.own(l), x, n, Le.Done.code(l, y), ws, h)
  +same = {(%Equal.sym(Nt.State, Ow.state(Ls.own(l), m, r, g), Hp.State.of(m, r, g), state.eq(l, m, r, g)) : {Nt.Ins.run(n, Le.Done.code(l, y), ws, _, f0) == Nt.Ins.run(n, Ln.Done.at(y, Lm.Lim(Ls.q(l))), ws, Hp.State.of(m, r, g), f0) : Nt.Res}; {==}) : {r1 == Nt.Ins.run(n, Ln.Done.at(y, Lm.Lim(Ls.q(l))), ws, Hp.State.of(m, r, g), f0) : Nt.Res}}
  (r1, (Equal.trans(Nt.Res, Done.run(n, w, v0, At(m, r, g, us), fs), Nt.Ins.run(n, c, ws, At(m, r, g, us), fs), R.Res.wide(r1, us),
      Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, 2n, c, ws, At(m, r, g, us), fs, Fu.find(W.Funs(y), Sl.Rt.done(), Rl.Fun.of(Rt.Fun.done(y), y), fs, linked, {==}), {==}),
      (%Equal.sym(Nt.Res, r1, Nt.Ins.run(n, Ln.Done.at(y, Lm.Lim(Ls.q(l))), ws, Hp.State.of(m, r, g), f0), same) : {Nt.Ins.run(n, c, ws, At(m, r, g, us), fs) == R.Res.wide(_, us) : Nt.Res};
        Ln.done.wide(n, ws, Hp.State.of(m, r, g), W.eight(m, r, g), y, fine, wide, Ls.q(l), us, placed, f0, fs, Sk.linked(y, Nil{}, Nil{}), linked))),
    DeN.done.goal(l, x, bare.fine(lq, Ls.own(l), y, max, fine), n, v, good, h, live, a, frame, need, w, v0, holds)))

# The start
# ---------

# the lane with the registers r and pg pages at the start, and us behind them
def With(+l: Ls.Lane(), +r: Gc.Regs, +pg: Nat, +us: Words()) -> Ow.Own:
  Ow.Own.lane{Ls.q(l), Ls.ks(l), Ls.ens(l), r, Ls.Rec.m0(Ls.rec(l)), us, Ls.ts(l), pg, 0n, Ts.Turn.frame()}

def With.deep(+l: Ls.Lane(), +r: Gc.Regs, +pg: Nat, +us: Words()) -> Dp.Deep():
  (With(l, r, pg, us), Ls.deep.of(Ls.rec(l), Ls.is.deep(l)))

# LEMMA starts: from the input of last_alloc.bend
def starts(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +us: Words(), +fs: Funs(), +linked: Gc.Funs.in(W.Funs(y), fs), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(),
  +fl: Nt.Wd, +same: Bf.Since(With(l, r, Hp.Eng.pages(g), us), m, fl), input: Dp.Input.is(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, z, i, a, Hp.Turned.goes{ws, m, r, g, new, old}), +free: Ss.T(Ts.Tree.is_free(z))) ->
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, TsN.Begun(With.deep(l, r, Hp.Eng.pages(g), us), y, lq, max, fl, Hp.Eng.oks(g), z, i, h, w), b =>
    Sigma<&1, &1, (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), p), a, List.length(&2, Word(8n), i), Ow.state(With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(With(l, r, Hp.Eng.pages(g), us), h), fs) : Nt.Res}), u =>
      (@+p: Nat -> Gc.Lt(p, 2n+List.length(&2, Word(8n), i)) -> {Ts.Turn.run(p, a, List.length(&2, Word(8n), i), Ow.state(With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Res.more{} : Nt.Res})>>>>:
  TsN.begins(With.deep(l, r, Hp.Eng.pages(g), us), y, fine, fs, Bf.lane(y, fine, fs, linked), lq, max, m, r, g, new, old, z, i, a, ws, fl, same, input, free)
