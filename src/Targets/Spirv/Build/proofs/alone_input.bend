# A lane alone: the start of a turn
# =================================
#
# As run_input.bend of ../../../../Compiler/Select/proofs: the engine makes room for the input, the host writes it there, and Rt.run comes to the first call of the turn (alone_opens.bend). FACT turn.opens: this holds for each lane that waits for a turn (Ae.Waits), and where memory is counted there is room.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../../../Compiler/Select/proofs/own/last_alloc.bend as Laq
import ../../../../Compiler/Select/proofs/own/own_turn_spec.bend as TsN
import ../../../../Compiler/Select/proofs/own/begin_found.bend as Bf
import ../../../../Compiler/Select/proofs/own/deep.bend as Dp
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae
import ./lanes_block.bend as Bl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/lane_marked_own.bend as Mw
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_alloc.bend as Lal
import ../../../../Compiler/Runtime/proofs/lane_reached.bend as Rh
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Select/proofs/sim_heap.bend as Shq
import ./alone_opens.bend as Aop
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Select/proofs/sim_steps.bend as Sb
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# how the turn t of n steps opens, as Ri.TurnOpens
def TurnOpens(+z: As.Lone, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +t: Nt.Turn) -> Data:
  Gc.Alt(Gc.And({t == Nt.Turn.more{} : Nt.Turn}, Gc.Lt(n, Ri.Open.steps(As.max(z), i))), Gc.Alt(Gc.And({t == Nt.Turn.memory{} : Nt.Turn}, {Hp.Lim.is_none(As.lq(z)) == True{} : Bool}),
    Hp.Ex(Nat, p => Hp.Ex(Nt.Res, r => Gc.And({t == Ri.Status(r) : Nt.Turn}, Gc.And(Gc.Le(n, Nat.add(Ri.Open.steps(As.max(z), i), p)), Aop.Opens(z, f, i, p, r)))))))

# The bytes are there
# -------------------

def with.eq(+l: Ls.Lane(), +r0: Gc.Regs, +pg: Nat, +us: Words(), +m: Words(), r: Gc.Regs, +g: Hp.Eng) -> {Ow.state(Lr.With(l, r0, pg, us), m, r, g) == Lm.St(m, r, g, us) : Nt.State}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def begun.opens(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, new, old), +few: Ri.Flat(Nt.Mem.get(m, Nt.Flat.at()), max),
  +v: Nt.Wd, h: Ss.Here, +b: TsN.Begun(Lr.With.deep(Ae.Lane(q, w, m0, g0, low, at), r, Hp.Eng.pages(g), us), y, lq, max, Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.oks(g), Op.Next.tree(f), i, h, v), +n: Nat) -> Aop.Opens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Nt.Ins.run(n, Ts.Turn.code(), [v], As.state(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, h), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}))):
  match h b:
    case Ss.Here{+m2, +r2, +g2, +new2, +old2} Tuple{+lv, Tuple{+room, Tuple{+hn, Tuple{+hv, Tuple{+hk, +u}}}}}:
      Aop.opens(y, lq, max, st, ps, q, us, w, fine, m2, r2, g2, new2, old2, Aop.begun(y, lq, max, q, us, w, m0, g0, low, at, Lg.Most(g0), place, mk, m, r, g, new, old, live, few, Op.Next.tree(f), i, v, m2, r2, g2, new2, old2, (lv, (room, (hn, (hv, (hk, u)))))), room, f, good, i, v, hn, hv, hk, n)

# the state at the code of Rt.turn
def here.eq(+l: Ls.Lane(), +r0: Gc.Regs, +pg: Nat, +us: Words(), +q: R.Places, +w: Nat, h: Ss.Here) -> {SsQ.Here.state(Lr.With(l, r0, pg, us), h) == Bl.Lane.state(Bl.Where{q, us, Nil{}, w, 0n, None{}}, h) : Nt.State}:
  match h:
    case Ss.Here{+n, Gc.Regs{_, _, _, _, _, _, _, _}, +g, _, _}:
      {==}

# n is all the steps of the run that starts at Rt.run
def long.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +p: Nat, +r0: Nt.Res, +r1: Nt.Res, +e: {r0 == r1 : Nt.Res}, +o: Aop.Opens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, p, r1)) -> TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, Nat.add(2n+List.length(&2, Word(8n), i), p), Ri.Status(r0)):
  Inr{Inr{(p, (r1, (Equal.cong(Nt.Res, Nt.Turn, r => Ri.Status(r), r0, r1, e), (L.lin([List.length(&2, Word(8n), i), Gc.Steps(max), p], L.P{L.P{L.C{2n}, L.V{0n}}, L.V{2n}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}, Nil{}, Unit{}, {==}), o))))}}

def short.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +r0: Nt.Res, +e: {r0 == Nt.Res.more{} : Nt.Res}, +lt: Gc.Lt(n, 2n+List.length(&2, Word(8n), i))) -> TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Status(r0)):
  Inl{(Equal.cong(Nt.Res, Nt.Turn, r => Ri.Status(r), r0, Nt.Res.more{}, e), Sb.lt.more(n, 2n+List.length(&2, Word(8n), i), 1n+Gc.Steps(max), lt))}

def Runs(+q: R.Places, +us: Words(), +w: Nat, +fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, +a: Nat, +s: Nt.State, +v: Nt.Wd, +h: Ss.Here) -> Type:
  @+p: Nat -> {Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), p), a, List.length(&2, Word(8n), i), s, fs) == Nt.Ins.run(p, Ts.Turn.code(), [v], Bl.Lane.state(Bl.Where{q, us, Nil{}, w, 0n, None{}}, h), fs) : Nt.Res}

def Less(+fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, +a: Nat, +s: Nt.State) -> Type:
  @+p: Nat -> Gc.Lt(p, 2n+List.length(&2, Word(8n), i)) -> {Ts.Turn.run(p, a, List.length(&2, Word(8n), i), s, fs) == Nt.Res.more{} : Nt.Res}

def goes.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat, +s: Nt.State, +v: Nt.Wd, +h: Ss.Here, goes: Runs(q, us, w, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, a, s, v, h), less: Less(As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, a, s),
  o: (@+p: Nat -> Aop.Opens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, p, Nt.Ins.run(p, Ts.Turn.code(), [v], As.state(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, h), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})))), +n: Nat, c: Gc.Alt(Gc.Le(2n+List.length(&2, Word(8n), i), n), Gc.Le(1n+n, 2n+List.length(&2, Word(8n), i)))) -> TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), s, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})))):
  match c:
    case Inl{+le}:
      +fs = As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})
      +p = Nat.sub(n, 2n+List.length(&2, Word(8n), i))
      %K.le.sub(2n+List.length(&2, Word(8n), i), n, le) : TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, _, Ri.Status(Ts.Turn.run(_, a, List.length(&2, Word(8n), i), s, fs)))
      long.at(y, lq, max, st, ps, q, us, w, f, i, p, Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), p), a, List.length(&2, Word(8n), i), s, fs), Nt.Ins.run(p, Ts.Turn.code(), [v], As.state(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, h), fs), goes(p), o(p))
    case Inr{+lt}:
      short.at(y, lq, max, st, ps, q, us, w, f, i, n, Ts.Turn.run(n, a, List.length(&2, Word(8n), i), s, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})), less(n)(K.le.lt(n, 2n+List.length(&2, Word(8n), i), lt)), K.le.lt(n, 2n+List.length(&2, Word(8n), i), lt))

def Started(+l: Ls.Lane(), +us: Words(), +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, TsN.Begun(Lr.With.deep(l, r, Hp.Eng.pages(g), us), y, lq, max, Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.oks(g), z, i, h, w), b =>
    Sigma<&1, &1, (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), p), a, List.length(&2, Word(8n), i), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs) : Nt.Res}), u => Less(fs, i, a, Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g))>>>>

def started(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +a: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +old: Spots(),
  +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, Nil{}, old), +fl: Ow.Flats(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), m, max), +n: Nat, h0: Started(Ae.Lane(q, w, m0, g0, low, at), us, y, lq, max, Op.Next.tree(f), i, a, m, r, g, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}))) ->
  TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), Lm.St(m, r, g, us), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})))):
  (+v, (+h, (+b, (goes, less)))) = h0
  +l = Ae.Lane(q, w, m0, g0, low, at)
  +o = Lr.With(l, r, Hp.Eng.pages(g), us)
  +fs = As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})
  %with.eq(l, r, Hp.Eng.pages(g), us, m, r, g) : TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), _, fs)))
  goes.at(y, lq, max, st, ps, q, us, w, f, i, a, Ow.state(o, m, r, g), v, h,
    +p => (%here.eq(l, r, Hp.Eng.pages(g), us, q, w, h) : {Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), p), a, List.length(&2, Word(8n), i), Ow.state(o, m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.code(), [v], _, fs) : Nt.Res}; goes(p)), less,
    +p => begun.opens(y, lq, max, st, ps, q, us, w, fine, m0, g0, low, at, place, mk, f, good, i, m, r, g, Nil{}, old, live, Ow.flats.arr(Ls.own(l), m, max, fl), v, h, b, p), n, M.le.or(2n+List.length(&2, Word(8n), i), n))

# FACT written: Rt.run, when the bytes are at a
def written(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +old: Spots(),
  +input: Dp.Input.is(Ls.at(Ae.Lane(q, w, m0, g0, low, at), r, Hp.Eng.pages(g)), y, lq, max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m, r, g, Nil{}, old}), +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, Nil{}, old), +fl: Ow.Flats(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), m, max), +n: Nat) ->
  TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), Lm.St(m, r, g, us), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})))):
  +l = Ae.Lane(q, w, m0, g0, low, at)
  started(y, lq, max, st, ps, q, us, w, fine, m0, g0, low, at, place, mk, f, good, i, a, m, r, g, old, live, fl, n,
    Lr.starts(lq, l, y, fine, max, us, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), Ae.linked(y, st, ps), m, r, g, Nil{}, old, Op.Next.tree(f), i, a, ws, Nt.Mem.get(m, Nt.Flat.at()), Bf.since.flats(Lr.With(l, r, Hp.Eng.pages(g), us), m, max, fl), input, Ri.next.free(f)))

# Rt.alloc
# --------

def flats.of(+l: Ls.Lane(), +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), h: Dp.Input.is(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, z, i, a, Hp.Turned.goes{ws, m, r, g, new, old})) -> Ow.Flats(Ls.own(l), m, max):
  (_, (_, (_, (_, (_, (_, (f, _))))))) = h
  f

# Rt.alloc ended with e
def ended.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +g1: Hp.Eng, +n: Nat, e: Lal.End, h: Laq.End.is(lq, Ae.Lane(q, w, m0, g0, low, at), y, max, us, g1, Op.Next.tree(f), i, e)) -> TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Alloced(n, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, Lal.End.res(e))):
  match e h:
    case Lal.End.goes{+a, +t, +m, +r, +g, +old} Tuple{+wr, Tuple{+input, Tuple{+live, _}}}:
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.write(t, a, i), Some{Lm.St(m, r, g, us)}, wr) : TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Nt.Turn.state(_, +t2 => Ri.Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), t2, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})))))
      written(y, lq, max, st, ps, q, us, w, fine, m0, g0, low, at, place, mk, f, good, i, a, [Nt.Wd.adr{a}], m, r, g, old, input, live, flats.of(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, Op.Next.tree(f), i, a, [Nt.Wd.adr{a}], m, r, g, Nil{}, old, input), n)
    case Lal.End.full{+t} +no:
      Inr{Inl{({==}, no)}}

def alloc.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +g1: Hp.Eng, +n: Nat, +e: Lal.End, +ei: Laq.End.is(lq, Ae.Lane(q, w, m0, g0, low, at), y, max, us, g1, Op.Next.tree(f), i, e), +r0: Nt.Res, h: Ri.Alloc.ends(max, n, r0, Lal.End.res(e))) -> TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Alloced(n, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, r0)):
  match h:
    case Inl{+a}:
      %Equal.sym(Nt.Res, r0, Lal.End.res(e), a) : TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Alloced(n, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, _))
      ended.at(y, lq, max, st, ps, q, us, w, fine, m0, g0, low, at, place, mk, f, good, i, g1, n, e, ei)
    case Inr{Tuple{+a, +lt}}:
      %Equal.sym(Nt.Res, r0, Nt.Res.more{}, a) : TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Alloced(n, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, _))
      Inl{({==}, K.lt.le.lt(n, 1n+Gc.Steps(max), Ri.Open.steps(max, i), lt, Shq.le.up(2n+List.length(&2, Word(8n), i), 1n+Gc.Steps(max))))}

def allocs.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +n: Nat, h: Laq.Allocs(lq, Ae.Lane(q, w, m0, g0, low, at), y, max, us, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), m, r, g, Op.Next.tree(f), i)) ->
  TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Ri.Alloced(n, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Lm.St(m, r, g, us), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})))):
  (+e, (+ei, runs)) = h
  alloc.at(y, lq, max, st, ps, q, us, w, fine, m0, g0, low, at, place, mk, f, good, i, g, n, e, ei, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Lm.St(m, r, g, us), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})), Ri.alloc.ends(n, max, Lm.St(m, r, g, us), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, Lal.End.res(e), runs))

# where the tree of the next function is, only its cells count
def seen.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +n: Nat, +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, new, old), +fl: Ow.Flats(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), m, max),
  +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +z: Gc.Tree, +rep: A.Rep(ds, Op.Next.tree(f), z), +sees: Sh.Sees.at(z, m, new, old, Nil{}, Gc.At.word{Gc.Regs.next(r)}), +em: {Hp.Eng.max(g) == max : Nat}, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +asks: Gc.Lim.asks(lq, Op.Next.tree(f), Gc.Alloc.words(List.length(&2, Word(8n), i)))) ->
  Laq.Allocs(lq, Ae.Lane(q, w, m0, g0, low, at), y, max, us, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), m, r, g, Op.Next.tree(f), i):
  +l = Ae.Lane(q, w, m0, g0, low, at)
  +hs = {Rh.Hits(z, m, Gc.At.word{Gc.Regs.next(r)}) : Spots()}
  +pl = {Aop.place.most(y, lq, q, us, w, Lg.Most(g0), Lg.Most(g), place) : Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g))}
  Laq.with.tree(lq, l, y, max, us, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), w, m, r, g, Rh.Picked(new, hs), Rh.Picked(old, hs), (fine, (wide, (Ae.linked(y, st, ps), (pl, Ls.firsts(l, y, lq, max, r, g, new, old, live))))), Aop.live.picked(l, y, lq, max, r, g, new, old, hs, live), em, most, fl, ds, flat, Op.Next.tree(f), z, Ri.next.pure(f), Ri.next.free(f), rep,
    Rh.picked.sees(z, m, new, old, Nil{}, hs, Gc.At.word{Gc.Regs.next(r)}, Rh.met.refl(hs), sees), i,
    Aop.counts(y, lq, q, r, g, new, old, m, z, Gc.Alloc.words(List.length(&2, Word(8n), i)), Ah.asks.less(lq, Op.Next.tree(f), z, Gc.Alloc.words(List.length(&2, Word(8n), i)), Ah.rep.less(ds, Op.Next.tree(f), z, rep), asks), Ls.lane.before(l, y, lq, max, r, g, new, old, live), Ls.lane.fits(l, y, lq, max, r, g, new, old, live), (Ls.granted(l, y, lq, max, r, g, new, old, live), Ls.bounds(l, y, lq, max, r, g, new, old, live))))

def room.at(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +n: Nat, +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, new, old), +fl: Ow.Flats(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), m, max),
  +asks: Gc.Lim.asks(lq, Op.Next.tree(f), Gc.Alloc.words(List.length(&2, Word(8n), i))), +em: {Hp.Eng.max(g) == max : Nat}, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), fa: Ah.Flats(m, max), h: Lo.Holds(Op.Next.tree(f), m, new, old, Nil{}, Gc.Regs.next(r))) -> Laq.Allocs(lq, Ae.Lane(q, w, m0, g0, low, at), y, max, us, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), m, r, g, Op.Next.tree(f), i):
  (+ds, +flat) = fa
  match h:
    case Inl{+p}:
      seen.at(y, lq, max, st, ps, q, us, w, fine, wide, m0, g0, low, at, place, mk, f, good, i, m, r, g, new, old, n, live, fl, ds, flat, Op.Next.tree(f), Ah.rep.refl(ds, Op.Next.tree(f)), p, em, most, asks)
    case Inr{Tuple{+es, Tuple{+dir, Tuple{+z, Tuple{+rep, +p}}}}}:
      seen.at(y, lq, max, st, ps, q, us, w, fine, wide, m0, g0, low, at, place, mk, f, good, i, m, r, g, new, old, n, live, fl, es, Ah.arrays.same(m, max, most, ds, es, flat, dir), z, rep, p, em, most, asks)

def allocs(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +n: Nat, +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, new, old), +fl: Ow.Flats(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), m, max),
  +hn: Ow.Holds(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), Op.Next.tree(f), m, new, old, Gc.Regs.next(r)), +asks: Gc.Lim.asks(lq, Op.Next.tree(f), Gc.Alloc.words(List.length(&2, Word(8n), i)))) -> Laq.Allocs(lq, Ae.Lane(q, w, m0, g0, low, at), y, max, us, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), m, r, g, Op.Next.tree(f), i):
  +l = Ae.Lane(q, w, m0, g0, low, at)
  +em = {Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old, Ls.block(l, y, lq, max, r, g, new, old, live)) : {Hp.Eng.max(g) == max : Nat}}
  +most = {(%em : Gc.Le(_, U32.to_nat(Gc.Pages.most())); L.snd(Gc.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Gc.Le(Hp.Eng.max(g), U32.to_nat(Gc.Pages.most())), Ls.eng.most(g, Ls.engine(l, y, lq, max, r, g, new, old, live)))) : Gc.Le(max, U32.to_nat(Gc.Pages.most()))}
  room.at(y, lq, max, st, ps, q, us, w, fine, wide, m0, g0, low, at, place, mk, f, good, i, m, r, g, new, old, n, live, fl, asks, em, most, Ow.flats.arr(Ls.own(l), m, max, fl), Mw.plain(Op.Next.tree(f), m, new, old, Nil{}, 0n, Ts.Turn.frame(), Gc.Regs.next(r), hn))

# The turn
# --------

def Ready(+z: As.Lone, +h: Ss.Here, +f: Maybe<&2, Fl.Val>) -> Data:
  Gc.And(Ae.Waits(z, h, Op.Next.tree(f)), Ss.T(Op.Next.is_good(f)))

def sized(b: Bool, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +m0: Words(), +g0: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g0)), +mk: Lq.Marks(m0, w, 0n, 0n), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +n: Nat, +live: Ls.Live(Ae.Lane(q, w, m0, g0, low, at), y, lq, max, r, g, new, old), +fl: Ow.Flats(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), m, max),
  +hn: Ow.Holds(Ls.own(Ae.Lane(q, w, m0, g0, low, at)), Op.Next.tree(f), m, new, old, Gc.Regs.next(r)), +lim: Ri.Lim.input(lq, f, i), +fits: {Nt.Nat.fits(List.length(&2, Word(8n), i)) == b : Bool}) ->
  TurnOpens(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, f, i, n, Nt.Turn.sized(b, _ => Ri.Alloced(n, As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}), i, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Lm.St(m, r, g, us), As.fs(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}))))):
  match b:
    case True{}:
      allocs.at(y, lq, max, st, ps, q, us, w, fine, m0, g0, low, at, place, mk, f, good, i, m, r, g, n, allocs(y, lq, max, st, ps, q, us, w, fine, wide, m0, g0, low, at, place, mk, f, good, i, m, r, g, new, old, n, live, fl, hn, Ri.input.asks(lq, f, i, lim)))
    case False{}:
      Inr{Inl{({==}, Ri.input.large(lq, f, i, lim, fits))}}

# FACT turn.opens
def turn.opens(z: As.Lone, +fi: Ae.Fine(z), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: Ss.Here, ready: Ready(z, h, f), +lim: Ri.Lim.input(As.lq(z), f, i)) -> TurnOpens(z, f, i, n, Ri.Turn.of(n, As.fs(z), i, As.state(z, h))):
  match z fi h ready lim:
    case As.Lone{Ss.Fix{+y, +lq, +max, +st, +ps}, +q, +us, +w} Tuple{+f1, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{Tuple{+m0, Tuple{+g0, Tuple{+low, Tuple{+at, Tuple{Tuple{+place, +mk}, Tuple{Tuple{+live, +fl}, +hn}}}}}}, +good} +lm:
      +fw = {Ae.fine.ends(lq, y, max, st, ps, q, us, w, f1) : Gc.And(Gc.Layout.fine(y), Rv.Wide(y))}
      sized(Nt.Nat.fits(List.length(&2, Word(8n), i)), y, lq, max, st, ps, q, us, w, L.fst(Gc.Layout.fine(y), Rv.Wide(y), fw), L.snd(Gc.Layout.fine(y), Rv.Wide(y), fw), m0, g0, low, at, place, mk, f, good, i, m, r, g, new, old, n, live, fl, hn, lm, {==})
