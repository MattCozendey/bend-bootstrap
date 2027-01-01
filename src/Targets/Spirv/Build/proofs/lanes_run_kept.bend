# The run of Rt.run keeps its rule
# ================================
#
# LEMMA run, for Run.run.law of ./lanes_x2_runs.bend: a lane keeps its rule in Rt.run, for the aims that fit. The legs up to the code of Rt.turn are those of ./lanes_run_input.bend, this code that of ./lanes_run_turn.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_all_run.bend as Ca
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/run_input.bend as Ru
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/own/begin_found.bend as Bf
import ../../../../Compiler/Select/proofs/own/deep.bend as Dd
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../../../Compiler/Select/proofs/own/own_turn_spec.bend as TsN
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/lane_ways.bend as Wa
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ./lane_done_way.bend as Dl
import ./lane_first.bend as Lf
import ./lanes_run_input.bend as Ri
import ./lanes_run_legs.bend as Rl
import ./lanes_run_turn.bend as Rn

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# The run to an aim
# -----------------

def natural(a: Wk.Aim, +n: Nat, +c: Nt.Ins, +us: Words(), +s: Nt.State, +fs: P.Fs(), h: Wa.Natural(a, n, c, us, s, fs)) -> Rl.From(a, Rl.All(), n, c, us, s, fs):
  match a h:
    case Wk.Aim.stop{+g} h:
      Ca.passes(n, c, us, s, fs, g, h)
    case Wk.Aim.last{+w, +t} h:
      Equal.trans(Nt.Res, Ck.Ins.run(Rl.All(), n, c, us, s, fs), Nt.Ins.run(n, c, us, s, fs), Nt.Res.ret{w, t}, Ca.run(n, c, us, s, fs), h)
    case Wk.Aim.trap{} h:
      Equal.trans(Nt.Res, Ck.Ins.run(Rl.All(), n, c, us, s, fs), Nt.Ins.run(n, c, us, s, fs), Nt.Res.trap{}, Ca.run(n, c, us, s, fs), h)

def Hops(+q: Ck.Rule, +n: Nat, +c: Nt.Ins, +us: Words(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  Hoc.run(q, n, c, us, s, fs)

def hops(a: Wk.Aim, +q: Ck.Rule, +n: Nat, +c: Nt.Ins, +us: Words(), +s: Nt.State, +fs: P.Fs(), h: Rl.From(a, q, n, c, us, s, fs)) -> Wr.To(q, a, Hoc.run(q, n, c, us, s, fs), fs):
  match a h:
    case Wk.Aim.stop{+g} h:
      Hoc.comes(q, n, c, us, s, fs, g, h)
    case Wk.Aim.last{+w, +t} h:
      %h : {Hoc.Last(q, Hoc.run(q, n, c, us, s, fs), fs) == _ : Nt.Res}
      Equal.sym(Nt.Res, Ck.Ins.run(q, n, c, us, s, fs), Hoc.Last(q, Hoc.run(q, n, c, us, s, fs), fs), Hoc.last(q, n, c, us, s, fs))
    case Wk.Aim.trap{} h:
      %h : {Hoc.Last(q, Hoc.run(q, n, c, us, s, fs), fs) == _ : Nt.Res}
      Equal.sym(Nt.Res, Ck.Ins.run(q, n, c, us, s, fs), Hoc.Last(q, Hoc.run(q, n, c, us, s, fs), fs), Hoc.last(q, n, c, us, s, fs))

# The code of Rt.turn, behind the input
# -------------------------------------

def reg.at(+m: Words(), r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +o: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +st: Nat, +b: Ri.Begins(o, st), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +live: SsQ.Here.tight(o, x, Ss.Here{m, r, g, new, old}),
  +holds: Ow.Holds(o, Re.Tree.of(k), m, new, old, Gc.Regs.next(r)), +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, +free: Rn.Free(Some{k}), +i: Rn.Fit(aim, Some{k}), h: Hp.Ex(Rn.Ad(), j => {Gc.Regs.next(r) == Rn.Value(k, j) : Nt.Wd})) -> Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], Ow.state(o, m, r, g)):
  match r live holds h:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +v} +live +holds Tuple{+j, +e}:
      %Equal.sym(Nt.Wd, v, Rn.Value(k, j), e) : Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], Ow.state(o, m, Gc.Regs{hp, lim, from, to, top, full, end, _}, g))
      Rn.value(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, new, old, k, j, x, fine, st, b, term, (%e : SsQ.Here.tight(o, x, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, _}, g, new, old}); live), (%e : Ow.Holds(o, Re.Tree.of(k), m, new, old, _); holds), w, fs, aim, free, i)

def nil.at(+m: Words(), r: Gc.Regs, +g: Hp.Eng, +o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, i: Rn.Fit(aim, None{}), e: {Gc.Regs.next(r) == Nt.Wd.nil{} : Nt.Wd}) -> Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], Ow.state(o, m, r, g)):
  match r e:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +v} +e:
      %Equal.sym(Nt.Wd, v, Nt.Wd.nil{}, e) : Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], Ow.state(o, m, Gc.Regs{hp, lim, from, to, top, full, end, _}, g))
      Rn.none(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, w, fs, aim, Rn.fit.none(aim, i))

def turn(f: Maybe<&2, Fl.Val>, +o: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +st: Nat, +b: Ri.Begins(o, st), +good: Ss.T(Op.Next.is_good(f)), +live: SsQ.Here.tight(o, x, Ss.Here{m, r, g, new, old}),
  +holds: Ow.Holds(o, Op.Next.tree(f), m, new, old, Gc.Regs.next(r)), +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, +free: Rn.Free(f), +i: Rn.Fit(aim, f)) -> Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], Ow.state(o, m, r, g)):
  match f good holds free i:
    case None{} _ +holds _ +i:
      nil.at(m, r, g, o, sh, fk, mk, w, fs, aim, i, SvQ.leaf.word(o, Ss.Here{m, r, g, new, old}, Nt.Wd.nil{}, Gc.Regs.next(r), holds))
    case Some{+k} +good +holds +free +i:
      reg.at(m, r, g, new, old, o, x, fine, sh, fk, mk, st, b, k, K.and.l(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), live, holds, w, fs, aim, free, i, SvQ.tree.word(o, Re.Tree.of(k), Ss.Here{m, r, g, new, old}, Gc.Regs.next(r), Sp.tree.value(k), holds))

# The lane
# --------

# where the cells of the lane start
def Starts(+l: Ls.Lane(), +st: Nat) -> Data:
  {Lm.Start(Ls.q(l)) == st : Nat}

def now.holds(-l: Ls.Lane(), -r: Gc.Regs, -pg: Nat, -us: Words(), -m: Words(), -z: Gc.Tree, -n: Words(), -new: Spots(), -old: Spots(), -w: Nt.Wd, h: Ow.Holds(Lr.With(l, r, pg, us), z, n, new, old, w)) -> Ow.Holds(Lf.Now(l, r, pg, us, m), z, n, new, old, w):
  h

def end.at(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +us: Words(), +r0: Gc.Regs, +pg: Nat, +ak: List<&2, Bool>, +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +fl: Nt.Wd, +few: Ru.Flat(fl, max), +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +st: Nat, +b: Starts(l, st), +free: Rn.Free(f), +aim: Wk.Aim, +fit: Rn.Fit(aim, f), +fs: P.Fs(),
  +w: Nt.Wd, h: Ss.Here, +bg: TsN.Begun(Lr.With.deep(l, r0, pg, us), y, Lf.No(), max, fl, ak, Op.Next.tree(f), i, h, w), t: Gc.And(SsQ.Here.tight(Lf.Here.now(l, r0, pg, us, h), Ss.Fix{y, Lf.No(), max, Nil{}, Nil{}}, h), Lf.Here.rest(Lr.With(l, r0, pg, us), h))) ->
  Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r0, pg, us), h)):
  match h bg t:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{_, Tuple{_, Tuple{+hn, _}}} Tuple{+tg, _}:
      turn(f, Lf.Now(l, r0, pg, us, m), Ss.Fix{y, Lf.No(), max, Nil{}, Nil{}}, (fine, Unit{}), m, r, g, new, old, sh, fk, mk, st, b, good, tg, now.holds(l, r0, pg, us, m, Op.Next.tree(f), m, new, old, Gc.Regs.next(r), hn), w, fs, aim, free, fit)

def end(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +us: Words(), +r0: Gc.Regs, +pg: Nat, +ak: List<&2, Bool>, +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +fl: Nt.Wd, +few: Ru.Flat(fl, max), +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +st: Nat, +b: Starts(l, st), +free: Rn.Free(f), +aim: Wk.Aim, +fit: Rn.Fit(aim, f), +fs: P.Fs()) ->
  Ri.End(aim, Lr.With.deep(l, r0, pg, us), sh, fk, mk, y, fs, Lf.No(), max, fl, ak, Op.Next.tree(f), i):
  +w => +h => +bg => end.at(l, y, fine, max, us, r0, pg, ak, f, good, i, fl, few, sh, fk, mk, st, b, free, aim, fit, fs, w, h, bg, Lf.tight(l, y, max, Nil{}, Nil{}, us, r0, pg, ak, Op.Next.tree(f), i, fl, few, w, h, bg))

# LEMMA: Rt.run of a lane
def run(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +us: Words(), +fs: P.Fs(), +linked: Gc.Funs.in(W.Funs(y), fs), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(),
  +input: Dd.Input.is(Ls.at(l, r, Hp.Eng.pages(g)), y, Lf.No(), max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m, r, g, new, old}), +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +o2: {Ck.In(sh, 2n) == False{} : Bool}, +o3: {Ck.In(sh, 3n) == False{} : Bool}, +st: Nat, +b: Starts(l, st), +u: Ri.Under(sh, st), +free: Rn.Free(f), +aim: Wk.Aim, +fit: Rn.Fit(aim, f)) ->
  Rl.On(aim, Ri.R(sh, fk, mk), fs, 3n+Lf.Len(i), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(i)), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g)):
  +pg = Hp.Eng.pages(g)
  +fl = Nt.Mem.get(m, Nt.Flat.at())
  +fs9 = {Lf.flats(l, y, max, Op.Next.tree(f), i, a, ws, m, r, g, new, old, input) : Ow.Flats(Ls.own(l), m, max)}
  Ri.begins(Lr.With.deep(l, r, pg, us), sh, fk, mk, o2, o3, st, b, u, aim, y, fine, fs, Bf.lane(y, fine, fs, linked), Lf.No(), max, m, r, g, new, old, Op.Next.tree(f), i, a, ws, fl, Bf.since.flats(Lr.With(l, r, pg, us), m, max, fs9), input, Ru.next.free(f),
    end(l, y, fine, max, us, r, pg, Hp.Eng.oks(g), f, good, i, fl, Ow.flats.arr(Ls.own(l), m, max, fs9), sh, fk, mk, st, b, free, aim, fit, fs))
