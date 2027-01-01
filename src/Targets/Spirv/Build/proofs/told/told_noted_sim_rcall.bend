# sim_rcall.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_sim_makes.bend as Mk9Q0Tz
import ./told_noted_sim_round.bend as Rd9Q0Tz
import ./told_noted_sim_rkit.bend as Rk9Q0Tz
import ../../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../lane_tops.bend as Tp
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Select/proofs/sim_rcall.bend as Own9
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../lanes_tasks_above.bend as Ab
import ../../../../../Compiler/Code/impl.bend as Cd
import ../lane_new.bend as Nw
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/sim_rkit.bend as Rk
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_words.bend as Wo
import ./told_noted_sim_take.bend as Tk9Q0Tz
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ./told_noted_sim_dispatch.bend as Dp9Q0Tz
import ../../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../../Compiler/Select/proofs/own/sim_take.bend as TkQ

def applied(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Ss.Call, +d0: Bool, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +r: Nt.Res, +s: Nt.State, +step: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}, +to: {Th.Call.then(c) == Th.App.then(d0, v, u, fs) : Th.Then}, +one: {Rd.Call.rank(c) == 1n : Nat}, +lc: {Be.Call.below(c) == fs : Be.Fms()},
  +less: Gc.Le(Gc.Tree.words(Gc.Tree.con{Re.Tree.of(v), Gc.Tree.con{Re.Tree.of(u), Re.Flag.trees(d0, Re.Frames.tree(fs))}}), Nat.add(Nu.n17(), Rd.Call.words(c))), a: Mk9Q0Tz.Applied(own9, gs, h0, v, x, n, d0, u, fs, r, s)) -> Rd9Q0Tz.Round(own9, gs, h0, x, Sn.Code.steps(x), 1n, n, c, r):
  match v:
    case Fl.Val.lab{+k1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.rfl{}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.opq{}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.tup{+q1, +a1, +b1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.ctor{+k1, +vs1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.nat{+n1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.u32{+u1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.word{+n1, +w1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.odd{+k1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.fun{+f1, +vs1}:
      Rk9Q0Tz.pass(own9, gs, h0, x, n, c, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, r, step, Inl{to}, (%Equal.sym(Nat, Rd.Call.rank(c), 1n, one) : Gc.Lt(0n, _); {==}), _ => less, Mk9Q0Tz.turns(own9, gs, h0, x, n, Be.Call.below(c), Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, r, (%Equal.sym(Be.Fms(), Be.Call.below(c), fs, lc) : Gc.Le(Tp.Len(fs), Tp.Len(_)); K.le.refl(Tp.Len(fs))), a))
    case Fl.Val.exp{+f1, +vs1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.nil{}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)
    case Fl.Val.con{+a1, +b1}:
      Rk9Q0Tz.halt(own9, gs, h0, x, n, c, r, s, step, a)

def app(+own9: Ow.Own, +gs: Cl.Funs(), +t: Bool, +d0: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{t, lb, v, u, fs}) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}, +to: {Th.Call.then(Ss.Call.call{t, lb, v, u, fs}) == Th.App.then(d0, v, u, fs) : Th.Then}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Sl.Ins.app(d0, Rt.L(1n), Rt.L(2n), Rt.L(3n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], SsQ.Here.state(own9, h), gs)):
  applied(own9, gs, h, v, x, n, Ss.Call.call{t, lb, v, u, fs}, d0, u, fs, Lg.run(n, Sl.Ins.app(d0, Rt.L(1n), Rt.L(2n), Rt.L(3n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], SsQ.Here.state(own9, h), gs), SsQ.Here.state(own9, h), step, to, {==}, {==}, Own9.words(d0, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), Nt.Wd.lab{lb}),
    Mk9Q0Tz.app(own9, gs, v, x, fine, n, d0, fs, Rt.L(1n), Rt.L(2n), Rt.L(3n), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, j, u, SeQ.exp.loc(own9, h, 1n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Sv.Val.word(v, i), {==}), h1, o1, SeQ.exp.loc(own9, h, 2n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Sv.Val.word(u, j), {==}), h2, o2, gf, wk, SeQ.exp.loc(own9, h, 3n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], wk, {==}), hk, term))

def eval.on(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == False{} : Bool}, +tu: Ss.T(Fl.Val.is_term(u)), +w: Nt.Wd, +h3: Ss.Here, +live3: SsQTz.Here.live(own9, x, h3), +after: SsQ.Here.after(own9, 3n, h, h3), +hw: SsQ.Here.holds(own9, h3, Re.Frames.tree(Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), w), s3: NwQ.Since(own9, x, h, h3), fr: Nw.Fresh(own9, h, w)) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{True{}, lb, v, u, fs}, Lg.Log(Nt.Cell.frame{}, w, Lg.run(n, Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], SsQ.Here.state(own9, h3), gs))):
  Rk9Q0Tz.next(own9, gs, h, x, n, Ss.Call.call{True{}, lb, v, u, fs}, Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Ss.Eval.call(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Lg.Log(Nt.Cell.frame{}, w, Lg.run(n, Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], SsQ.Here.state(own9, h3), gs)), Own9.eval.step(Ss.Fix.bs(x), lb, v, u, fs, e),
    Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})), Fl.Step.eval(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Ss.Call.step(Ss.Fix.bs(x), Ss.Eval.call(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})), Rk.state.step(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, tu), Rk.eval.step(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs})), Inl{{==}}, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, Nil{}}, {==}, good => Wo.eval.call(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, good),
    Mk9Q0Tz.note.makes(own9, gs, h, h3, x, n, w, Ss.Eval.call(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Lg.run(n, Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], SsQ.Here.state(own9, h3), gs), Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs, Ab.eval.frames(Fl.Val.is_data(u), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), s3, fr, Mk9Q0Tz.eval.at(own9, gs, x, fine, n, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, u, Rt.L(2n), Rt.L(4n), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], h3, (live3, ShQ.room.after(own9, 3n, h, h3, after, 0n, room)), j, SeQ.exp.loc(own9, h3, 2n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], Sv.Val.word(u, j), {==}), ShQ.keep(own9, 3n, h, h3, after, Re.Tree.of(u), Sv.Val.word(u, j), h2), o2,
      SgQ.push(own9, Fl.Val.con{v, Fl.Val.nil{}}, fs, K.and.i(Re.Val.is_good(v, Re.Place.value{}), True{}, o1, {==}), gf), tu, w, SeQ.exp.loc(own9, h3, 4n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk, w], w, {==}), hw)))

def eval(+own9: Ow.Own, +gs: Cl.Funs(), m: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == False{} : Bool}, +em: {Fl.Val.is_term(u) == m : Bool}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{True{}, lb, v, u, fs}, Lg.run(n, Rt.Call.live(True{}), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], SsQ.Here.state(own9, h), gs)):
  match m:
    case True{}:
      Tk9Q0Tz.frame(own9, gs, x, fine, n, h, live, room, Fl.Rt.app(), Rt.L(3n), Sl.Ins.eval(Rt.L(2n), Rt.L(4n)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], wk, SeQ.exp.loc(own9, h, 3n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], wk, {==}), fs, hk, gf, v, Rt.L(1n), i, SeQ.exp.loc(own9, h, 1n, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Sv.Val.word(v, i), {==}), h1, r => Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{True{}, lb, v, u, fs}, r),
        +w => +h3 => +live3 => +after => since => fr => +hw => eval.on(own9, gs, x, fine, n, lb, v, u, fs, h, room, i, j, wk, h2, o1, o2, gf, e, em, w, h3, live3, after, hw, since, fr))
    case False{}:
      Rk9Q0Tz.wrong.next(own9, gs, h, x, n, Ss.Call.call{True{}, lb, v, u, fs}, Rk.Eval.state(u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}), Lg.run(n, Rt.Call.live(True{}), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], SsQ.Here.state(own9, h), gs), Own9.eval.step(Ss.Fix.bs(x), lb, v, u, fs, e), Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, Nil{}}, {==}, Rk.state.wrong(Ss.Fix.bs(x), u, Con{Fl.Frame{Fl.Rt.app(), Fl.Val.con{v, Fl.Val.nil{}}}, fs}, em))

def first(+own9: Ow.Own, +gs: Cl.Funs(), b: Bool, t: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +e: {Sd.Name.is_eq(lb, Cd.Name.quan(True{})) == b : Bool}) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Sr.Pick(b, Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t)), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], SsQ.Here.state(own9, h), gs)):
  match b t:
    case True{} True{}:
      app(own9, gs, True{}, True{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, Own9.dead.step(True{}, Ss.Fix.bs(x), lb, v, u, fs, e), Own9.dead.then(True{}, lb, v, u, fs, e))
    case True{} False{}:
      app(own9, gs, False{}, True{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, Own9.dead.step(False{}, Ss.Fix.bs(x), lb, v, u, fs, e), Own9.dead.then(False{}, lb, v, u, fs, e))
    case False{} True{}:
      eval(own9, gs, Fl.Val.is_term(u), x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, o1, o2, gf, e, {==})
    case False{} False{}:
      app(own9, gs, False{}, False{}, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, Own9.live.step(Ss.Fix.bs(x), lb, v, u, fs, e), Own9.live.then(lb, v, u, fs, e))

def code(+own9: Ow.Own, +gs: Cl.Funs(), +t: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +j: Sv.Ad, +wk: Nt.Wd, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs))) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Dp.Call.code(t), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], SsQ.Here.state(own9, h), gs)):
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.call{t, lb, v, u, fs}, [Nt.Wd.lab{lb}, Sv.Val.word(v, i), Sv.Val.word(u, j), wk], h}
  Dp9Q0Tz.choose(own9, gs, run, 0n, Nt.Wd.lab{lb}, Sd.Name.is_eq(lb, Cd.Name.quan(True{})), Nt.Test.lab{Cd.Name.quan(True{})}, Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t), {==}, {==}, first(own9, gs, Sd.Name.is_eq(lb, Cd.Name.quan(True{})), t, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, term, o1, o2, gf, {==}))

def body(+own9: Ow.Own, +gs: Cl.Funs(), +t: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(SgQ.Call.good(own9, Ss.Call.call{t, lb, v, u, fs})), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: SsQ.Here.all(own9, h, Ss.Call.trees(Ss.Call.call{t, lb, v, u, fs}), ws)) -> Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Dp.Call.code(t), ws, SsQ.Here.state(own9, h), gs)):
  +g3 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), SgQ.Frames.good(own9, fs), good)
  +g2 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}), g3)
  TkQ.four(own9, h, Gc.Tree.leaf{Nt.Wd.lab{lb}}, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, l => Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Dp.Call.code(t), l, SsQ.Here.state(own9, h), gs)), all, +w0 => +w1 => +w2 => +wk => a0 => +a1 => +a2 => +hk =>
    TkQ.leaf(own9, h, Nt.Wd.lab{lb}, w => Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Dp.Call.code(t), [w, w1, w2, wk], SsQ.Here.state(own9, h), gs)), w0, a0,
      TkQ.word(own9, h, v, w => Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Dp.Call.code(t), [Nt.Wd.lab{lb}, w, w2, wk], SsQ.Here.state(own9, h), gs)), w1, a1, +i => +h1 =>
        TkQ.word(own9, h, u, w => Rd9Q0Tz.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Ss.Call.call{t, lb, v, u, fs}, Lg.run(n, Dp.Call.code(t), [Nt.Wd.lab{lb}, Sv.Val.word(v, i), w, wk], SsQ.Here.state(own9, h), gs)), w2, a2, +j => +h2 =>
          code(own9, gs, t, x, fine, n, lb, v, u, fs, h, live, room, i, j, wk, h1, h2, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}), g3), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), SgQ.Frames.good(own9, fs), good))))))
