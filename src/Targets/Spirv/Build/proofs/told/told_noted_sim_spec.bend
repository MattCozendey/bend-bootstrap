# sim_spec.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../noted/sim_spec.bend as MeTz
import ./told_own_sim_spec.bend as Own9QTz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../lane/sim_spec.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Own9
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as Own9Q
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../lane_tops.bend as Tp
import ../lanes_now.bend as N
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Select/impl.bend as Sl9
import ../../../../../Compiler/Select/proofs/sim_memory.bend as SmA
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../path_ways.bend as Pw
import ../wrong_near.bend as Wn

def Is.callk(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(MeTz.Made(own9, h0, t, r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws, h),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9QTz.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def Is.plain(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And({r == Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res},
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9QTz.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def Is.at(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +v: Nt.Wd, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(Gc.And({r == Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res}, {N.Call.word(c, ws) == v : Nt.Wd}),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9QTz.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def Outs(+own9: Ow.Own, +x: Own9.Fix, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, q => Hp.Ex(Own9.Here, h => Gc.And({Lg.Strip(r) == Leg.jump(q, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), Own9Q.Here.state(own9, h)) : Nt.Res}, Own9QTz.Here.live(own9, x, h))))

def Ends.memory(+own9: Ow.Own, +gs: Cl.Funs(), x: Own9.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {Lg.Last(r, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Gc.And(Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool},
      Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u))))), Outs(own9, x, r)))

def memory.of(+own9: Ow.Own, +gs: Cl.Funs(), +x: Own9.Fix, +t: Fl.Step, +r: Nt.Res, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +e: {r == Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs) : Nt.Res}, ex: Hp.Ex(Nt.State, u => {Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs) == Nt.Res.ret{Nt.Status.memory(), u} : Nt.Res}),
  why: Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u)))))) -> Ends.memory(own9, gs, x, t, r):
  match ex:
    case Tuple{+s2, em}:
      ((s2, (%Equal.sym(Nt.Res, r, Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), e) : {Lg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s2} : Nt.Res};
        Equal.trans(Nt.Res, Lg.Last(Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), gs), Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), Nt.Res.ret{Nt.Status.memory(), s2}, Equal.sym(Nt.Res, Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), Lg.Last(Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), gs), Lg.last(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs)), em))),
        (why, (n, (h, ((%Equal.sym(Nt.Res, r, Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), e) : {Lg.Strip(_) == Leg.jump(n, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), Own9Q.Here.state(own9, h)) : Nt.Res}; MeTz.out.jump(n, ls, Own9Q.Here.state(own9, h), gs)), live)))))

def Is.call(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +l: List<&2, Fl.Frame>, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(MeTz.Made.one(own9, h0, l, r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9QTz.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def Ends.call(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Own9.Call, c => Hp.Ex(Nat, p => Gc.And(Pw.Inside(i, Own9.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Own9.Fix.bs(x), s) == Own9.Call.step(Own9.Fix.bs(x), c) : Fl.Step}, Gc.And({Own9.Tail.call(s) == Some{c} : Maybe<&2, Own9.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.callk(own9, top9, gs, h0, x, c, p, r)))))))))

def Ends(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Wn.Wrong(x, t), Gc.Alt(Me0.Ends.stuck(gs, x, t, r), Gc.Alt(Own9.Ends.more(b, n, r), Gc.Alt(Ends.memory(own9, gs, x, t, r), Ends.call(own9, top9, gs, h0, x, k, n, t, r)))))

def Ends.tail(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Own9.Ends.more(b, n, r), Ends.call(own9, top9, gs, h0, x, k, n, t, r))

def Ends.call.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Own9.Call, c => Hp.Ex(Nat, p => Gc.And(Own9.Path(i, Own9.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Own9.Fix.bs(x), s) == Own9.Call.step(Own9.Fix.bs(x), c) : Fl.Step}, Gc.And({Own9.Tail.call(s) == Some{c} : Maybe<&2, Own9.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.callk(own9, top9, gs, h0, x, c, p, r)))))))))

def Ends.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Wn.Wrong(x, t), Gc.Alt(Me0.Ends.stuck(gs, x, t, r), Gc.Alt(Own9.Ends.more(b, n, r), Gc.Alt(Ends.memory(own9, gs, x, t, r), Ends.call.far(own9, top9, gs, h0, x, k, n, t, r)))))

def Ends.tail.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Own9.Ends.more(b, n, r), Ends.call.far(own9, top9, gs, h0, x, k, n, t, r))
