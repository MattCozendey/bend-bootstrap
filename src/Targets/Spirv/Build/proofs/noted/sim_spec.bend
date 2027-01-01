# sim_spec.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../lane_new.bend as Nw
import ../wrong_near.bend as Wn
import ../path_ways.bend as Pw
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Own9
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as Own9Q
import ../lane/sim_spec.bend as Me0
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../lane_tops.bend as Tp
import ../lanes_now.bend as N
import ../lanes_state.bend as S
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Select/proofs/sim_memory.bend as SmA
import ../../../../../Compiler/Select/impl.bend as Sl9

# r is the jump g, and says which frames were made: those of the call c above the top t. The last one is in no cell that h0 knows
def Made(+own9: Ow.Own, +h0: Own9.Here, +t: Tp.Top, +r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>, +h: Own9.Here) -> Data:
  Hp.Ex(List<&2, Nat>, as => Gc.And(Gc.And({r == Lg.Logs(as, g) : Nt.Res}, Nw.New(own9, h0, as, N.Call.word(c, ws))), Tp.Track(as, Tp.Here.mem(h), N.Call.word(c, ws), Tp.Top.word(t), Tp.Len(S.Call.frames(c)), Tp.Top.len(t))))

# as Is.call, for a block: from the point with the top t
def Is.callk(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(Made(own9, h0, t, r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws, h),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

# the last frame of the call c is the word w, and below it are the frames l
def Last.frame(+l: List<&2, Fl.Frame>, +c: Own9.Call, +ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  Gc.And({N.Call.word(c, ws) == w : Nt.Wd}, Hp.Ex(Fl.Frame, f => {S.Call.frames(c) == Con{f, l} : List<&2, Fl.Frame>}))

# for a function of the runtime with the frames l below it: r is the jump g, no frame was made and c has no more than l, or one was made, and it is the last one of the call c and in no cell that h0 knows
def Made.one(+own9: Ow.Own, +h0: Own9.Here, +l: List<&2, Fl.Frame>, +r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>) -> Data:
  Gc.Alt(Gc.And({r == g : Nt.Res}, Gc.Le(Tp.Len(S.Call.frames(c)), Tp.Len(l))), Hp.Ex(Nt.Wd, w => Gc.And({r == Lg.Note(g, Ck.Adr(w, 0n)) : Nt.Res}, Gc.And(Nw.Fresh(own9, h0, w), Last.frame(l, c, ws, w)))))

# as Is.call with no new frame
def Is.plain(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And({r == Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res},
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

# as Is.plain, and v is the word of the frames of c
def Is.at(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +v: Nt.Wd, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(Gc.And({r == Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res}, {N.Call.word(c, ws) == v : Nt.Wd}),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

# without a word for a number the run goes on with Rt.output, and there is no memory
def Outs(+own9: Ow.Own, +x: Own9.Fix, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, q => Hp.Ex(Own9.Here, h => Gc.And({Lg.Strip(r) == Leg.jump(q, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), Own9Q.Here.state(own9, h)) : Nt.Res}, Own9Q.Here.live(own9, x, h))))

def out.jump(+n: Nat, +ls: List<&2, Nt.Wd>, s: Nt.State, +gs: Cl.Funs()) -> {Lg.Strip(Lg.run(1n+n, Sl9.Ins.memory(), ls, s, gs)) == Leg.jump(n, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), s) : Nt.Res}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def Ends.memory(+own9: Ow.Own, +gs: Cl.Funs(), x: Own9.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {Lg.Last(r, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Gc.And(Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool},
      Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u))))), Outs(own9, x, r)))

def memory.of(+own9: Ow.Own, +gs: Cl.Funs(), +x: Own9.Fix, +t: Fl.Step, +r: Nt.Res, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +e: {r == Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs) : Nt.Res}, ex: Hp.Ex(Nt.State, u => {Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs) == Nt.Res.ret{Nt.Status.memory(), u} : Nt.Res}),
  why: Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u)))))) -> Ends.memory(own9, gs, x, t, r):
  match ex:
    case Tuple{+s2, em}:
      ((s2, (%Equal.sym(Nt.Res, r, Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), e) : {Lg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s2} : Nt.Res};
        Equal.trans(Nt.Res, Lg.Last(Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), gs), Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), Nt.Res.ret{Nt.Status.memory(), s2}, Equal.sym(Nt.Res, Nt.Ins.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), Lg.Last(Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), gs), Lg.last(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs)), em))),
        (why, (n, (h, ((%Equal.sym(Nt.Res, r, Lg.run(1n+n, Sl9.Ins.memory(), ls, Own9Q.Here.state(own9, h), gs), e) : {Lg.Strip(_) == Leg.jump(n, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), Own9Q.Here.state(own9, h)) : Nt.Res}; out.jump(n, ls, Own9Q.Here.state(own9, h), gs)), live)))))

def Is.call(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +l: List<&2, Fl.Frame>, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(Made.one(own9, h0, l, r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def Ends.call(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Own9.Call, c => Hp.Ex(Nat, p => Gc.And(Pw.Inside(i, Own9.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Own9.Fix.bs(x), s) == Own9.Call.step(Own9.Fix.bs(x), c) : Fl.Step}, Gc.And({Own9.Tail.call(s) == Some{c} : Maybe<&2, Own9.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.callk(own9, top9, gs, h0, x, c, p, r)))))))))

def Ends(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Wn.Wrong(x, t), Gc.Alt(Me0.Ends.stuck(gs, x, t, r), Gc.Alt(Own9.Ends.more(b, n, r), Gc.Alt(Ends.memory(own9, gs, x, t, r), Ends.call(own9, top9, gs, h0, x, k, n, t, r)))))

# a run that gives a value: it has too few steps, or it comes to the next call
def Ends.tail(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Own9.Ends.more(b, n, r), Ends.call(own9, top9, gs, h0, x, k, n, t, r))

# the same with the run of more than one block: the path to the next call only leaves the frames below alone
def Ends.call.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Own9.Call, c => Hp.Ex(Nat, p => Gc.And(Own9.Path(i, Own9.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Own9.Fix.bs(x), s) == Own9.Call.step(Own9.Fix.bs(x), c) : Fl.Step}, Gc.And({Own9.Tail.call(s) == Some{c} : Maybe<&2, Own9.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.callk(own9, top9, gs, h0, x, c, p, r)))))))))

def Ends.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Wn.Wrong(x, t), Gc.Alt(Me0.Ends.stuck(gs, x, t, r), Gc.Alt(Own9.Ends.more(b, n, r), Gc.Alt(Ends.memory(own9, gs, x, t, r), Ends.call.far(own9, top9, gs, h0, x, k, n, t, r)))))

# a run that gives a value: it has too few steps, or it comes to the next call
def Ends.tail.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Own9.Ends.more(b, n, r), Ends.call.far(own9, top9, gs, h0, x, k, n, t, r))
