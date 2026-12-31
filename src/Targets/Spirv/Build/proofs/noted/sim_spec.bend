# sim_spec.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Own9
import ../lane/sim_spec.bend as Me0
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as Own9Q
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../lanes_last.bend as La
import ../lanes_now.bend as N

# the frames that the run noted wait at the call c, above those that waited at the start (the marks of a lane, Compiler/Runtime/proofs/own_heap.bend)
def Made.news(o: Ow.Own, +as: List<&2, Nat>, +c: Own9.Call, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  match o:
    case Ow.Own.all{}:
      Unit
    case Ow.Own.lane{_, _, _, _, _, _, _, _, +dp, _}:
      La.News(as, c, m, w, dp)

def Here.mem(h: Own9.Here) -> List<&2, Nt.Wd>:
  match h:
    case Own9.Here{m, _, _, _, _}:
      m

# r is the jump g, and says which frames were made
def Made(+own9: Ow.Own, +r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>, +h: Own9.Here) -> Data:
  Hp.Ex(List<&2, Nat>, as => Gc.And({r == Lg.Logs(as, g) : Nt.Res}, Made.news(own9, as, c, Here.mem(h), N.Call.word(c, ws))))

def news.none(o: Ow.Own, +c: Own9.Call, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Made.news(o, Nil{}, c, m, w):
  match o:
    case Ow.Own.all{}:
      Unit{}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _}:
      Unit{}

# no frame was made
def made.none(+own9: Ow.Own, +r: Nt.Res, +g: Nt.Res, +c: Own9.Call, +ws: List<&2, Nt.Wd>, +h: Own9.Here, e: {r == g : Nt.Res}) -> Made(own9, r, g, c, ws, h):
  (Nil{}, (e, news.none(own9, c, Here.mem(h), N.Call.word(c, ws))))

def Ends.memory(+gs: Cl.Funs(), x: Own9.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {Lg.Last(r, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool},
      Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u))))))

def memory.of(+gs: Cl.Funs(), +x: Own9.Fix, +t: Fl.Step, +r: Nt.Res, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +e: {r == Lg.run(n, c, ls, s, gs) : Nt.Res}, ex: Hp.Ex(Nt.State, u => {Nt.Ins.run(n, c, ls, s, gs) == Nt.Res.ret{Nt.Status.memory(), u} : Nt.Res}),
  why: Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u)))))) -> Ends.memory(gs, x, t, r):
  match ex:
    case Tuple{+s2, em}:
      ((s2, (%Equal.sym(Nt.Res, r, Lg.run(n, c, ls, s, gs), e) : {Lg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s2} : Nt.Res};
        Equal.trans(Nt.Res, Lg.Last(Lg.run(n, c, ls, s, gs), gs), Nt.Ins.run(n, c, ls, s, gs), Nt.Res.ret{Nt.Status.memory(), s2}, Equal.sym(Nt.Res, Nt.Ins.run(n, c, ls, s, gs), Lg.Last(Lg.run(n, c, ls, s, gs), gs), Lg.last(n, c, ls, s, gs)), em))), why)

def Is.call(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And(Made(own9, r, Me0.Go.leg(p, o, ws, Own9Q.Here.state(own9, h)), c, ws, h),
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def Ends.call(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Own9.Call, c => Hp.Ex(Nat, p => Gc.And(Own9.Path(i, Own9.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Own9.Fix.bs(x), s) == Own9.Call.step(Own9.Fix.bs(x), c) : Fl.Step}, Gc.And({Own9.Tail.call(s) == Some{c} : Maybe<&2, Own9.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.call(own9, gs, h0, x, c, p, r)))))))))

def Ends(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Own9.Ends.wrong(x, t), Gc.Alt(Me0.Ends.stuck(gs, x, t, r), Gc.Alt(Own9.Ends.more(b, n, r), Gc.Alt(Ends.memory(gs, x, t, r), Ends.call(own9, gs, h0, x, k, n, t, r)))))
