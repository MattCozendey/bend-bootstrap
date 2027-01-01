# walk_end.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./sim_spec.bend as Ss9Q0
import ./sim_tail.bend as Tl9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/walk_end.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

def give.by(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +w: Nt.Wd, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), r: Own9.Returns(x, s, v, fs), +a: Sv.Ad, +e: {w == Sv.Val.word(v, a) : Nt.Wd}) ->
  Ss9Q0.Ends.tail(own9, gs, h, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Gv9.Leg.run(own9, p, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  (step, tail) = r
  Tl9Q0.give.end.t(own9, gs, fs, x, fine, p, s, v, ea, k, ls, h, live, a, (%e : {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%e : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds), good, gf, Tl.give.term(v, fs, term), wk, gk, hk, step, tail)

def give(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +w: Nt.Wd, +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), r: Own9.Returns(x, s, v, fs), i: Hp.Ex(Sv.Ad, a => {w == Sv.Val.word(v, a) : Nt.Wd})) ->
  Ss9Q0.Ends.tail(own9, gs, h, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Gv9.Leg.run(own9, p, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match i:
    case Tuple{+a, e}:
      give.by(own9, gs, x, fine, p, s, v, ea, k, ls, h, live, w, g, holds, term, good, fs, gf, wk, gk, hk, r, a, e)
