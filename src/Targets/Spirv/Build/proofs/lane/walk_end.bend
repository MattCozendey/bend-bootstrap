# walk_end.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ./sim_spec.bend as Ss9Q
import ./sim_tail.bend as Tl9Q
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/walk_end.bend as Own9
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/alive/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/alive/sim_tail.bend as TlQ

def give.by(+gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +p: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(x, h), +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), r: Own9.Returns(x, s, v, fs), +a: Sv.Ad, +e: {w == Sv.Val.word(v, a) : Nt.Wd}) ->
  Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Nt.Ins.run(p, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), gs)):
  (step, tail) = r
  Tl9Q.give.end(gs, fs, x, fine, p, s, v, ea, k, ls, h, live, a, (%e : {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%e : Ss.Here.holds(h, Re.Tree.of(v), _); holds), good, gf, Tl.give.term(v, fs, term), wk, gk, hk, step, tail)

def give(+gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +p: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(x, h), +w: Nt.Wd, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +fs: List<&2, Fl.Frame>, +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), r: Own9.Returns(x, s, v, fs), i: Hp.Ex(Sv.Ad, a => {w == Sv.Val.word(v, a) : Nt.Wd})) ->
  Ss9Q.Ends(gs, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{s}, Nt.Ins.run(p, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), gs)):
  match i:
    case Tuple{+a, e}:
      give.by(gs, x, fine, p, s, v, ea, k, ls, h, live, w, g, holds, term, good, fs, gf, wk, gk, hk, r, a, e)
