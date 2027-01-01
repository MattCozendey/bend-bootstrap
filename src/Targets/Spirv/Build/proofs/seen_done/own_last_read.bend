# last_read.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ./own_own_done_byte.bend as DyN0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ./own_own_ctor_open.bend as CoN0
import ../../../../../Compiler/Select/proofs/own/last_read.bend as Me0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../seen/own_sim_arm.bend as SmQ0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../seen/own_rt_fields.bend as RfQ0
import ../../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/own_ctor_open.bend as CoN
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/done_byte.bend as Dy

def then.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, b: Maybe<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +r0: Nt.Res, h: DyN0.Then(Ls.deep.at(l, r1, p1), b, x, n, d, ls, Ss.Here{m, r, g, new, old}, r0)) ->
  DyN0.Then(Ls.deep.at(l, r2, p2), b, x, n, d, ls, Ss.Here{m, r, g, new, old}, r0):
  match b:
    case Some{_}:
      h
    case None{}:
      h

def goes.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, +x: Ss.Fix, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +u: Fl.Val, +r0: Nt.Res, h: CoN0.Goes(Ls.deep.at(l, r1, p1), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, u, r0)) ->
  CoN0.Goes(Ls.deep.at(l, r2, p2), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, u, r0):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+m2, Tuple{+w, Tuple{e, Tuple{b, o}}}}}:
      Inr{(m2, (w, (e, (b, Me0.opened.move(l, r1, p1, r2, p2, Ss.Here{m2, r, g, new, old}, u, w, o)))))}

def byte.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, +x: Ss.Fix, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +r0: Nt.Res, h: DyN0.Goes(Ls.deep.at(l, r1, p1), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, v, r0)) ->
  DyN0.Goes(Ls.deep.at(l, r2, p2), x, Ss.Here{m, r, g, new, old}, a, k, n, d, ls, v, r0):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+m2, Tuple{b, t}}}:
      Inr{(m2, (b, then.move(l, r1, p1, r2, p2, Ds.Val.byte(v), x, n, d, ls, m2, r, g, new, old, r0, t)))}

def field.move(+l: Ls.Lane(), +r1: Gc.Regs, +p1: Nat, +r2: Gc.Regs, +p2: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +i: Nat, +f: Fl.Val, h: SmQ0.Field(Ls.at(l, r1, p1), Ss.Here{m, r, g, new, old}, ls, e, k, i, f)) ->
  SmQ0.Field(Ls.at(l, r2, p2), Ss.Here{m, r, g, new, old}, ls, e, k, i, f):
  match h:
    case Tuple{+w, Tuple{a, b}}:
      (w, (a, b))

def open.run(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), h: Ss.Here, live: Ls.Here.live(own9, x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> CoN0.Goes(Ls.deep(own9), x, h, a, k, n, d, ls, Dr.Val.read(v), RfQ0.Runs(Ls.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      goes.move(own9, r, Hp.Eng.pages(g), Ls.none(), 0n, x, m, r, g, new, old, a, k, n, d, ls, Dr.Val.read(v), RfQ0.Runs(Ls.own(own9), x, n, Rt.Ctor(e, d), ls, Ss.Here{m, r, g, new, old}), CoN0.open.run(Ls.deep.at(own9, r, Hp.Eng.pages(g)), x, Ls.fine.at(Ls.own(own9), Ls.at(own9, r, Hp.Eng.pages(g)), x, fine), Ss.Here{m, r, g, new, old}, Ls.here.live(own9, x, Ss.Here{m, r, g, new, old}, live), spare, v, term, good, w, holds, a, k, past, n, e, d, ls, ev))

def open.field(+own9: Ls.Lane(), +u: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), c: Ss.Here, live: Ls.Here.live(own9, x, c), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +f: Fl.Val, +w: Nt.Wd, +g: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)),
  +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: CoN.Opened(Ls.deep(own9), c, u, w)) -> SmQ0.Field(Ls.own(own9), c, ls, e, k, i, f):
  match c:
    case Ss.Here{+m, +r, +g9, +new, +old}:
      field.move(own9, r, Hp.Eng.pages(g9), Ls.none(), 0n, m, r, g9, new, old, ls, e, k, i, f, CoN0.open.field(Ls.deep.at(own9, r, Hp.Eng.pages(g9)), u, i, x, Ls.fine.at(Ls.own(own9), Ls.at(own9, r, Hp.Eng.pages(g9)), x, fine), Ss.Here{m, r, g9, new, old}, Ls.here.live(own9, x, Ss.Here{m, r, g9, new, old}, live), ls, e, k, f, w, g, label, at, nn, Me0.opened.move(own9, Ls.none(), 0n, r, Hp.Eng.pages(g9), Ss.Here{m, r, g9, new, old}, u, w, o)))

def byte.goes(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), h: Ss.Here, live: Ls.Here.live(own9, x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w),
  +ev: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), h), Rt.L(5n), ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> DyN0.Goes(Ls.deep(own9), x, h, a, k, n, d, ls, v, RfQ0.Runs(Ls.own(own9), x, n, Dy.Byte.ins(d), ls, h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      byte.move(own9, r, Hp.Eng.pages(g), Ls.none(), 0n, x, m, r, g, new, old, a, k, n, d, ls, v, RfQ0.Runs(Ls.own(own9), x, n, Dy.Byte.ins(d), ls, Ss.Here{m, r, g, new, old}), DyN0.goes(Ls.deep.at(own9, r, Hp.Eng.pages(g)), x, Ls.fine.at(Ls.own(own9), Ls.at(own9, r, Hp.Eng.pages(g)), x, fine), Ss.Here{m, r, g, new, old}, Ls.here.live(own9, x, Ss.Here{m, r, g, new, old}, live), spare, v, term, good, a, k, past, n, d, ls, w, holds, ev, o))
