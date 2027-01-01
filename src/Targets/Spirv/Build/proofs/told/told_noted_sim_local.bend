# sim_local.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_test.bend as St9Q0Tz
import ./told_noted_sim_two.bend as Sw9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../noted/leg_test.bend as LtQ0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../lane_tops.bend as Tp
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_own_sim_local.bend as Own9Q0Tz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Select/proofs/sim_local.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ./told_own_sim_env.bend as SeQTz
import ./told_noted_own_sim_atoms.bend as SaQ0Tz

def num.at(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +z: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), g: {Nt.State.exp(SpQ.Pt.state(own9, pt), z, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>},
  i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm})))):
  +b = Fl.Val.is_num(t, v)
  St9Q0Tz.ends.or(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sl.Code.gen(c, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs,
    St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d))),
      LtQ0.run.one(own9, n, b, Nt.Test.num{t}, z, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), g, Sv.test.num(v, t, a, Nt.Wd.none{}, term)), Sw9Q0Tz.pick.go(own9, top9, gs, b, x, n, c, d, pt, i1, i2)))

def num.next(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +i: Nat, +z: Nt.Exp, +v: Fl.Val, +ev: {Fl.Val.at(Sp.Pt.e(pt), i) == Some{v} : Maybe<&2, Fl.Val>},
  load: Ss.T(Own9.Is.load(Sl.Env.at(Sp.Pt.env(pt), i))), +term: Ss.T(Fl.Val.is_term(v)), +w: Nt.Wd, g: {Nt.State.exp(SpQ.Pt.state(own9, pt), z, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), w), r: Hp.Ex(Sv.Ad, a => StQ.Has(own9, Sp.Pt.h(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.loc(pt), v, a)),
  i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{z, Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Sl.Code.gen(d, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Sp.Pt.loc(pt), Sl.Exp.any(), ch, cm}))})):
  match r:
    case Tuple{+a, Tuple{g2, _}}:
      +y = Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Sl.Code.gen(d, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Sp.Pt.loc(pt), Sl.Exp.any(), ch, cm}))
      +p2 = {Sp.Pt{Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt)} : Sp.Pt}
      +hl = SpQ0Tz.at.last(own9, top9, x, room, pt, at, w, Sp.Pt.h(pt), Re.Tree.of(v), holds)
      +a2 = Own9Q0Tz.at.set(own9, top9, x, room, pt, i, w, v, ev, load, hl, SpQ0Tz.at.local(own9, top9, x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, ShQ.after.refl(own9, Sp.Pt.h(pt))))
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{z, y}), Lg.run(n, y, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(n, z, y, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, w, g),
        num.at(own9, top9, gs, x, n, t, c, d, Sp.Pt{Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Sp.Pt.loc(pt), v, a, term, g2, i1(p2, a2), i2(p2, a2)))

def num.by(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), z: Nt.Exp, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +i: Nat, +v: Fl.Val, +a: Sv.Ad,
  +ev: {Fl.Val.at(Sp.Pt.e(pt), i) == Some{v} : Maybe<&2, Fl.Val>}, +ez: {Sl.Env.at(Sp.Pt.env(pt), i) == z : Nt.Exp}, +term: Ss.T(Fl.Val.is_term(v)), +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), z, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Exp.local(z, i, Sp.Pt.env(pt), Sp.Pt.n(pt), +z => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2), Sl.Code.gen(d, env2, Sp.Pt.k(pt), n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}))))):
  match z:
    case Nt.Exp.load{+x1, +j1}:
      St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Sl.Code.gen(d, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Sp.Pt.loc(pt), Sl.Exp.any(), ch, cm}), 0n, y => Nt.Ins.let{Nt.Exp.load{x1, j1}, y}, Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs,
        num.next(own9, top9, gs, x, n, t, c, d, room, pt, at, live, i, Nt.Exp.load{x1, j1}, v, ev, (%Equal.sym(Nt.Exp, Sl.Env.at(Sp.Pt.env(pt), i), Nt.Exp.load{x1, j1}, ez) : Ss.T(Own9.Is.load(_)); {==}), term, Sv.Val.word(v, a), g, holds,
          StQ.has.of(own9, Sp.Pt.h(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.Pt.loc(pt), v,
            SeQTz.exp.eval(own9, Sp.Pt.loc(pt), x, fine, Sp.Pt.h(pt), live, Re.Tree.of(v), Sp.tree.value(v), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), SpQ0Tz.at.last(own9, top9, x, room, pt, at, Sv.Val.word(v, a), Sp.Pt.h(pt), Re.Tree.of(v), holds))), i1, i2))
    case Nt.Exp.loc{+l1}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.loc{l1}, v, a, term, g, i1(pt, at), i2(pt, at))
    case Nt.Exp.imm{+w1}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.imm{w1}, v, a, term, g, i1(pt, at), i2(pt, at))
    case Nt.Exp.reg{+j1}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.reg{j1}, v, a, term, g, i1(pt, at), i2(pt, at))
    case Nt.Exp.field{+k1, +x1, +j1}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.field{k1, x1, j1}, v, a, term, g, i1(pt, at), i2(pt, at))
    case Nt.Exp.byte{+x1, +y1}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.byte{x1, y1}, v, a, term, g, i1(pt, at), i2(pt, at))
    case Nt.Exp.op{+o1, +x1, +y1}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.op{o1, x1, y1}, v, a, term, g, i1(pt, at), i2(pt, at))
    case Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.if{o1, x1, y1, u1, v1}, v, a, term, g, i1(pt, at), i2(pt, at))

def num.atom(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), b: Fl.Atom, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +v: Fl.Val, +a: Sv.Ad,
  +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a), i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Atom.local(b, Sp.Pt.env(pt), Sp.Pt.n(pt), +z => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2), Sl.Code.gen(d, env2, Sp.Pt.k(pt), n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}))))):
  match b given:
    case Fl.Atom.loc{+i} Tuple{_, Tuple{g, holds}}:
      num.by(own9, top9, gs, Sl.Env.at(Sp.Pt.env(pt), i), x, fine, n, t, c, d, room, pt, at, live, i, v, a, ev, {==}, term, g, holds, i1, i2)
    case Fl.Atom.imm{+u} Tuple{_, Tuple{g, _}}:
      num.at(own9, top9, gs, x, n, t, c, d, pt, Nt.Exp.imm{Sl.Wd.of(u)}, v, a, term, g, i1(pt, at), i2(pt, at))

def sim.num(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t: Nt.Num, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), i1: Sn9Q0Tz.Continue(own9, top9, gs, x, n, c, room), i2: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.num{t, b, c, d}, p):
  +s = {Fl.State{Fl.Code.num{t, b, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sn.Gen.code(Sl.Code.gen(Fl.Code.num{t, b, c, d}, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)))),
    Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
    +v => +a => ev => term => given => num.atom(own9, top9, gs, b, x, fine, n, t, c, d, room, p, at, SaQ0Tz.at.live(own9, top9, x, room, p, at), v, a, ev, term, given, i1, i2))
