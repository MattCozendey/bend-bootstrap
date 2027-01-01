# sim_local.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ./site_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ./sim_test.bend as St9
import ./sim_two.bend as Sw9
import ../../../../../Compiler/Select/proofs/sim_local.bend as Own9
import ../closed.bend as Cl
import ./site.bend as Kx

def num.at(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +z: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), g: {Nt.State.exp(Sp.Pt.state(pt), z, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, i1: Sn9.Sim(gs, x, n, c, pt), i2: Sn9.Sim(gs, x, n, d, pt)) -> Kx.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm})))):
  +b = Fl.Val.is_num(t, v)
  St9.ends.or(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sl.Code.gen(c, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.k(pt), Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, St9.ends.same(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)}), Sn9.Pt.run(gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d))), Kx.run.one(n, b, Nt.Test.num{t}, z, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), g, Sv.test.num(v, t, a, Nt.Wd.none{}, term)), Sw9.pick.go(gs, b, x, n, c, d, pt, i1, i2)))

def num.next(+gs: Kx.Gs, +x: Ss.Fix, +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), +live: Ss.Here.live(x, Sp.Pt.h(pt)), +i: Nat, +z: Nt.Exp, +v: Fl.Val, +ev: {Fl.Val.at(Sp.Pt.e(pt), i) == Some{v} : Maybe<&2, Fl.Val>}, load: Ss.T(Own9.Is.load(Sl.Env.at(Sp.Pt.env(pt), i))), +term: Ss.T(Fl.Val.is_term(v)), +w: Nt.Wd, g: {Nt.State.exp(Sp.Pt.state(pt), z, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), w), r: Hp.Ex(Sv.Ad, a => St.Has(Sp.Pt.h(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.loc(pt), v, a)), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Kx.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Nt.Ins.let{z, Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Sl.Code.gen(d, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Sp.Pt.loc(pt), Sl.Exp.any(), ch, cm}))})):
  match r:
    case Tuple{+a, Tuple{g2, _}}:
      +y = Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Sl.Code.gen(d, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Sp.Pt.loc(pt), Sl.Exp.any(), ch, cm}))
      +p2 = {Sp.Pt{Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt)} : Sp.Pt}
      +hl = Sp.at.last(x, room, pt, Kx.at0(gs, x, pt, room, at), w, Sp.Pt.h(pt), Re.Tree.of(v), holds)
      +l2 = Kx.at.local(gs, x, 0n, room, pt, at, w, Sp.Pt.h(pt), live, Sh.after.refl(Sp.Pt.h(pt)))
      +a2 = {(Own9.at.set(x, room, pt, i, w, v, ev, load, hl, Kx.at0(gs, x, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), room, l2)), Kx.ok(gs, x, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), room, l2)) : Kx.At(gs, x, p2, room)}
      St9.ends.same(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Nt.Ins.let{z, y}), Kx.run(n, y, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), gs), Kx.run.let(n, z, y, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, w, g), num.at(gs, x, n, t, c, d, Sp.Pt{Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Sp.Pt.loc(pt), v, a, term, g2, i1(p2, Kx.hs(gs), a2), i2(p2, Kx.hs(gs), a2)))

def num.by(+gs: Kx.Gs, z: Nt.Exp, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), +live: Ss.Here.live(x, Sp.Pt.h(pt)), +i: Nat, +v: Fl.Val, +a: Sv.Ad, +ev: {Fl.Val.at(Sp.Pt.e(pt), i) == Some{v} : Maybe<&2, Fl.Val>}, +ez: {Sl.Env.at(Sp.Pt.env(pt), i) == z : Nt.Exp}, +term: Ss.T(Fl.Val.is_term(v)), +g: {Nt.State.exp(Sp.Pt.state(pt), z, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) -> Kx.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Sn.Gen.code(Sl.Exp.local(z, i, Sp.Pt.env(pt), Sp.Pt.n(pt), +z => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2), Sl.Code.gen(d, env2, Sp.Pt.k(pt), n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}))))):
  match z:
    case Nt.Exp.load{+x1, +j1}:
      St9.ends.with(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Sl.Code.gen(d, Sl.Env.set(Sp.Pt.env(pt), i, Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Sp.Pt.loc(pt), Sl.Exp.any(), ch, cm}), 0n, y => Nt.Ins.let{Nt.Exp.load{x1, j1}, y}, Sp.Pt.ls(pt), Sp.Pt.state(pt), gs, num.next(gs, x, n, t, c, d, room, pt, at, live, i, Nt.Exp.load{x1, j1}, v, ev, (%Equal.sym(Nt.Exp, Sl.Env.at(Sp.Pt.env(pt), i), Nt.Exp.load{x1, j1}, ez) : Ss.T(Own9.Is.load(_)); {==}), term, Sv.Val.word(v, a), g, holds, St.has.of(Sp.Pt.h(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.Pt.loc(pt), v, Se.exp.eval(Sp.Pt.loc(pt), x, fine, Sp.Pt.h(pt), live, Re.Tree.of(v), Sp.tree.value(v), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), Sp.at.last(x, room, pt, Kx.at0(gs, x, pt, room, at), Sv.Val.word(v, a), Sp.Pt.h(pt), Re.Tree.of(v), holds))), i1, i2))
    case Nt.Exp.loc{+l1}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.loc{l1}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))
    case Nt.Exp.imm{+w1}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.imm{w1}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))
    case Nt.Exp.reg{+j1}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.reg{j1}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))
    case Nt.Exp.field{+k1, +x1, +j1}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.field{k1, x1, j1}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))
    case Nt.Exp.byte{+x1, +y1}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.byte{x1, y1}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))
    case Nt.Exp.op{+o1, +x1, +y1}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.op{o1, x1, y1}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))
    case Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.if{o1, x1, y1, u1, v1}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))

def num.atom(+gs: Kx.Gs, b: Fl.Atom, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Kx.At(gs, x, pt, room), +live: Ss.Here.live(x, Sp.Pt.h(pt)), +v: Fl.Val, +a: Sv.Ad, +ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(v)), given: St.Given(pt, b, v, a), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) -> Kx.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Sn.Gen.code(Sl.Atom.local(b, Sp.Pt.env(pt), Sp.Pt.n(pt), +z => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(c, env2, Sp.Pt.k(pt), n2), Sl.Code.gen(d, env2, Sp.Pt.k(pt), n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}))))):
  match b given:
    case Fl.Atom.loc{+i} Tuple{_, Tuple{g, holds}}:
      num.by(gs, Sl.Env.at(Sp.Pt.env(pt), i), x, fine, n, t, c, d, room, pt, at, live, i, v, a, ev, {==}, term, g, holds, i1, i2)
    case Fl.Atom.imm{+u} Tuple{_, Tuple{g, _}}:
      num.at(gs, x, n, t, c, d, pt, Nt.Exp.imm{Sl.Wd.of(u)}, v, a, term, g, i1(pt, Kx.hs(gs), at), i2(pt, Kx.hs(gs), at))

def sim.num(+gs: Kx.Gs, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Num, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Kx.At(gs, x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), i1: Sn9.Continue(gs, x, n, c, room), i2: Sn9.Continue(gs, x, n, d, room)) ->
  Sn9.Sim(gs, x, n, Fl.Code.num{t, b, c, d}, p):
  +s = {Fl.State{Fl.Code.num{t, b, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9.with.one(gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9.Pt.run(gs, x, p, n, Sn.Gen.code(Sl.Code.gen(Fl.Code.num{t, b, c, d}, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)))), Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.pick(Fl.Val.is_num(t, v), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}), +v => +a => ev => term => given => num.atom(gs, b, x, fine, n, t, c, d, room, p, at, Sa.at.live(x, room, p, Kx.at0(gs, x, p, room, at)), v, a, ev, term, given, i1, i2))
