# sim_test.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as Own9Q
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/leg_test.bend as LtQ0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_test.bend as Own9
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Shared/proofs/kit.bend as K

def with.one(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: SpQ0Tz.At(own9, top9, x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, +l: Ph.Inner(s), -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.One(Ss.Fix.bs(x), s, Sp.Pt.val(p, b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(Fl.Val.is_term(v)) -> Own9Q.Given(own9, p, b, v, a) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v), r)) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}: Sn9Q0Tz.ends.wrong(own9, top9, gs, h0, x, y, k, n, s, r, e)
    case Inr{(+v, (+ev, (term, es)))}:
      Sn9Q0Tz.ends.go(own9, top9, gs, h0, x, y, k, n, s, l, f(v), r, r, es, {==},
        Own9Q.given.use(own9, p, b, v, Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v), r), Own9Q.given.word(own9, p, b, v, SnQ0Tz.atom.word(own9, top9, b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, term, g)))

def with.any(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: SpQ0Tz.At(own9, top9, x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, +l: Ph.Inner(s), -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.Any(Ss.Fix.bs(x), s, Sp.Pt.val(p, b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>} -> Own9Q.Given(own9, p, b, v, a) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v), r)) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}: Sn9Q0Tz.ends.wrong(own9, top9, gs, h0, x, y, k, n, s, r, e)
    case Inr{(+v, (+ev, es))}:
      Sn9Q0Tz.ends.go(own9, top9, gs, h0, x, y, k, n, s, l, f(v), r, r, es, {==},
        Own9Q.given.use(own9, p, b, v, Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v), r), Own9Q.given.word(own9, p, b, v, SnQ0Tz.atom.word(own9, top9, b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, g)))

def ends.halt(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, n, Fl.Step.stuck{}, Lg.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs)):
  Inr{Inl{((0n, {==}), Inl{(SsQ.Here.state(own9, h), LtQ0.stuck.run(own9, n, ls, h, fs))})}}

def ends.same(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, q)) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, r):
  %Equal.sym(Nt.Res, r, q, g) : Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, _)
  h

def ends.with(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +g: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  h: Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, f(Sn.Gen.code(g)), ls, s, fs))) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, Sn.Gen.code(Sl.Gen.with(g, m, f)), ls, s, fs)):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.with(g, m, f)), f(Sn.Gen.code(g)), Sn.code.with(g, m, f)) : Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, _, ls, s, fs))
  h

def ends.or(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +g: Sl.Gen, +i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  h: Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, f(Sn.Gen.code(g), Sn.Gen.code(i)), ls, s, fs))) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, Sn.Gen.code(Sl.Gen.or(g, i, f)), ls, s, fs)):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or(g, i, f)), f(Sn.Gen.code(g), Sn.Gen.code(i)), Sn.code.or(g, i, f)) : Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, t, Lg.run(n, _, ls, s, fs))
  h

def if.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt,
  ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, d), Sl.Ins.stuck()))):
  match b:
    case True{}: ih
    case False{}: ends.halt(own9, top9, gs, x, Sn.Code.steps(x), 1n, n, Sp.Pt.ls(pt), Sp.Pt.h(pt), gs)

def data.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Own9Q.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, a)), ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}),
    Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sl.Ins.stuck()})):
  (good, (w, _)) = given
  +c = Sn.Pt.code(pt, d)
  +b = Fl.Val.is_data(v)
  ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), c, Sl.Ins.stuck()}),
    Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, c, Sl.Ins.stuck())),
    LtQ0.run.one(own9, n, b, Nt.Test.data{}, ea, c, Sl.Ins.stuck(), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), w, Sv.test.data(v, a, term, good)),
    if.go(own9, top9, gs, b, x, n, d, pt, ih))

def sim.data(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, p)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.data{b, d}, p):
  +s = {Fl.State{Fl.Code.data{b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +g = Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p))
  +ea = Sp.Pt.exp(p, b)
  ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g, 0n, i => Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), i, Sl.Ins.stuck()}, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, Sp.Pt.e(p), Sp.Pt.fs(p)}),
      Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), Sn.Gen.code(g), Sl.Ins.stuck()}),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, Sp.Pt.e(p), Sp.Pt.fs(p)}), {==}, {==}),
      +v => +a => ev => +term => given => data.use(own9, top9, gs, x, n, d, p, ea, v, a, term, given, ih)))

def rfl.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Own9Q.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, a)), ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.rfl(v, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sl.Ins.stuck()})):
  (_, (w, _)) = given
  +c = Sn.Pt.code(pt, d)
  +b = Sv.Is.rfl(v)
  %Equal.sym(Fl.Step, Fl.Step.rfl(v, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Fl.Step.if(b, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Own9.step.rfl(v, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)})) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, _, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), c, Sl.Ins.stuck()}))
  ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), c, Sl.Ins.stuck()}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, c, Sl.Ins.stuck())),
    LtQ0.run.one(own9, n, b, Nt.Test.rfl{}, ea, c, Sl.Ins.stuck(), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), w, Sv.test.rfl(v, a, Nt.Wd.none{}, term)), if.go(own9, top9, gs, b, x, n, d, pt, ih))

def sim.rfl(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, p)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.rfl{b, d}, p):
  +s = {Fl.State{Fl.Code.rfl{b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +g = Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p))
  +ea = Sp.Pt.exp(p, b)
  ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g, 0n, i => Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), i, Sl.Ins.stuck()}, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.rfl(v, Fl.State{d, Sp.Pt.e(p), Sp.Pt.fs(p)}), Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), Sn.Gen.code(g), Sl.Ins.stuck()}),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.rfl(v, Fl.State{d, Sp.Pt.e(p), Sp.Pt.fs(p)}), {==}, {==}),
      +v => +a => ev => +term => given => rfl.use(own9, top9, gs, x, n, d, p, ea, v, a, term, given, ih)))

def mat.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), b: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +w: Nt.Wd, g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(Nt.Test.is_lab{}, w, Nt.Wd.none{}) == Some{b2} : Maybe<&2, Bool>},
  i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Mat.step(b, b2, Fl.State{c, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, c), Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sl.Ins.stuck()}))):
  match b b2:
    case True{} _: i1
    case False{} True{}:
      ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, d), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sl.Ins.stuck()}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Pt.code(pt, d)),
        LtQ0.run.one(own9, n, True{}, Nt.Test.is_lab{}, ea, Sn.Pt.code(pt, d), Sl.Ins.stuck(), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, w, g, t), i2)
    case False{} False{}:
      ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sl.Ins.stuck()}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.stuck()),
        LtQ0.run.one(own9, n, False{}, Nt.Test.is_lab{}, ea, Sn.Pt.code(pt, d), Sl.Ins.stuck(), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, w, g, t), ends.halt(own9, top9, gs, x, Sn.Code.steps(x), 1n, n, Sp.Pt.ls(pt), Sp.Pt.h(pt), gs))

def mat.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Own9Q.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, a)), i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.mat(v, j, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), Sn.Pt.code(pt, c), Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sl.Ins.stuck()}})):
  (_, (+w, _)) = given
  +y = Sn.Pt.code(pt, c)
  +z = {Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sl.Ins.stuck()} : Nt.Ins}
  +b = Sv.Is.lab(v, j)
  %Equal.sym(Fl.Step, Fl.Step.mat(v, j, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Own9.Mat.step(b, Sv.Is.label(v), Fl.State{c, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Own9.step.mat(v, j, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt))) : Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, _, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), y, z}))
  ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Own9.Mat.step(b, Sv.Is.label(v), Fl.State{c, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Fl.State{d, Sp.Pt.e(pt), Sp.Pt.fs(pt)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), y, z}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, y, z)),
    LtQ0.run.one(own9, n, b, Nt.Test.lab{j}, ea, y, z, Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), w, Sv.test.lab(v, j, a, Nt.Wd.none{}, term)),
    mat.go(own9, top9, gs, b, Sv.Is.label(v), x, n, c, d, pt, ea, Sv.Val.word(v, a), w, Sv.test.label(v, a, Nt.Wd.none{}, term), i1, i2))

def sim.mat(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), fits: Ss.T(Fl.Atom.fits(b)), i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, p), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, p)) ->
  Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.mat{b, j, c, d}, p):
  +s = {Fl.State{Fl.Code.mat{b, j, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +ea = Sp.Pt.exp(p, b)
  ends.or(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.mat(v, j, c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), Sn.Pt.code(p, c), Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Pt.code(p, d), Sl.Ins.stuck()}}),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.mat(v, j, c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => +term => given => mat.use(own9, top9, gs, x, n, j, c, d, p, ea, v, a, term, given, i1, i2)))

def more.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +a: Sv.Ad, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), w: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>},
  i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.more(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sn.Pt.code(pt, c)})):
  Fv.val.at.f2(11n, 12n, Fl.Step, v, u => Fl.Step.more(u, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), _ => Fl.Step.wrong{},
    u => st => Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(u, a)} : Maybe<&2, Nt.Wd>} -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, st, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sn.Pt.code(pt, c)})),
    +_ => _ => _ => Inl{Inl{{==}}}, {==},
    _ => w0 => ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, d), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sn.Pt.code(pt, c)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Pt.code(pt, d)),
      LtQ0.run.one(own9, n, True{}, Nt.Test.nil{}, ea, Sn.Pt.code(pt, d), Sn.Pt.code(pt, c), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Nt.Wd.nil{}, w0, {==}), i2),
    +a1 => +b1 => gd0 => w0 => ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, c), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sn.Pt.code(pt, c)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Pt.code(pt, c)),
      LtQ0.run.one(own9, n, False{}, Nt.Test.nil{}, ea, Sn.Pt.code(pt, d), Sn.Pt.code(pt, c), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(Fl.Val.con{a1, b1}, a), w0,
        Own9.nil.con(b1, a1, a, K.and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), gd0)))), i1))(good, w)

def more.has(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +a: Sv.Ad, given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Own9Q.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, a)),
  i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.more(v, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Pt.code(pt, d), Sn.Pt.code(pt, c)})):
  (good, (w, _)) = given
  more.use(own9, top9, gs, v, x, n, c, d, pt, ea, a, good, w, i1, i2)

def sim.more(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), fits: Ss.T(Fl.Atom.fits(b)), i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, p), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, p)) ->
  Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.more{b, c, d}, p):
  +s = {Fl.State{Fl.Code.more{b, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +ea = Sp.Pt.exp(p, b)
  ends.or(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), ch => cm => Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), cm, ch}, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    with.any(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.more(v, c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Pt.code(p, d), Sn.Pt.code(p, c)}),
      Sn.any.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.more(v, c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => given => more.has(own9, top9, gs, v, x, n, c, d, p, ea, a, given, i1, i2)))
