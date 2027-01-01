# sim_two.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_two.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ./told_noted_sim_test.bend as St9Q0Tz
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Select/proofs/own/sim_two.bend as Own9Q
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_num.bend as Su
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl

def with.two(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: SpQ0Tz.At(own9, top9, x, p, room), +a: Fl.Atom, +b: Fl.Atom, fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, +l: Ph.Inner(s),
  -q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step, -r: Nt.Res, o: Own9.Two(Ss.Fix.bs(x), s, Sp.Pt.val(p, a), Sp.Pt.val(p, b), q, f),
  go: @+v: Fl.Val -> @+w: Fl.Val -> @+i: Sv.Ad -> @+j: Sv.Ad -> Ss.T(q(v, w)) -> StQ.Given(own9, p, a, v, i) -> StQ.Given(own9, p, b, w, j) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v, w), r)) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9Q0Tz.ends.wrong(own9, top9, gs, h0, x, y, k, n, s, r, e)
    case Inr{(+v, (+w, (ev, (ew, (t, es)))))}:
      Sn9Q0Tz.ends.go(own9, top9, gs, h0, x, y, k, n, s, l, f(v, w), r, r, es, {==},
        StQ.given.use(own9, p, a, v, Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v, w), r), StQ.given.word(own9, p, a, v, SnQ0Tz.atom.word(own9, top9, a, p, x, fine, room, at, fa, v, ev)), +i => g1 =>
          StQ.given.use(own9, p, b, w, Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v, w), r), StQ.given.word(own9, p, b, w, SnQ0Tz.atom.word(own9, top9, b, p, x, fine, room, at, fb, w, ew)), +j => g2 => go(v, w, i, j, t, g1, g2))))

def pick.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(b, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)))):
  match b:
    case True{}:
      i1
    case False{}:
      i2

def test.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), t: Maybe<&2, Bool>, +x: Ss.Fix, +n: Nat, +r: Nt.Rel, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +eb: Nt.Exp, +v: Fl.Val, +w: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, e1: {Fl.Rel.run(r, v, w) == t : Maybe<&2, Bool>},
  second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)), g1: StQ.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, i), g2: StQ.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), eb, w, j), i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.test(t, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)})):
  match t g1 g2:
    case Some{+b} Tuple{h1, _} Tuple{h2, _}:
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(b, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d))),
        Lr0.run.if(n, b, Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs,
          Own9Q.test.two(own9, Sp.Pt.h(pt), Nt.Test.rel{r}, ea, eb, Sp.Pt.ls(pt), Sv.Val.word(v, i), Sv.Val.word(w, j), b, h1, h2, Su.test.rel(v, r, w, i, j, b, second, e1))),
        pick.go(own9, top9, gs, b, x, n, c, d, pt, i1, i2))
    case None{} _ _:
      Inl{Inl{{==}}}

def test.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +r: Nt.Rel, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +eb: Nt.Exp, +v: Fl.Val, +w: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)),
  g1: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), StQ.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, i)), g2: Gc.And(Ss.T(Re.Val.is_good(w, Re.Place.value{})), StQ.Has(own9, Sp.Pt.h(pt), Sp.Pt.ls(pt), eb, w, j)), i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, pt), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, pt)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.test(Fl.Rel.run(r, v, w), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)})):
  match g1 g2:
    case Tuple{_, h1} Tuple{_, h2}:
      test.go(own9, top9, gs, Fl.Rel.run(r, v, w), x, n, r, c, d, pt, ea, eb, v, w, i, j, {==}, second, h1, h2, i1, i2)

def sim.test(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)),
  i1: Sn9Q0Tz.Sim(own9, top9, gs, x, n, c, p), i2: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, p)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.test{r, a, b, c, d}, p):
  +s = {Fl.State{Fl.Code.test{r, a, b, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +ea = Sp.Pt.exp(p, a)
  +eb = Sp.Pt.exp(p, b)
  St9Q0Tz.ends.or(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, ea, eb, ch, cm}, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    with.two(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, a, b, fa, fb, s, {==}, v => w => Su.Second.ok(Nt.Rel.is_two(r), w), v => w => Fl.Step.test(Fl.Rel.run(r, v, w), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(p, c), Sn.Pt.code(p, d)}),
      Own9.two.step(Sp.Pt.val(p, a), Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => w => Su.Second.ok(Nt.Rel.is_two(r), w), v => w => Fl.Step.test(Fl.Rel.run(r, v, w), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Own9.second.eq(Nt.Rel.is_two(r), Sp.Pt.e(p), b), {==}),
      +v => +w => +i => +j => t => g1 => g2 => test.use(own9, top9, gs, x, n, r, c, d, p, ea, eb, v, w, i, j, t, g1, g2, i1, i2)))
