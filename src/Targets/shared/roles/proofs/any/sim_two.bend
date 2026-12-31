# sim_two.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_num.bend as Su
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ./sim_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ./sim_test.bend as St9
import ../../../../../Compiler/Select/proofs/sim_two.bend as Own9
import ../closed.bend as Cl

def with.two(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +a: Fl.Atom, +b: Fl.Atom, fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, +l: Ph.Inner(s),
  -q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step, -r: Nt.Res, o: Own9.Two(Ss.Fix.bs(x), s, Sp.Pt.val(p, a), Sp.Pt.val(p, b), q, f),
  go: @+v: Fl.Val -> @+w: Fl.Val -> @+i: Sv.Ad -> @+j: Sv.Ad -> Ss.T(q(v, w)) -> St.Given(p, a, v, i) -> St.Given(p, b, w, j) -> Ss9.Ends(gs, h0, x, y, k, n, f(v, w), r)) -> Ss9.Ends(gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9.ends.wrong(gs, h0, x, y, k, n, s, r, e)
    case Inr{(+v, (+w, (ev, (ew, (t, es)))))}:
      Sn9.ends.go(gs, h0, x, y, k, n, s, l, f(v, w), r, r, es, {==},
        St.given.use(p, a, v, Ss9.Ends(gs, h0, x, y, k, n, f(v, w), r), St.given.word(p, a, v, Sn.atom.word(a, p, x, fine, room, at, fa, v, ev)), +i => g1 =>
          St.given.use(p, b, w, Ss9.Ends(gs, h0, x, y, k, n, f(v, w), r), St.given.word(p, b, w, Sn.atom.word(b, p, x, fine, room, at, fb, w, ew)), +j => g2 => go(v, w, i, j, t, g1, g2))))

def pick.go(+gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, i1: Sn9.Sim(gs, x, n, c, pt), i2: Sn9.Sim(gs, x, n, d, pt)) ->
  Ss9.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(b, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)))):
  match b:
    case True{}:
      i1
    case False{}:
      i2

def test.go(+gs: Cl.Funs(), t: Maybe<&2, Bool>, +x: Ss.Fix, +n: Nat, +r: Nt.Rel, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +eb: Nt.Exp, +v: Fl.Val, +w: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, e1: {Fl.Rel.run(r, v, w) == t : Maybe<&2, Bool>},
  second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)), g1: St.Has(Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, i), g2: St.Has(Sp.Pt.h(pt), Sp.Pt.ls(pt), eb, w, j), i1: Sn9.Sim(gs, x, n, c, pt), i2: Sn9.Sim(gs, x, n, d, pt)) ->
  Ss9.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.test(t, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)})):
  match t g1 g2:
    case Some{+b} Tuple{h1, _} Tuple{h2, _}:
      St9.ends.same(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(b, c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)}), Sn9.Pt.run(gs, x, pt, n, Sr.Pick(b, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d))),
        Sr.run.if(n, b, Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), gs,
          Own9.test.two(Sp.Pt.h(pt), Nt.Test.rel{r}, ea, eb, Sp.Pt.ls(pt), Sv.Val.word(v, i), Sv.Val.word(w, j), b, h1, h2, Su.test.rel(v, r, w, i, j, b, second, e1))),
        pick.go(gs, b, x, n, c, d, pt, i1, i2))
    case None{} _ _:
      Inl{(0n, {==})}

def test.use(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +r: Nt.Rel, +c: Fl.Code, +d: Fl.Code, +pt: Sp.Pt, +ea: Nt.Exp, +eb: Nt.Exp, +v: Fl.Val, +w: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)),
  g1: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), St.Has(Sp.Pt.h(pt), Sp.Pt.ls(pt), ea, v, i)), g2: Gc.And(Ss.T(Re.Val.is_good(w, Re.Place.value{})), St.Has(Sp.Pt.h(pt), Sp.Pt.ls(pt), eb, w, j)), i1: Sn9.Sim(gs, x, n, c, pt), i2: Sn9.Sim(gs, x, n, d, pt)) ->
  Ss9.Ends(gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.test(Fl.Rel.run(r, v, w), c, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9.Pt.run(gs, x, pt, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(pt, c), Sn.Pt.code(pt, d)})):
  match g1 g2:
    case Tuple{_, h1} Tuple{_, h2}:
      test.go(gs, Fl.Rel.run(r, v, w), x, n, r, c, d, pt, ea, eb, v, w, i, j, {==}, second, h1, h2, i1, i2)

def sim.test(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, room), fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)),
  i1: Sn9.Sim(gs, x, n, c, p), i2: Sn9.Sim(gs, x, n, d, p)) -> Sn9.Sim(gs, x, n, Fl.Code.test{r, a, b, c, d}, p):
  +s = {Fl.State{Fl.Code.test{r, a, b, c, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  +ea = Sp.Pt.exp(p, a)
  +eb = Sp.Pt.exp(p, b)
  St9.ends.or(gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, ea, eb, ch, cm}, Sp.Pt.ls(p), Sp.Pt.state(p), gs,
    with.two(gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, a, b, fa, fb, s, {==}, v => w => Su.Second.ok(Nt.Rel.is_two(r), w), v => w => Fl.Step.test(Fl.Rel.run(r, v, w), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9.Pt.run(gs, x, p, n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Pt.code(p, c), Sn.Pt.code(p, d)}),
      Own9.two.step(Sp.Pt.val(p, a), Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => w => Su.Second.ok(Nt.Rel.is_two(r), w), v => w => Fl.Step.test(Fl.Rel.run(r, v, w), c, d, Sp.Pt.e(p), Sp.Pt.fs(p)), Own9.second.eq(Nt.Rel.is_two(r), Sp.Pt.e(p), b), {==}),
      +v => +w => +i => +j => t => g1 => g2 => test.use(gs, x, n, r, c, d, p, ea, eb, v, w, i, j, t, g1, g2, i1, i2)))
