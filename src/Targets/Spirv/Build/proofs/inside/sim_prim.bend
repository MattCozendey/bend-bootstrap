# sim_prim.bend of Compiler/Select/proofs, with Flow in one block all the time: Ends of sim_spec.bend here. Made by a script

import Base
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_prim.bend as Own9
import ./sim_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/impl.bend as Sl
import ./sim_atoms.bend as Sa9
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./sim_test.bend as St9
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_num.bend as Su
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/sim_two.bend as Sw
import ./sim_op.bend as So9

def prim.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +z: Nt.Number, +good: Ss.T(Own9.Number.good(z)), ih: Sn9.Continue(x, n, d, room)) -> Ss9.Ends(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Number.val(z)), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sl.Wd.of(Fl.Number.val(z))), Sp.Pt.state(pt), Ss.Fix.fs(x))):
  Sa9.bind.point(x, n, d, 0n, room, pt, at, Fl.Number.val(z), Sp.Pt.h(pt), Sa.at.live(x, room, pt, at), Sh.after.refl(Sp.Pt.h(pt)), Sl.Wd.of(Fl.Number.val(z)), Sp.flat.holds(Fl.Number.val(z), Sp.Pt.h(pt), Own9.number.flat(z, good)), Sp.flat.good(Fl.Number.val(z), Own9.number.flat(z, good)), ih)

def prim.fits(grows: Bool, +x: Ss.Fix, +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +z: Nt.Number, +good: Ss.T(Own9.Number.good(z)), +g: {Nt.State.exp(Sp.Pt.state(pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}, ih: Sn9.Continue(x, n, d, room)) -> Sn9.Pt.goal(x, n, d, pt, Fl.Number.val(z), Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(grows, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}):
  match grows:
    case False{}:
      St9.ends.same(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Number.val(z)), Sn.Pt.run(x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(False{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sl.Wd.of(Fl.Number.val(z))), Sp.Pt.state(pt), Ss.Fix.fs(x)), Sr.run.let(n, Own9.Prim.exp(pt, p, a, b), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), Sl.Wd.of(Fl.Number.val(z)), g),
        prim.point(x, n, d, room, pt, at, z, good, ih))
    case True{}:
      +w = Sl.Wd.of(Fl.Number.val(z))
      +c2 = {Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d)) : Nt.Ins}
      St9.ends.same(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Number.val(z)), Sn.Pt.run(x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), Ss.Fix.fs(x)),
        Equal.trans(Nt.Res, Sn.Pt.run(x, pt, n, Nt.Ins.let{Own9.Prim.exp(pt, p, a, b), Sl.Prim.ins(True{}, Sp.Pt.n(pt), Sn.Pt.bind(pt, d))}), Nt.Ins.run(n, c2, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.state(pt), Ss.Fix.fs(x)), Sr.run.let(n, Own9.Prim.exp(pt, p, a, b), c2, Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), w, g),
          St.run.one(n, False{}, Nt.Test.none{}, Sp.Pt.loc(pt), Sl.Ins.memory(), Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Ss.Fix.fs(x), w, Sa.at.new(x, room, pt, at, w, Sp.Pt.h(pt)), Own9.flat.some(z))),
        prim.point(x, n, d, room, pt, at, z, good, ih))

def more.lift(+x: Ss.Fix, +n: Nat, +t: Fl.Step, +u: Fl.Step, +r: Nt.Res, h: Own9.More.or(x, n, t, r)) -> Gc.Alt(Ss9.Ends(x, Sn.Code.steps(x), 1n, n, u, r), Ss.Ends.memory(x, t, r)):
  match h:
    case Inl{mo}:
      Inl{Inr{Inr{Inl{mo}}}}
    case Inr{me}:
      Inr{me}

def prim.if(b0: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +z: Nt.Number, +y: Nt.Number, +y2: Nt.Number, +eb: {Own9.Number.good(z) == b0 : Bool}, gy: Ss.T(Own9.Number.good(y)), er: {Nt.Prim.run(p, y, y2) == Some{z} : Maybe<&2, Nt.Number>}, g: {Nt.State.exp(Sp.Pt.state(pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)) == Nt.Wd.fit(Nt.Number.wd(z)) : Maybe<&2, Nt.Wd>}, ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}, ih: Sn9.Continue(x, n, d, room)) -> Gc.Alt(Sn9.Pt.goal(x, n, d, pt, Fl.Number.val(z), Own9.Prim.ins(pt, p, a, b, d)), Ss.Ends.memory(x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn.Pt.run(x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  match b0:
    case True{}:
      Inl{prim.fits(Sl.Prim.grows(p), x, n, p, a, b, d, room, pt, at, z, eb, Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Sp.Pt.state(pt), Own9.Prim.exp(pt, p, a, b), Sp.Pt.ls(pt)), Nt.Wd.fit(Nt.Number.wd(z)), Some{Sl.Wd.of(Fl.Number.val(z))}, g,
        (%Equal.sym(Nt.Wd, Nt.Number.wd(z), Sl.Wd.of(Fl.Number.val(z)), Own9.number.wd(z, eb)) : {Nt.Wd.fit(_) == Some{Sl.Wd.of(Fl.Number.val(z))} : Maybe<&2, Nt.Wd>}; Own9.number.fit(z, eb))), ih)}
    case False{}:
      more.lift(x, n, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn.Pt.next(pt, d, Fl.Number.val(z)), Sn.Pt.run(x, pt, n, Own9.Prim.ins(pt, p, a, b, d)), Own9.prim.not(Sl.Prim.grows(p), x, fine, n, p, a, b, d, room, pt, at, z, y, y2, {==}, eb, gy, er, g, ev))

def prim.last(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{t} : Maybe<&2, Fl.Val>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)), +i: Sv.Ad, +j: Sv.Ad, o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), g1: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, g2: {Sp.Pt.eval(pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>},
  +y: Nt.Number, +z: Nt.Number, +en: {Fl.Val.number(u) == Some{y} : Maybe<&2, Nt.Number>}, +er: {Nt.Prim.run(p, y, Fl.Number.or(Fl.Val.number(v))) == Some{z} : Maybe<&2, Nt.Number>}, +q: {Fl.Number.val(z) == t : Fl.Val}, ih: Sn9.Continue(x, n, d, room)) -> Gc.Alt(Sn9.Pt.goal(x, n, d, pt, t, Own9.Prim.ins(pt, p, a, b, d)), Ss.Ends.memory(x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn.Pt.run(x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  %q : Gc.Alt(Sn9.Pt.goal(x, n, d, pt, _, Own9.Prim.ins(pt, p, a, b, d)), Ss.Ends.memory(x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn.Pt.run(x, pt, n, Own9.Prim.ins(pt, p, a, b, d))))
  prim.if(Own9.Number.good(z), x, fine, n, p, a, b, d, room, pt, at, z, y, Fl.Number.or(Fl.Val.number(v)), {==}, Own9.number.good(u, y, o1, en), er,
    So.op.two(Sp.Pt.h(pt), Nt.Op.prim{p}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(u, i), Sv.Val.word(v, j), Nt.Wd.fit(Nt.Number.wd(z)), g1, g2, Own9.prim.run(p, u, v, i, j, y, z, en, second, er)),
    (%Equal.sym(Fl.Val, Fl.Number.val(z), t, q) : {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{_} : Maybe<&2, Fl.Val>}; ev), ih)

def prim.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +u: Fl.Val, +v: Fl.Val, +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{t} : Maybe<&2, Fl.Val>}, second: Ss.T(Su.Second.ok(Nt.Prim.is_two(p), v)), i1: Hp.Ex(Sv.Ad, j => St.Given(pt, a, u, j)), i2: Hp.Ex(Sv.Ad, j => St.Given(pt, b, v, j)),
  r: Own9.Inv(p, Fl.Val.number(u), Fl.Number.or(Fl.Val.number(v)), t), ih: Sn9.Continue(x, n, d, room)) -> Gc.Alt(Sn9.Pt.goal(x, n, d, pt, t, Own9.Prim.ins(pt, p, a, b, d)), Ss.Ends.memory(x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn.Pt.run(x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  match i1 i2 r:
    case Tuple{+i, Tuple{o1, Tuple{g1, _}}} Tuple{+j, Tuple{_, Tuple{g2, _}}} Tuple{+y, Tuple{+z, Tuple{en, Tuple{er, q}}}}:
      prim.last(x, fine, n, p, a, b, d, room, pt, at, u, v, t, ev, second, i, j, o1, g1, g2, y, z, en, er, q, ih)

def prim.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.prim{p, a, b})), +t: Fl.Val, +ev: {Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt)) == Some{t} : Maybe<&2, Fl.Val>}, terms: Ss.T(Fl.Op.is_fine(Fl.Op.prim{p, a, b}, Sp.Pt.e(pt))), i: So.Both(Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), x => y => Fl.Prim.run(p, x, y), t), ih: Sn9.Continue(x, n, d, room)) -> Gc.Alt(Sn9.Pt.goal(x, n, d, pt, t, Own9.Prim.ins(pt, p, a, b, d)), Ss.Ends.memory(x, Sn.Pt.step(pt, Fl.Code.op{Fl.Op.prim{p, a, b}, d}), Sn.Pt.run(x, pt, n, Own9.Prim.ins(pt, p, a, b, d)))):
  match i:
    case Tuple{+u, Tuple{+v, Tuple{+e1, Tuple{+e2, e3}}}}:
      prim.go(x, fine, n, p, a, b, d, room, pt, at, u, v, t, ev, Own9.second.is(p, b, Sp.Pt.e(pt), v, e2, terms),
        St.given.word(pt, a, u, Sn.atom.word(a, pt, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}), Fl.Atom.fits(a), K.and.l(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits)), u, e1)),
        St.given.word(pt, b, v, Sn.atom.word(b, pt, x, fine, room, at, K.and.r(Nt.Op.is_valid(Nt.Op.prim{p}) && Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v, e2)), Own9.inv(Fl.Val.number(u), p, Fl.Number.or(Fl.Val.number(v)), t, e3), ih)

def large.if(+x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -t: Fl.Step, -r: Nt.Res, es: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, i: Gc.Alt(Ss9.Ends(x, y, k, n, t, r), Ss.Ends.memory(x, Fl.Step.next{s}, r))) -> Ss9.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match i:
    case Inl{h}:
      Sn9.ends.go(x, y, k, n, s, l, t, r, r, es, {==}, h)
    case Inr{h}:
      Inr{Inr{Inr{Inl{h}}}}

def with.large(+x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: So.Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(b) -> Gc.Alt(Ss9.Ends(x, y, k, n, f(v), r), Ss.Ends.memory(x, Fl.Step.next{s}, r))) -> Ss9.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{fine, es}}}}:
      large.if(x, y, k, n, s, l, f(v), r, es, go(v, ev, fine))

def sim.prim(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.prim{p, a, b})), ih: Sn9.Continue(x, n, d, room)) -> Sn9.Sim(x, n, Fl.Code.op{Fl.Op.prim{p, a, b}, d}, p0):
  +s = {Fl.State{Fl.Code.op{Fl.Op.prim{p, a, b}, d}, Sp.Pt.e(p0), Sp.Pt.fs(p0)} : Fl.State}
  St9.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(p0), Nt.Exp.loc{Sp.Pt.n(p0)}), Sp.Pt.k(p0), 1n+Sp.Pt.n(p0)), 0n, i => Sl.Op.ins(Fl.Op.prim{p, a, b}, Sp.Pt.env(p0), Sp.Pt.n(p0), i), Sp.Pt.ls(p0), Ss.Here.state(Sp.Pt.h(p0)), Ss.Fix.fs(x),
    with.large(x, Sn.Code.steps(x), 1n, n, s, {==}, Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), v => Sn.Pt.next(p0, d, v), Sn.Pt.run(x, p0, n, Sl.Op.ins(Fl.Op.prim{p, a, b}, Sp.Pt.env(p0), Sp.Pt.n(p0), Sn.Pt.bind(p0, d))),
      So.has.step(Fl.Op.run(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), Fl.Op.is_fine(Fl.Op.prim{p, a, b}, Sp.Pt.e(p0)), Ss.Fix.bs(x), s, v => Sn.Pt.next(p0, d, v), {==}, {==}),
      +t => +ev => +terms => prim.op(x, fine, n, p, a, b, d, room, p0, at, fits, t, ev, terms, So.both(Fl.Atom.val(Sp.Pt.e(p0), a), Fl.Atom.val(Sp.Pt.e(p0), b), x => y => Fl.Prim.run(p, x, y), t, ev), ih)))

def pick.go(+x: Ss.Fix, +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +v: Fl.Val, +u: Fl.Val, +w: Fl.Val, +c: Bool, ec: {Fl.Rel.run(r, u, w) == Some{c} : Maybe<&2, Bool>}, second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)), i1: Hp.Ex(Sv.Ad, j => St.Given(pt, a, u, j)), i2: Hp.Ex(Sv.Ad, j => St.Given(pt, b, w, j)),
  i3: Hp.Ex(Sv.Ad, j => St.Given(pt, Fl.Pick.atom(c, y1, y2), v, j)), ih: Sn9.Continue(x, n, d, room)) -> Sn9.Pt.goal(x, n, d, pt, v, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d)}):
  match i1 i2 i3:
    case Tuple{+i, Tuple{_, Tuple{g1, _}}} Tuple{+j, Tuple{_, Tuple{g2, _}}} Tuple{+l, Tuple{good, Tuple{g3, holds}}}:
      St9.ends.same(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Sn.Pt.run(x, pt, n, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d)}), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, l)), Sp.Pt.state(pt), Ss.Fix.fs(x)),
        Sr.run.let(n, Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), Sv.Val.word(v, l), Own9.if.exp(c, Sp.Pt.h(pt), Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.env(pt), y1, y2, Sp.Pt.ls(pt), Sv.Val.word(v, l),
          Sw.test.two(Sp.Pt.h(pt), Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(u, i), Sv.Val.word(w, j), c, g1, g2, Su.test.rel(u, r, w, i, j, c, second, ec)), g3)),
        Sa9.bind.point(x, n, d, 0n, room, pt, at, v, Sp.Pt.h(pt), Sa.at.live(x, room, pt, at), Sh.after.refl(Sp.Pt.h(pt)), Sv.Val.word(v, l), holds, good, ih))

def pick.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2})), +v: Fl.Val, terms: Ss.T(Fl.Op.is_fine(Fl.Op.pick{r, a, b, y1, y2}, Sp.Pt.e(pt))), i: Own9.Picked(Sp.Pt.e(pt), r, Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), y1, y2, v), ih: Sn9.Continue(x, n, d, room)) -> Sn9.Pt.goal(x, n, d, pt, v, Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.exp(pt, y1), Sp.Pt.exp(pt, y2)}, Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u, Tuple{+w, Tuple{+c, Tuple{+e1, Tuple{+e2, Tuple{e3, e4}}}}}}:
      pick.go(x, n, r, a, b, y1, y2, d, room, pt, at, v, u, w, c, e3, Own9.rel.second(Sp.Pt.e(pt), r, b, w, e2, terms),
        St.given.word(pt, a, u, Sn.atom.word(a, pt, x, fine, room, at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), u, e1)),
        St.given.word(pt, b, w, Sn.atom.word(b, pt, x, fine, room, at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits))), w, e2)),
        St.given.word(pt, Fl.Pick.atom(c, y1, y2), v, Sn.atom.word(Fl.Pick.atom(c, y1, y2), pt, x, fine, room, at, Own9.pick.fits(c, y1, y2, K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b), Fl.Atom.fits(y1), K.and.l(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)),
          K.and.r(Fl.Atom.fits(a) && Fl.Atom.fits(b) && Fl.Atom.fits(y1), Fl.Atom.fits(y2), fits)), v, e4)), ih)

def sim.pick(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +y1: Fl.Atom, +y2: Fl.Atom, +d: Fl.Code, +room: Nat, +p0: Sp.Pt, +at: Sp.At(x, p0, room), +fits: Ss.T(Fl.Op.fits(Fl.Op.pick{r, a, b, y1, y2})), ih: Sn9.Continue(x, n, d, room)) -> Sn9.Sim(x, n, Fl.Code.op{Fl.Op.pick{r, a, b, y1, y2}, d}, p0):
  So9.step.op(x, n, p0, Fl.Op.pick{r, a, b, y1, y2}, d,
    +v => +ev => +terms => pick.op(x, fine, n, r, a, b, y1, y2, d, room, p0, at, fits, v, terms, Own9.picked(Fl.Atom.val(Sp.Pt.e(p0), a), Fl.Atom.val(Sp.Pt.e(p0), b), Sp.Pt.e(p0), r, y1, y2, v, ev), ih))
