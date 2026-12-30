# selection: the operation that makes a pair of the quantity Q1 of the components of a pair of
# the quantity Q2
# ==============================================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_pair.bend as Sq
import ./rt_fields.bend as Rf

# Tests
# -----

# the expression a when c, else b
def Exp.pick(c: Bool, a: Nt.Exp, b: Nt.Exp) -> Nt.Exp:
  match c:
    case True{}:
      a
    case False{}:
      b

def if.run(c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +e2: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Nt.State.test(Ss.Here.state(h), o, e1, e2, ls) == Some{c} : Maybe<&2, Bool>},
  g: {Nt.State.exp(Ss.Here.state(h), Exp.pick(c, a, b), ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e1, e2, a, b}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{True{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), a, ls), Nt.State.exp(Hp.State.of(m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{False{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), a, ls), Nt.State.exp(Hp.State.of(m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

# whether the word w is a pair of the quantity Q2, when the expression x gives it
def test.q2(+h: Ss.Here, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Bool, g: {Nt.State.exp(Ss.Here.state(h), x, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{c} : Maybe<&2, Bool>}) -> {Nt.State.test(Ss.Here.state(h), Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls) == Some{c} : Maybe<&2, Bool>}:
  Sw.test.two(h, Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls, w, Nt.Wd.none{}, c, g, Se.exp.imm(h, Nt.Wd.none{}, ls), t)

# The rest of the code
# --------------------

# the value of a after the new cell, at the point after it
def given.next(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Atom.fits(a)),
  +u: Fl.Val, +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +wc: Nt.Wd, +i: Ss.Here, +live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, Sp.Pt.h(pt), i)) -> Hp.Ex(Sv.Ad, l => St.Given(Sp.Pt.local(pt, wc, i), a, u, l)):
  +p1 = Sp.Pt.local(pt, wc, i)
  St.given.word(p1, a, u, Sn.atom.word(a, p1, x, fine, room, Sp.at.local(x, 2n, room, pt, at, wc, i, live, after), fits, u, eu))

# the expression of the last local: the new cell when the expression y gives a pair of the quantity Q2,
# else that word
def Last(+y: Nt.Exp, +m: Nat) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.loc{m}, y}

# the expression of the field i of the new cell
def Field(+y: Nt.Exp, +i: Nat) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, i}, y}

def Rest(+d: Fl.Code, +pt: Sp.Pt) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(pt), Nt.Exp.loc{1n+Sp.Pt.n(pt)}), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))

# the code goes on with the value v, which the word w of the last local holds
def whole.end(+x: Ss.Fix, +n: Nat, +y: Nt.Exp, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +v: Fl.Val, +wc: Nt.Wd, +i: Ss.Here, +live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, Sp.Pt.h(pt), i), +w: Nt.Wd,
  g: {Nt.State.exp(Ss.Here.state(i), Last(y, Sp.Pt.n(pt)), Nt.Wds.snoc(Sp.Pt.ls(pt), wc)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(i, Re.Tree.of(v), w), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn.Continue(x, n, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Nt.Ins.run(n, Nt.Ins.let{Last(y, Sp.Pt.n(pt)), Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Ss.Here.state(i), Ss.Fix.fs(x))):
  +p1 = Sp.Pt.local(pt, wc, i)
  +a1 = Sp.at.local(x, 2n, room, pt, at, wc, i, live, after)
  +p2 = Sp.Pt.local(p1, w, i)
  +a2 = Sp.at.local(x, 0n, room, p1, a1, w, i, live, Sh.after.refl(i))
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Nt.Ins.run(n, Nt.Ins.let{Last(y, Sp.Pt.n(pt)), Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Ss.Here.state(i), Ss.Fix.fs(x)),
    Nt.Ins.run(n, Rest(d, pt), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), wc), w), Ss.Here.state(i), Ss.Fix.fs(x)), Sr.run.let(n, Last(y, Sp.Pt.n(pt)), Rest(d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Ss.Here.state(i), Ss.Fix.fs(x), w, g),
    ih(Sp.Pt.value(p2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v), Sp.at.value(x, room, p2, a2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v, Sp.at.last(x, room, p1, a1, w, i, Re.Tree.of(v), holds), good)))

# A value that is no pair of the quantity Q2
# ------------------------------------------

def same.go(+x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +u: Fl.Val, tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +wc: Nt.Wd, +i: Ss.Here, +live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, Sp.Pt.h(pt), i),
  +l: Sv.Ad, good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(i), Sp.Pt.exp(pt, a), Nt.Wds.snoc(Sp.Pt.ls(pt), wc)) == Some{Sv.Val.word(u, l)} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(i, Re.Tree.of(u), Sv.Val.word(u, l)), ih: Sn.Continue(x, n, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, u), Nt.Ins.run(n, Nt.Ins.let{Last(Sp.Pt.exp(pt, a), Sp.Pt.n(pt)), Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Ss.Here.state(i), Ss.Fix.fs(x))):
  +y = Sp.Pt.exp(pt, a)
  +w = Sv.Val.word(u, l)
  whole.end(x, n, y, d, room, pt, at, u, wc, i, live, after, w,
        if.run(False{}, i, Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Sp.Pt.loc(pt), y, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), w, test.q2(i, y, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), w, False{}, g, tq(l)), g), holds, good, ih)

def same.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +u: Fl.Val, tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +wc: Nt.Wd, +i: Ss.Here, +live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, Sp.Pt.h(pt), i),
  given: Hp.Ex(Sv.Ad, l => St.Given(Sp.Pt.local(pt, wc, i), a, u, l)), ih: Sn.Continue(x, n, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, u), Nt.Ins.run(n, Nt.Ins.let{Last(Sp.Pt.exp(pt, a), Sp.Pt.n(pt)), Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Ss.Here.state(i), Ss.Fix.fs(x))):
  match given:
    case Tuple{+l, Tuple{good, Tuple{g, holds}}}:
      same.go(x, n, a, d, room, pt, at, u, tq, wc, i, live, after, l, good, g, holds, ih)

def same.cell(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(u, l)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, l)),
  tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  tq2: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, u, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Rest(d, pt))):
  +y = Sp.Pt.exp(pt, a)
  +w = Sv.Val.word(u, l)
  +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(u))
  +t = tq(l)
  +f0 = if.run(False{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 0n}, y, Sp.Pt.ls(pt), w, test.q2(Sp.Pt.h(pt), y, Sp.Pt.ls(pt), w, False{}, g, t), g)
  +f1 = if.run(False{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 1n}, y, Sp.Pt.ls(pt), w, test.q2(Sp.Pt.h(pt), y, Sp.Pt.ls(pt), w, False{}, g, t), g)
  Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, u), Nt.Cell.pair{Bk.Quan.Q1{}}, [Field(y, 0n), Field(y, 1n)], Nt.Ins.let{Last(y, Sp.Pt.n(pt)), Rest(d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), [w, w], zs,
    Sc.exps.con(Sp.Pt.h(pt), Field(y, 0n), [Field(y, 1n)], Sp.Pt.ls(pt), w, [w], f0, Sc.exps.one(Sp.Pt.h(pt), Field(y, 1n), Sp.Pt.ls(pt), w, f1)),
    Sh.cell(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(2n, room), pt, at), Nt.Cell.pair{Bk.Quan.Q1{}}, [w, w], zs, So.all.two(Sp.Pt.h(pt), Re.Tree.of(u), Re.Tree.of(u), w, w, holds, holds), {==}, Sa.at.room(x, 2n, room, pt, at, {==})),
    +wc => +i => +live => +after => _ => same.end(x, fine, n, a, d, room, pt, at, u, tq2, wc, i, live, after, given.next(x, fine, a, room, pt, at, fits, u, eu, wc, i, live, after), ih))

# the cell is a pair of two copies of the word of u, which nothing reads
def whole.same(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, given: St.Given(pt, a, u, l),
  tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  tq2: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, u, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Rest(d, pt))):
  match given:
    case Tuple{_, Tuple{g, holds}}:
      same.cell(u, x, fine, n, a, d, room, pt, at, fits, eu, l, g, holds, tq, tq2, ih)

# A pair of the quantity Q2
# -------------------------

def two.end(+u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +wc: Nt.Wd, +i: Ss.Here, +live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, Sp.Pt.h(pt), i), +hc: Ss.Here.holds(i, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), wc), +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Re.Place.value{})),
  given: Hp.Ex(Sv.Ad, l => St.Given(Sp.Pt.local(pt, wc, i), a, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)), ih: Sn.Continue(x, n, d, room)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), Nt.Ins.run(n, Nt.Ins.let{Last(Sp.Pt.exp(pt, a), Sp.Pt.n(pt)), Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Ss.Here.state(i), Ss.Fix.fs(x))):
  match given:
    case Tuple{+l, Tuple{_, Tuple{g, _}}}:
      whole.end(x, n, Sp.Pt.exp(pt, a), d, room, pt, at, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, wc, i, live, after, wc,
        if.run(True{}, i, Nt.Test.pair{Bk.Quan.Q2{}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Sp.Pt.loc(pt), Sp.Pt.exp(pt, a), Nt.Wds.snoc(Sp.Pt.ls(pt), wc), wc,
          test.q2(i, Sp.Pt.exp(pt, a), Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l), True{}, g, {==}), Sq.get.new(x, Nat.add(2n, room), pt, at, wc, i)), hc, good, ih)

# the cell is the pair of the quantity Q1 of the words w1 and w2 of the fields
def two.made(+u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, Re.Place.value{})),
  +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)} : Maybe<&2, Nt.Wd>},
  +w1: Nt.Wd, +w2: Nt.Wd, e1: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 0n}, Sp.Pt.ls(pt)) == Some{w1} : Maybe<&2, Nt.Wd>}, e2: {Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 1n}, Sp.Pt.ls(pt)) == Some{w2} : Maybe<&2, Nt.Wd>},
  +h1: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u1), w1), +h2: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u2), w2), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Rest(d, pt))):
  +y = Sp.Pt.exp(pt, a)
  +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)
  +zs = Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2))
  +t = test.q2(Sp.Pt.h(pt), y, Sp.Pt.ls(pt), w, True{}, g, {==})
  +f0 = if.run(True{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 0n}, y, Sp.Pt.ls(pt), w1, t, e1)
  +f1 = if.run(True{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 1n}, y, Sp.Pt.ls(pt), w2, t, e2)
  +T1 = Fl.Val.is_term(u1)
  +T2 = Fl.Val.is_term(u2)
  +G1 = Re.Val.is_good(u1, Re.Place.value{})
  +G2 = Re.Val.is_good(u2, Re.Place.value{})
  +g3 = K.and.l(T1 && T2 && G1, G2, good)
  +g2 = K.and.l(T1 && T2, G1, g3)
  +tree = So.cell.eq(Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [w1, w2]), Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), zs,
    Sa.pair.data(Bk.Quan.Q1{}, u1, u2, w1, w2, Sa.word.is_data(u1, w1, Sp.Pt.h(pt), K.and.l(T1, T2, g2), K.and.r(T1 && T2, G1, g3), h1), Sa.word.is_data(u2, w2, Sp.Pt.h(pt), K.and.r(T1, T2, g2), K.and.r(T1 && T2 && G1, G2, good), h2)))
  Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), Nt.Cell.pair{Bk.Quan.Q1{}}, [Field(y, 0n), Field(y, 1n)], Nt.Ins.let{Last(y, Sp.Pt.n(pt)), Rest(d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), [w1, w2], zs,
    Sc.exps.con(Sp.Pt.h(pt), Field(y, 0n), [Field(y, 1n)], Sp.Pt.ls(pt), w1, [w2], f0, Sc.exps.one(Sp.Pt.h(pt), Field(y, 1n), Sp.Pt.ls(pt), w2, f1)),
    Sh.cell(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(2n, room), pt, at), Nt.Cell.pair{Bk.Quan.Q1{}}, [w1, w2], zs, So.all.two(Sp.Pt.h(pt), Re.Tree.of(u1), Re.Tree.of(u2), w1, w2, h1, h2), {==}, Sa.at.room(x, 2n, room, pt, at, {==})),
    +wc => +i => +live => +after => hc => two.end(u1, u2, x, n, a, d, room, pt, at, wc, i, live, after, (%tree : Ss.Here.holds(i, _, wc); hc), good,
      given.next(x, fine, a, room, pt, at, fits, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, eu, wc, i, live, after), ih))

def two.loads(+u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, Re.Place.value{})),
  +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)} : Maybe<&2, Nt.Wd>},
  r1: Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 0n}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u1), w))),
  r2: Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(Sp.Pt.state(pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 1n}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(u2), w))), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Rest(d, pt))):
  match r1 r2:
    case Tuple{+w1, Tuple{e1, h1}} Tuple{+w2, Tuple{e2, h2}}:
      two.made(u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, good, g, w1, w2, e1, e2, h1, h2, ih)

def two.cell(+u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, Re.Place.value{})),
  +g: {Sp.Pt.eval(pt, a) == Some{Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(Sp.Pt.h(pt), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Rest(d, pt))):
  +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)
  +zs = Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2))
  +q = Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2})
  +live = Sa.at.live(x, Nat.add(2n, room), pt, at)
  two.loads(u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, good, g,
    Sh.load(x, fine, Sp.Pt.h(pt), live, Nt.Cell.pair{Bk.Quan.Q2{}}, {==}, q, zs, w, holds, 0n, Re.Tree.of(u1), {==}, Sp.tree.value(u1), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), g),
    Sh.load(x, fine, Sp.Pt.h(pt), live, Nt.Cell.pair{Bk.Quan.Q2{}}, {==}, q, zs, w, holds, 1n, Re.Tree.of(u2), {==}, Sp.tree.value(u2), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), g), ih)

def whole.two(+u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, given: St.Given(pt, a, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Rest(d, pt))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      two.cell(u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, good, g, holds, ih)

# The operation
# -------------

def Goal(+x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +pt: Sp.Pt, +v: Fl.Val) -> Data:
  Sn.Pt.goal(x, n, d, pt, v, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Rest(d, pt)))

# the code of the value u of a goes on with Val.whole(u)
def whole.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(u)),
  given: Hp.Ex(Sv.Ad, l => St.Given(pt, a, u, l)), ih: Sn.Continue(x, n, d, room)) -> Goal(x, n, a, d, pt, Fl.Val.whole(u)):
  match u given:
    case Fl.Val.tup{Bk.Quan.Q2{}, +u1, +u2} Tuple{+l, g}:
      whole.two(u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, g, ih)
    case Fl.Val.tup{Bk.Quan.Q1{}, +u1, +u2} Tuple{+l, g}:
      whole.same(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => {==}, +j => {==}, ih)
    case Fl.Val.tup{Bk.Quan.Q0{}, +u1, +u2} Tuple{+l, g}:
      whole.same(Fl.Val.tup{Bk.Quan.Q0{}, u1, u2}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => {==}, +j => {==}, ih)
    case Fl.Val.lab{+k0} Tuple{+l, g}:
      whole.same(Fl.Val.lab{k0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.rfl{} Tuple{+l, g}:
      whole.same(Fl.Val.rfl{}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.opq{} Tuple{+l, g}:
      whole.same(Fl.Val.opq{}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.ctor{+k0, +vs} Tuple{+l, g}:
      whole.same(Fl.Val.ctor{k0, vs}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.ctor{k0, vs}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.ctor{k0, vs}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.nat{+n0} Tuple{+l, g}:
      whole.same(Fl.Val.nat{n0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.u32{+x0} Tuple{+l, g}:
      whole.same(Fl.Val.u32{x0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.u32{x0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.u32{x0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.word{+n0, +w0} Tuple{+l, g}:
      whole.same(Fl.Val.word{n0, w0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.odd{+k0} Tuple{+l, g}:
      whole.same(Fl.Val.odd{k0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.fun{+f0, +vs} Tuple{+l, g}:
      whole.same(Fl.Val.fun{f0, vs}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.fun{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.fun{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.exp{+f0, +vs} Tuple{+l, g}:
      whole.same(Fl.Val.exp{f0, vs}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.exp{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.exp{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.nil{} Tuple{+l, g}:
      whole.same(Fl.Val.nil{}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.con{+x0, +z0} Tuple{+l, g}:
      whole.same(Fl.Val.con{x0, z0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.con{x0, z0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.con{x0, z0}, Bk.Quan.Q2{}, j, term, {==}), ih)

def whole.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +v: Fl.Val, i: So.Mapped(Sp.Pt.val(pt, a), u => Fl.Val.whole(u), v), terms: Ss.T(Fl.Op.is_fine(Fl.Op.whole{a}, Sp.Pt.e(pt))), ih: Sn.Continue(x, n, d, room)) ->
  Goal(x, n, a, d, pt, v):
  match i:
    case Tuple{+u, Tuple{+eu, ew}}:
      %ew : Goal(x, n, a, d, pt, _)
      whole.go(u, x, fine, n, a, d, room, pt, at, fits, eu, So.term.of(Sp.Pt.val(pt, a), u, eu, terms),
        St.given.word(pt, a, u, Sn.atom.word(a, pt, x, fine, Nat.add(2n, room), at, fits, u, eu)), ih)

def sim.whole(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.whole{a})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.whole{a}, d}, p):
  +s = {Fl.State{Fl.Code.op{Fl.Op.whole{a}, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(p), Nt.Exp.loc{1n+Sp.Pt.n(p)}), Sp.Pt.k(p), 2n+Sp.Pt.n(p)), 2n, i => Sl.Whole.ins(Sp.Pt.exp(p, a), Sp.Pt.n(p), i), Sp.Pt.ls(p), Sp.Pt.state(p), Ss.Fix.fs(x),
    So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.whole{a}, Sp.Pt.e(p)), Fl.Op.is_fine(Fl.Op.whole{a}, Sp.Pt.e(p)), v => Sn.Pt.next(p, d, v), Sn.Pt.run(x, p, n, Sl.Whole.ins(Sp.Pt.exp(p, a), Sp.Pt.n(p), Rest(d, p))),
      So.has.step(Fl.Op.run(Fl.Op.whole{a}, Sp.Pt.e(p)), Fl.Op.is_fine(Fl.Op.whole{a}, Sp.Pt.e(p)), Ss.Fix.bs(x), s, v => Sn.Pt.next(p, d, v), {==}, {==}),
      +v => +ev => +terms => whole.op(x, fine, n, a, d, room, p, at, fits, v, So.mapped(Sp.Pt.val(p, a), u => Fl.Val.whole(u), v, ev), terms, ih)))
