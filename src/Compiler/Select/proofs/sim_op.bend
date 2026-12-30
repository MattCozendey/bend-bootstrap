# selection: the operations that make a cell
# ==========================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./valid.bend as Vd
import ./valid_head.bend as H
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa

# The step of an operation
# ------------------------

# s is wrong, or m is some value v and s goes to f(v)
def Has(+bs: List<&2, Fl.Block>, +s: Fl.State, +m: Maybe<&2, Fl.Val>, +fine: Bool, -f: Fl.Val -> Fl.Step) -> Data:
  Gc.Alt({Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}, Hp.Ex(Fl.Val, v => Gc.And({m == Some{v} : Maybe<&2, Fl.Val>}, Gc.And(Ss.T(fine), {Fl.State.step(bs, s) == f(v) : Fl.Step}))))

def has.step(m: Maybe<&2, Fl.Val>, b: Bool, +bs: List<&2, Fl.Block>, +s: Fl.State, -f: Fl.Val -> Fl.Step, e: {Fl.State.is_fine(s) == b : Bool}, g: {Fl.State.step.of(bs, s) == Fl.Step.with(m, f) : Fl.Step}) -> Has(bs, s, m, b, f):
  match m b:
    case Some{+v} True{}:
      Inr{(v, ({==}, ({==}, Sn.step.fine(bs, s, f(v), e, g))))}
    case Some{_} False{}:
      Inl{Sn.step.unfine(bs, s, e)}
    case None{} b0:
      Inl{Sw.step.bad(b0, bs, s, e, g)}

def with.op(-x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(b) -> Ss.Ends(x, y, k, n, f(v), r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{fine, es}}}}:
      Sn.ends.go(x, y, k, n, s, f(v), r, r, es, {==}, go(v, ev, fine))

# An ordinary operation writes one local before the continuation.
def step.op(+x: Ss.Fix, +n: Nat, +pt: Sp.Pt, +o: Fl.Op, +d: Fl.Code,
  go: @+v: Fl.Val -> {Fl.Op.run(o, Sp.Pt.e(pt)) == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(Fl.Op.is_fine(o, Sp.Pt.e(pt))) ->
    Sn.Pt.goal(x, n, d, pt, v, Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d)))) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, Fl.Code.op{o, d}),
    Sn.Pt.run(x, pt, n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(pt), Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Fl.Op.room(o), i => Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), i))))):
  +s = {Fl.State{Fl.Code.op{o, d}, Sp.Pt.e(pt), Sp.Pt.fs(pt)} : Fl.State}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(pt), Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Fl.Op.room(o),
    i => Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), i), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x),
    with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(o, Sp.Pt.e(pt)), Fl.Op.is_fine(o, Sp.Pt.e(pt)), v => Sn.Pt.next(pt, d, v),
      Sn.Pt.run(x, pt, n, Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d))),
      has.step(Fl.Op.run(o, Sp.Pt.e(pt)), Fl.Op.is_fine(o, Sp.Pt.e(pt)), Ss.Fix.bs(x), s, v => Sn.Pt.next(pt, d, v), {==}, {==}), go))

# two atoms that have values
def Both(+a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, w => Gc.And({a == Some{u} : Maybe<&2, Fl.Val>}, Gc.And({b == Some{w} : Maybe<&2, Fl.Val>}, {f(u, w) == Some{v} : Maybe<&2, Fl.Val>}))))

def both(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val -> Maybe<&2, Fl.Val>, +v: Fl.Val, e: {Maybe.bind(&2, Fl.Val, Fl.Val, a, x => Maybe.bind(&2, Fl.Val, Fl.Val, b, y => f(x, y))) == Some{v} : Maybe<&2, Fl.Val>}) -> Both(a, b, f, v):
  match a b:
    case Some{+u} Some{+w}:
      (u, (w, ({==}, ({==}, e))))
    case Some{+u} None{}:
      K.none.some(Fl.Val, Both(Some{u}, None{}, f, v), v, e)
    case None{} +b0:
      K.none.some(Fl.Val, Both(None{}, b0, f, v), v, e)

def term.of(-m: Maybe<&2, Fl.Val>, +u: Fl.Val, e: {m == Some{u} : Maybe<&2, Fl.Val>}, h: Ss.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})))) -> Ss.T(Fl.Val.is_term(u)):
  %e : Ss.T(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
  h

# Pairs
# -----

def all.two(h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +w: Nt.Wd, +y: Nt.Wd, a: Ss.Here.holds(h, z1, w), b: Ss.Here.holds(h, z2, y)) -> Ss.Here.all(h, Re.Pair.trees(z1, z2), [w, y]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, (b, Unit{}))

# the new local w has the cell of the value v
def cell.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(a, room)), +v: Fl.Val, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == Re.Tree.of(v) : Gc.Tree},
  +len: {List.length(&2, Nt.Wd, ws) == a : Nat}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn.Continue(x, n, d, room),
  +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(List.length(&2, Nt.Wd, ws), Sp.Pt.h(pt), i), +holds: Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x))):
  Sa.bind.point(x, n, d, a, room, pt, at, v, i, live, (%len : Ss.Here.after(_, Sp.Pt.h(pt), i); after), w, (%tree : Ss.Here.holds(i, _, w); holds), good, ih)

def cell.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(a, room)), +v: Fl.Val, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree,
  exps: {Nt.State.exps(Sp.Pt.state(pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +all: Ss.Here.all(Sp.Pt.h(pt), zs, ws), +shape: Hp.Cell.shape(t, ws), +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == Re.Tree.of(v) : Gc.Tree},
  +len: {List.length(&2, Nt.Wd, ws) == a : Nat}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, v, Nt.Ins.cell{t, es, Sn.Pt.bind(pt, d)}):
  Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), t, es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), ws, zs, exps,
    Sh.cell(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(a, room), pt, at), t, ws, zs, all, shape, (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), a, len) : Ss.Here.room(Sp.Pt.h(pt), _); Sa.at.room(x, a, room, pt, at, (%len : Ss.T(Nat.is_lt(0n, _)); Sh.shape.some(t, ws, shape))))),
    +w => +i => +live => +after => +holds => cell.point(x, n, d, a, room, pt, at, v, t, ws, zs, tree, len, good, ih, w, i, live, after, holds))

def cell.eq(+t: Nt.Cell, +a: Bool, +b: Bool, +zs: Gc.Tree, e: {a == b : Bool}) -> {Gc.Tree.cell{t, a, zs} == Gc.Tree.cell{t, b, zs} : Gc.Tree}:
  Equal.cong(Bool, Gc.Tree, d => Gc.Tree.cell{t, d, zs}, a, b, e)

def tup.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +u1: Fl.Val, +u2: Fl.Val, w1: Sn.Atom.word(pt, a, u1), w2: Sn.Atom.word(pt, b, u2),
  +t1: Ss.T(Fl.Val.is_term(u1)), +t2: Ss.T(Fl.Val.is_term(u2)), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.tup{q1, u1, u2}, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      cell.op(x, fine, n, d, 2n, room, pt, at, Fl.Val.tup{q1, u1, u2}, Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], [w, y], Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2)),
        Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), w, [y], g1, Sc.exps.one(Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), y, g2)), all.two(Sp.Pt.h(pt), Re.Tree.of(u1), Re.Tree.of(u2), w, y, h1, h2), {==},
        cell.eq(Nt.Cell.pair{q1}, Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]), Fl.Val.is_data(Fl.Val.tup{q1, u1, u2}), Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2)),
          Sa.pair.data(q1, u1, u2, w, y, Sa.word.is_data(u1, w, Sp.Pt.h(pt), t1, o1, h1), Sa.word.is_data(u2, y, Sp.Pt.h(pt), t2, o2, h2))), {==},
        K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2) && Re.Val.is_good(u1, Re.Place.value{}), Re.Val.is_good(u2, Re.Place.value{}), K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2), Re.Val.is_good(u1, Re.Place.value{}),
          K.and.i(Fl.Val.is_term(u1), Fl.Val.is_term(u2), t1, t2), o1), o2), ih)

def tup.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.tup{q1, a, b})), +v: Fl.Val,
  i: Both(Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), x => y => Some{Fl.Val.tup{q1, x, y}}, v), +terms: Ss.T(Fl.Op.is_fine(Fl.Op.tup{q1, a, b}, Sp.Pt.e(pt))), ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, v, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u1, Tuple{+u2, Tuple{+e1, Tuple{+e2, e3}}}}:
      %K.some.inj(Fl.Val, Fl.Val.tup{q1, u1, u2}, v, e3) : Sn.Pt.goal(x, n, d, pt, _, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      tup.go(x, fine, n, q1, a, b, d, room, pt, at, u1, u2, Sn.atom.word(a, pt, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u1, e1), Sn.atom.word(b, pt, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u2, e2),
        term.of(Sp.Pt.val(pt, a), u1, e1, K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atom.is_term(Sp.Pt.e(pt), b), terms)), term.of(Sp.Pt.val(pt, b), u2, e2, K.and.r(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atom.is_term(Sp.Pt.e(pt), b), terms)), ih)

def sim.tup(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.tup{q1, a, b})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.tup{q1, a, b}, d}, p):
  step.op(x, n, p, Fl.Op.tup{q1, a, b}, d,
    +v => +ev => +terms => tup.op(x, fine, n, q1, a, b, d, room, p, at, fits, v, both(Sp.Pt.val(p, a), Sp.Pt.val(p, b), x => y => Some{Fl.Val.tup{q1, x, y}}, v, ev), terms, ih))

def Mapped(+m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, vs => Gc.And({m == Some{vs} : Maybe<&2, Fl.Val>}, {f(vs) == v : Fl.Val}))

def some.eq(-a: Fl.Val, -b: Fl.Val, e: {Some{a} == Some{b} : Maybe<&2, Fl.Val>}) -> {a == b : Fl.Val}:
  %e : {a == Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}) : Fl.Val}
  {==}

def mapped(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Val, +v: Fl.Val, e: {Maybe.map(&2, Fl.Val, Fl.Val, f, m) == Some{v} : Maybe<&2, Fl.Val>}) -> Mapped(m, f, v):
  match m:
    case Some{+vs}:
      (vs, ({==}, some.eq(f(vs), v, e)))
    case None{}:
      K.none.some(Fl.Val, Mapped(None{}, f, v), v, e)

# Functions and thunks
# --------------------

def after.up(+a: Nat, +r: Gc.Regs, +m: List<&2, Nt.Wd>, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, after: Ss.Here.after(0n, Ss.Here{m, r, g, new, old}, Ss.Here{m, r, g, new, old})) -> Ss.Here.after(a, Ss.Here{m, r, g, new, old}, Ss.Here{m, r, g, new, old}):
  match after:
    case Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Gc.Regs.hp(r), Nat.add(a, Gc.Regs.hp(r)), l, Sh.le.up(a, Gc.Regs.hp(r)))))))

def after.same(+a: Nat, h: Ss.Here) -> Ss.Here.after(a, h, h):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      after.up(a, r, m, g, new, old, Sh.after.refl(Ss.Here{m, r, g, new, old}))

# the first word of a cell of m words
def fun.shape(+m: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, -x: Nat, e: {x == m : Nat}, len: {m == 1n+List.length(&2, Nt.Wd, ws) : Nat}, low: Gc.Le(2n, m), high: Gc.Le(x, Nt.Cell.limit())) -> Hp.Cell.shape(Nt.Cell.fun{}, Con{Nt.Wd.hdr{m, f}, ws}):
  (len, (low, (%e : Gc.Le(_, Nt.Cell.limit()); high)))

# the first word of a cell of m words
def exp.shape(+m: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, -x: Nat, e: {x == m : Nat}, len: {m == 1n+List.length(&2, Nt.Wd, ws) : Nat}, low: Gc.Le(2n, m), high: Gc.Le(x, Nt.Cell.limit())) -> Hp.Cell.shape(Nt.Cell.exp{}, Con{Nt.Wd.hdr{m, f}, ws}):
  (len, (low, (%e : Gc.Le(_, Nt.Cell.limit()); high)))

# the first word of a cell of m words
def frame.shape(+m: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, -x: Nat, e: {x == m : Nat}, len: {m == 1n+List.length(&2, Nt.Wd, ws) : Nat}, low: Gc.Le(2n, m), high: Gc.Le(x, Nt.Cell.limit())) -> Hp.Cell.shape(Nt.Cell.frame{}, Con{Nt.Wd.hdr{m, f}, ws}):
  (len, (low, (%e : Gc.Le(_, Nt.Cell.limit()); high)))

def held.eq(+n: Nat, +p: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, e: {n == 1n+p : Nat}) -> {Gc.Tree.cell{t, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}} == Re.Held.tree(n, w, t, f, xs) : Gc.Tree}:
  %Equal.sym(Nat, n, 1n+p, e) : {Gc.Tree.cell{t, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}} == Re.Held.tree(_, w, t, f, xs) : Gc.Tree}
  {==}

# the number of the values, as Select counts them
def rest.length(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +env: Sl.Env, +e: Fl.Val, +vs: Fl.Val, h: {Fl.Atom.vals(e, Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Val.length(vs) == 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)) : Nat}:
  %Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), Sa.exps.length(rest, env)) : {Fl.Val.length(vs) == 1n+_ : Nat}
  Sa.vals.length(Con{a, rest}, e, vs, h)

def Fields.header(+pt: Sp.Pt, +f: Nt.Fn, +rest: List<&2, Fl.Atom>) -> Nt.Wd:
  Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), f}

def fun.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  high: Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()), +len: {Fl.Val.length(vs) == 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)) : Nat}, w: Sa.Atoms.word(pt, Con{a, rest}, vs), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.fun{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Sa.all.length(Sp.Pt.h(pt), vs, ws, good, all), len)
      cell.op(x, fine, n, d, 2n+List.length(&2, Fl.Atom, rest), room, pt, at, Fl.Val.fun{f, vs}, Nt.Cell.fun{}, Con{Nt.Exp.imm{Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest})}, Con{Fields.header(pt, f, rest), ws}, Gc.Tree.con{Gc.Tree.leaf{Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{})},
        Sc.exps.con(Sp.Pt.h(pt), Nt.Exp.imm{Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest}), Sp.Pt.ls(pt), Fields.header(pt, f, rest), ws, Se.exp.imm(Sp.Pt.h(pt), Fields.header(pt, f, rest), Sp.Pt.ls(pt)), g),
        Sa.all.con(Sp.Pt.h(pt), Gc.Tree.leaf{Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{}), Fields.header(pt, f, rest), ws, Sp.leaf.here(Sp.Pt.h(pt), Fields.header(pt, f, rest), {==}), all),
        fun.shape(2n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), f, ws, Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, rest), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), List.length(&2, Fl.Atom, rest), Sa.exps.length(rest, Sp.Pt.env(pt)))),
          Equal.cong(Nat, Nat, x => 1n+x, 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), List.length(&2, Nt.Wd, ws), Equal.sym(Nat, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), K.le.add(2n, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest))), high),
        held.eq(Fl.Val.length(vs), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), len),
        (%Sa.exps.length(rest, Sp.Pt.env(pt)) : {1n+List.length(&2, Nt.Wd, ws) == 2n+_ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), good, ih)

def fun.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.fun{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  (fits, high) = p
  fun.con(x, fine, n, f, a, rest, d, room, pt, at, vs, ev, high, rest.length(a, rest, Sp.Pt.env(pt), Sp.Pt.e(pt), vs, ev), Sa.atoms.word(Con{a, rest}, pt, x, fine, Nat.add(2n+List.length(&2, Fl.Atom, rest), room), at, fits, vs, ev), ih)

def fun.go(as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), fits: Vd.T(Fl.Atoms.hold(as, 1n)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.fun{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, ev) : Sn.Pt.goal(x, n, d, pt, Fl.Val.fun{f, _}, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d)))
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.fun{f, Fl.Val.nil{}}), Sn.Pt.run(x, pt, n, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.fun{f}), Sp.Pt.state(pt), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.imm{Nt.Wd.fun{f}}, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), Nt.Wd.fun{f}, Se.exp.imm(Sp.Pt.h(pt), Nt.Wd.fun{f}, Sp.Pt.ls(pt))),
        Sa.bind.point(x, n, d, 1n, room, pt, at, Fl.Val.fun{f, Fl.Val.nil{}}, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(1n, room), pt, at), after.same(1n, Sp.Pt.h(pt)), Nt.Wd.fun{f}, Sp.leaf.here(Sp.Pt.h(pt), Nt.Wd.fun{f}, {==}), {==}, ih))
    case Con{+a, +rest}:
      fun.pair(x, fine, n, f, a, rest, d, room, pt, at, vs, ev, H.hold.con(a, rest, 1n, fits), ih)

def fun.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Atoms.hold(as, 1n)), +v: Fl.Val,
  i: Mapped(Fl.Atom.vals(Sp.Pt.e(pt), as), vs => Fl.Val.fun{f, vs}, v), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, v, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Sn.Pt.goal(x, n, d, pt, _, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d)))
      fun.go(as, x, fine, n, f, d, room, pt, at, fits, vs, ev, ih)

def sim.fun(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.fun{f, as})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.fun{f, as}, d}, p):
  step.op(x, n, p, Fl.Op.fun{f, as}, d,
    +v => +ev => +terms => fun.op(x, fine, n, f, as, d, room, p, at, fits, v, mapped(Fl.Atom.vals(Sp.Pt.e(p), as), vs => Fl.Val.fun{f, vs}, v, ev), ih))

def exp.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  high: Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()), +len: {Fl.Val.length(vs) == 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)) : Nat}, w: Sa.Atoms.word(pt, Con{a, rest}, vs), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.exp{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Sa.all.length(Sp.Pt.h(pt), vs, ws, good, all), len)
      cell.op(x, fine, n, d, 2n+List.length(&2, Fl.Atom, rest), room, pt, at, Fl.Val.exp{f, vs}, Nt.Cell.exp{}, Con{Nt.Exp.imm{Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest})}, Con{Fields.header(pt, f, rest), ws}, Gc.Tree.con{Gc.Tree.leaf{Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{})},
        Sc.exps.con(Sp.Pt.h(pt), Nt.Exp.imm{Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest}), Sp.Pt.ls(pt), Fields.header(pt, f, rest), ws, Se.exp.imm(Sp.Pt.h(pt), Fields.header(pt, f, rest), Sp.Pt.ls(pt)), g),
        Sa.all.con(Sp.Pt.h(pt), Gc.Tree.leaf{Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{}), Fields.header(pt, f, rest), ws, Sp.leaf.here(Sp.Pt.h(pt), Fields.header(pt, f, rest), {==}), all),
        exp.shape(2n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), f, ws, Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, rest), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), List.length(&2, Fl.Atom, rest), Sa.exps.length(rest, Sp.Pt.env(pt)))),
          Equal.cong(Nat, Nat, x => 1n+x, 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), List.length(&2, Nt.Wd, ws), Equal.sym(Nat, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), K.le.add(2n, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest))), high),
        held.eq(Fl.Val.length(vs), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), len),
        (%Sa.exps.length(rest, Sp.Pt.env(pt)) : {1n+List.length(&2, Nt.Wd, ws) == 2n+_ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), good, ih)

def exp.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, Fl.Val.exp{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  (fits, high) = p
  exp.con(x, fine, n, f, a, rest, d, room, pt, at, vs, ev, high, rest.length(a, rest, Sp.Pt.env(pt), Sp.Pt.e(pt), vs, ev), Sa.atoms.word(Con{a, rest}, pt, x, fine, Nat.add(2n+List.length(&2, Fl.Atom, rest), room), at, fits, vs, ev), ih)

def exp.go(as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), fits: Vd.T(Fl.Atoms.hold(as, 1n)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, ih: Sn.Continue(x, n, d, room)) ->
  Sn.Pt.goal(x, n, d, pt, Fl.Val.exp{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, ev) : Sn.Pt.goal(x, n, d, pt, Fl.Val.exp{f, _}, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d)))
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.exp{f, Fl.Val.nil{}}), Sn.Pt.run(x, pt, n, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))), Nt.Ins.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.exp{f}), Sp.Pt.state(pt), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.imm{Nt.Wd.exp{f}}, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.state(pt), Ss.Fix.fs(x), Nt.Wd.exp{f}, Se.exp.imm(Sp.Pt.h(pt), Nt.Wd.exp{f}, Sp.Pt.ls(pt))),
        Sa.bind.point(x, n, d, 1n, room, pt, at, Fl.Val.exp{f, Fl.Val.nil{}}, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(1n, room), pt, at), after.same(1n, Sp.Pt.h(pt)), Nt.Wd.exp{f}, Sp.leaf.here(Sp.Pt.h(pt), Nt.Wd.exp{f}, {==}), {==}, ih))
    case Con{+a, +rest}:
      exp.pair(x, fine, n, f, a, rest, d, room, pt, at, vs, ev, H.hold.con(a, rest, 1n, fits), ih)

def exp.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Atoms.hold(as, 1n)), +v: Fl.Val,
  i: Mapped(Fl.Atom.vals(Sp.Pt.e(pt), as), vs => Fl.Val.exp{f, vs}, v), ih: Sn.Continue(x, n, d, room)) -> Sn.Pt.goal(x, n, d, pt, v, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Sn.Pt.goal(x, n, d, pt, _, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d)))
      exp.go(as, x, fine, n, f, d, room, pt, at, fits, vs, ev, ih)

def sim.exp(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.exp{f, as})), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.exp{f, as}, d}, p):
  step.op(x, n, p, Fl.Op.exp{f, as}, d,
    +v => +ev => +terms => exp.op(x, fine, n, f, as, d, room, p, at, fits, v, mapped(Fl.Atom.vals(Sp.Pt.e(p), as), vs => Fl.Val.exp{f, vs}, v, ev), ih))

# Frames
# ------

def high.of(-x: Nat, -m: Nat, e: {x == m : Nat}, h: Gc.Le(x, Nt.Cell.limit())) -> Gc.Le(m, Nt.Cell.limit()):
  %e : Gc.Le(_, Nt.Cell.limit())
  h

def push.con(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, p: K.P2(Vd.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(2n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()))) ->
  K.P2(Vd.T(Fl.Atoms.fit(Con{a, rest})), Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, Con{a, rest})), Nt.Cell.limit())):
  (fits, high) = p
  (fits, high.of(Nat.add(2n, 1n+List.length(&2, Fl.Atom, rest)), Nat.add(2n, List.length(&2, Fl.Atom, Con{a, rest})), {==}, high))

def push.high(as: List<&2, Fl.Atom>, h: Vd.T(Fl.Atoms.hold(as, 2n))) -> K.P2(Vd.T(Fl.Atoms.fit(as)), Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, as)), Nt.Cell.limit())):
  match as:
    case Nil{}:
      ({==}, {==})
    case Con{+a, +rest}:
      push.con(a, rest, H.hold.con(a, rest, 2n, h))

def frames.eq(+m: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, e: {m == 2n+Fl.Val.length(vs) : Nat}) ->
  {Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{m, f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}} == Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}) : Gc.Tree}:
  %Equal.sym(Nat, m, 2n+Fl.Val.length(vs), e) : {Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{_, f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}} == Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}) : Gc.Tree}
  {==}

# the code goes on with the new frame in a new local
def frame.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(a, room)), +f: Nt.Fn, +vs: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), ih: Sn.Continue(x, n, d, room),
  +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, Sp.Pt.h(pt), i), +holds: Ss.Here.holds(i, Re.Frames.tree(Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}), w)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x))):
  +p1 = Sp.Pt.local(pt, w, i)
  ih(Sp.Pt.frame(p1, Sp.Pt.loc(pt), Fl.Frame{f, vs}), Sp.at.frame(x, room, p1, Sp.at.local(x, a, room, pt, at, w, i, live, after), Sp.Pt.loc(pt), f, vs, Sp.at.last(x, Nat.add(a, room), pt, at, w, i, Re.Frames.tree(Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}), holds), good))

def push.made(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(a, room)), +f: Nt.Fn, +vs: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), ih: Sn.Continue(x, n, d, room), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree,
  tree: {Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, ws), zs} == Re.Frames.tree(Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}) : Gc.Tree}, len: {List.length(&2, Nt.Wd, ws) == a : Nat},
  +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(List.length(&2, Nt.Wd, ws), Sp.Pt.h(pt), i), holds: Ss.Here.holds(i, Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, ws), zs}, w)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Ss.Here.state(i), Ss.Fix.fs(x))):
  frame.point(x, n, d, a, room, pt, at, f, vs, good, ih, w, i, live, (%len : Ss.Here.after(_, Sp.Pt.h(pt), i); after), (%tree : Ss.Here.holds(i, _, w); holds))

def push.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +vs: Fl.Val, +lv: {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat}, high: Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, as)), Nt.Cell.limit()),
  w1: Sa.Atoms.word(pt, as, vs), w2: Se.Evals(Sp.Pt.k(pt), Re.Frames.tree(Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)), ih: Sn.Continue(x, n, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Sn.Pt.run(x, pt, n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt)))})):
  match w1 w2:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}} Tuple{+wk, Tuple{gk, hk}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.all.length(Sp.Pt.h(pt), vs, ws, good, all), lv)
      +ys = {Con{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}} : List<&2, Nt.Wd>}
      +zs = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Gc.Tree.con{Re.Frames.tree(Sp.Pt.fs(pt)), Re.Val.tree(vs, True{})}} : Gc.Tree}
      +len = {Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : {List.length(&2, Nt.Wd, ys) == Nat.add(2n, List.length(&2, Fl.Atom, as)) : Nat}}
      Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt))), Sp.Pt.ls(pt), Sp.Pt.h(pt), Ss.Fix.fs(x), ys, zs,
        Sc.exps.con(Sp.Pt.h(pt), Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}, Sp.Pt.ls(pt), Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}, Se.exp.imm(Sp.Pt.h(pt), Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Sp.Pt.ls(pt)), Sc.exps.con(Sp.Pt.h(pt), Sp.Pt.k(pt), Sp.Pt.exps(pt, as), Sp.Pt.ls(pt), wk, ws, gk, g)),
        Sh.cell(x, fine, Sp.Pt.h(pt), Sa.at.live(x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), pt, at), Nt.Cell.frame{}, ys, zs,
          Sa.all.con(Sp.Pt.h(pt), Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Gc.Tree.con{Re.Frames.tree(Sp.Pt.fs(pt)), Re.Val.tree(vs, True{})}, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}, Sp.leaf.here(Sp.Pt.h(pt), Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, {==}), Sa.all.con(Sp.Pt.h(pt), Re.Frames.tree(Sp.Pt.fs(pt)), Re.Val.tree(vs, True{}), wk, ws, hk, all)),
          frame.shape(Nat.add(2n, List.length(&2, Fl.Atom, as)), f, Con{wk, ws}, Nat.add(2n, List.length(&2, Fl.Atom, as)), {==}, Equal.sym(Nat, List.length(&2, Nt.Wd, ys), Nat.add(2n, List.length(&2, Fl.Atom, as)), len), K.le.add(2n, List.length(&2, Fl.Atom, as)), high),
          (%Equal.sym(Nat, List.length(&2, Nt.Wd, ys), Nat.add(2n, List.length(&2, Fl.Atom, as)), len) : Ss.Here.room(Sp.Pt.h(pt), _); Sa.at.room(x, Nat.add(2n, List.length(&2, Fl.Atom, as)), room, pt, at, {==}))),
        +w => +i => live => after => holds => push.made(x, n, d, Nat.add(2n, List.length(&2, Fl.Atom, as)), room, pt, at, f, vs, good, ih, ys, zs,
          frames.eq(Nat.add(2n, List.length(&2, Fl.Atom, as)), f, vs, Sp.Pt.fs(pt), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, as), Fl.Val.length(vs), Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), lv))), len, w, i, live, after, holds))

def push.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: Sp.At(x, pt, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atoms.fit(as)), Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, as)), Nt.Cell.limit())), ih: Sn.Continue(x, n, d, room)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Sn.Pt.run(x, pt, n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt)))})):
  (fits, high) = p
  push.go(x, fine, n, f, as, d, room, pt, at, vs, Sa.vals.length(as, Sp.Pt.e(pt), vs, ev), high, Sa.atoms.word(as, pt, x, fine, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), at, fits, vs, ev), Sn.frame.word(pt, x, fine, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), at), ih)

def sim.push(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +fits: Vd.T(Fl.Atoms.hold(as, 2n)), ih: Sn.Continue(x, n, d, room)) -> Sn.Sim(x, n, Fl.Code.push{f, as, d}, p):
  +s = {Fl.State{Fl.Code.push{f, as, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.loc(p), 1n+Sp.Pt.n(p)), Nat.add(2n, List.length(&2, Fl.Atom, as)), i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(p), Sp.Pt.exps(p, as)}}, i}, Sp.Pt.ls(p), Sp.Pt.state(p), Ss.Fix.fs(x),
    with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Atom.vals(Sp.Pt.e(p), as), True{}, vs => Fl.Step.next{Fl.State{d, Sp.Pt.e(p), Con{Fl.Frame{f, vs}, Sp.Pt.fs(p)}}}, Sn.Pt.run(x, p, n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(p), Sp.Pt.exps(p, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.loc(p), 1n+Sp.Pt.n(p)))}),
      has.step(Fl.Atom.vals(Sp.Pt.e(p), as), True{}, Ss.Fix.bs(x), s, vs => Fl.Step.next{Fl.State{d, Sp.Pt.e(p), Con{Fl.Frame{f, vs}, Sp.Pt.fs(p)}}}, {==}, {==}),
      +vs => +ev => _ => push.op(x, fine, n, f, as, d, room, p, at, vs, ev, push.high(as, fits), ih)))

# Operations of words
# -------------------

def op.two(h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +e2: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), e2, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Op.run(o, w, y) == r : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{o, e, e2}, ls) == r : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r0, g0), e, ls), Some{w}, g1) : {Nt.Exp.op.run(o, _, Nt.State.exp(Hp.State.of(m, r0, g0), e2, ls)) == r : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r0, g0), e2, ls), Some{y}, g2) : {Nt.Exp.op.run(o, Some{w}, _) == r : Maybe<&2, Nt.Wd>}
      t

def op.one(+h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Op.run(o, w, Nt.Wd.none{}) == r : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{o, e, Sl.Exp.any()}, ls) == r : Maybe<&2, Nt.Wd>}:
  op.two(h, o, e, Sl.Exp.any(), ls, w, Nt.Wd.none{}, r, g, Se.exp.imm(h, Nt.Wd.none{}, ls), t)

