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
import ./sim_val.bend as Sv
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
def cell.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == Re.Tree.of(v) : Gc.Tree},
  +len: {List.length(&2, Nt.Wd, ws) == a : Nat}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q),
  +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(List.length(&2, Nt.Wd, ws), h, i), +holds: Ss.Here.holds(i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  Sa.bind.point(x, n, d, a, room, env, k, m, ls, h, e, fs, at, v, i, live, (%len : Ss.Here.after(_, h, i); after), w, (%tree : Ss.Here.holds(i, _, w); holds), good, ih)

def cell.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree,
  exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +all: Ss.Here.all(h, zs, ws), +shape: Hp.Cell.shape(t, ws), +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == Re.Tree.of(v) : Gc.Tree},
  +len: {List.length(&2, Nt.Wd, ws) == a : Nat}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.cell{t, es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, t, es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), ws, zs, exps,
    Sh.cell(x, fine, h, Sa.at.live(x, Nat.add(a, room), env, k, m, ls, h, e, fs, at), t, ws, zs, all, shape, (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), a, len) : Ss.Here.room(h, _); Sa.at.room(x, a, room, env, k, m, ls, h, e, fs, at, (%len : Ss.T(Nat.is_lt(0n, _)); Sh.shape.some(t, ws, shape))))),
    +w => +i => +live => +after => +holds => cell.point(x, n, d, a, room, env, k, m, ls, h, e, fs, at, v, t, ws, zs, tree, len, good, ih, w, i, live, after, holds))

def cell.eq(+t: Nt.Cell, +a: Bool, +b: Bool, +zs: Gc.Tree, e: {a == b : Bool}) -> {Gc.Tree.cell{t, a, zs} == Gc.Tree.cell{t, b, zs} : Gc.Tree}:
  Equal.cong(Bool, Gc.Tree, d => Gc.Tree.cell{t, d, zs}, a, b, e)

def tup.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +u1: Fl.Val, +u2: Fl.Val, w1: Sn.Atom.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u1), w2: Sn.Atom.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, u2),
  +t1: Ss.T(Fl.Val.is_term(u1)), +t2: Ss.T(Fl.Val.is_term(u2)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.tup{q1, u1, u2}), fs}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      cell.op(x, fine, n, d, 2n, room, env, k, m, ls, h, e, fs, at, Fl.Val.tup{q1, u1, u2}, Nt.Cell.pair{q1}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], [w, y], Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2)),
        Sc.exps.con(h, Sl.Atom.exp(env, a), [Sl.Atom.exp(env, b)], ls, w, [y], g1, Sc.exps.one(h, Sl.Atom.exp(env, b), ls, y, g2)), all.two(h, Re.Tree.of(u1), Re.Tree.of(u2), w, y, h1, h2), {==},
        cell.eq(Nt.Cell.pair{q1}, Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]), Fl.Val.is_data(Fl.Val.tup{q1, u1, u2}), Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2)),
          Sa.pair.data(q1, u1, u2, w, y, Sa.word.is_data(u1, w, h, t1, o1, h1), Sa.word.is_data(u2, y, h, t2, o2, h2))), {==},
        K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2) && Re.Val.is_good(u1, Re.Place.value{}), Re.Val.is_good(u2, Re.Place.value{}), K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2), Re.Val.is_good(u1, Re.Place.value{}),
          K.and.i(Fl.Val.is_term(u1), Fl.Val.is_term(u2), t1, t2), o1), o2), ih)

def tup.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.tup{q1, a, b})), +v: Fl.Val,
  i: Both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.tup{q1, x, y}}, v), +terms: Ss.T(Fl.Op.is_fine(Fl.Op.tup{q1, a, b}, e)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+u1, Tuple{+u2, Tuple{+e1, Tuple{+e2, e3}}}}:
      %K.some.inj(Fl.Val, Fl.Val.tup{q1, u1, u2}, v, e3) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      tup.go(x, fine, n, q1, a, b, d, room, env, k, m, ls, h, e, fs, at, u1, u2, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u1, e1), Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u2, e2),
        term.of(Fl.Atom.val(e, a), u1, e1, K.and.l(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), terms)), term.of(Fl.Atom.val(e, b), u2, e2, K.and.r(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, b), terms)), ih)

def sim.tup(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.tup{q1, a, b})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.tup{q1, a, b}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.tup{q1, a, b}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 2n, i => Sl.Op.ins(Fl.Op.tup{q1, a, b}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.tup{q1, a, b}, e), Fl.Op.is_fine(Fl.Op.tup{q1, a, b}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.tup{q1, a, b}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          has.step(Fl.Op.run(Fl.Op.tup{q1, a, b}, e), Fl.Op.is_fine(Fl.Op.tup{q1, a, b}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => tup.op(x, fine, n, q1, a, b, d, room, env, k, m, ls, h, e, fs, at, fits, v, both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.tup{q1, x, y}}, v, ev), terms, ih)))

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

def fun.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  high: Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()), +len: {Fl.Val.length(vs) == 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)) : Nat}, w: Sa.Atoms.word(Sp.Pt{env, k, m, ls, h, e, fs}, Con{a, rest}, vs), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, vs}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Con{a, rest}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), Sa.all.length(h, vs, ws, good, all), len)
      cell.op(x, fine, n, d, 2n+List.length(&2, Fl.Atom, rest), room, env, k, m, ls, h, e, fs, at, Fl.Val.fun{f, vs}, Nt.Cell.fun{}, Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Sl.Atom.exps(env, Con{a, rest})}, Con{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ws}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Re.Val.tree(vs, True{})},
        Sc.exps.con(h, Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Sl.Atom.exps(env, Con{a, rest}), ls, Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ws, Se.exp.imm(h, Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ls), g),
        Sa.all.con(h, Gc.Tree.leaf{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Re.Val.tree(vs, True{}), Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ws, Sp.leaf.here(h, Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, {==}), all),
        fun.shape(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f, ws, Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, rest), List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), Sa.exps.length(rest, env))),
          Equal.cong(Nat, Nat, x => 1n+x, 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Nt.Wd, ws), Equal.sym(Nat, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), lw)), K.le.add(2n, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest))), high),
        held.eq(Fl.Val.length(vs), List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), len),
        (%Sa.exps.length(rest, env) : {1n+List.length(&2, Nt.Wd, ws) == 2n+_ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), lw)), good, ih)

def fun.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, vs}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Con{a, rest}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (fits, high) = p
  fun.con(x, fine, n, f, a, rest, d, room, env, k, m, ls, h, e, fs, at, vs, ev, high, rest.length(a, rest, env, e, vs, ev), Sa.atoms.word(Con{a, rest}, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n+List.length(&2, Fl.Atom, rest), room), at, fits, vs, ev), ih)

def fun.go(as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), fits: Vd.T(Fl.Atoms.hold(as, 1n)), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, vs}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, ev) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, _}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Nil{}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.fun{f, Fl.Val.nil{}}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Nil{}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Nt.Wd.fun{f}), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.imm{Nt.Wd.fun{f}}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.fun{f}, Se.exp.imm(h, Nt.Wd.fun{f}, ls)),
        Sa.bind.point(x, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.fun{f, Fl.Val.nil{}}, h, Sa.at.live(x, Nat.add(1n, room), env, k, m, ls, h, e, fs, at), after.same(1n, h), Nt.Wd.fun{f}, Sp.leaf.here(h, Nt.Wd.fun{f}, {==}), {==}, ih))
    case Con{+a, +rest}:
      fun.pair(x, fine, n, f, a, rest, d, room, env, k, m, ls, h, e, fs, at, vs, ev, H.hold.con(a, rest, 1n, fits), ih)

def fun.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Atoms.hold(as, 1n)), +v: Fl.Val,
  i: Mapped(Fl.Atom.vals(e, as), vs => Fl.Val.fun{f, vs}, v), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      fun.go(as, x, fine, n, f, d, room, env, k, m, ls, h, e, fs, at, fits, vs, ev, ih)

def sim.fun(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.fun{f, as})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.fun{f, as}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.fun{f, as}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 1n+List.length(&2, Fl.Atom, as), i => Sl.Op.ins(Fl.Op.fun{f, as}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.fun{f, as}, e), Fl.Op.is_fine(Fl.Op.fun{f, as}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.fun{f, as}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          has.step(Fl.Op.run(Fl.Op.fun{f, as}, e), Fl.Op.is_fine(Fl.Op.fun{f, as}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => fun.op(x, fine, n, f, as, d, room, env, k, m, ls, h, e, fs, at, fits, v, mapped(Fl.Atom.vals(e, as), vs => Fl.Val.fun{f, vs}, v, ev), ih)))

def exp.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  high: Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()), +len: {Fl.Val.length(vs) == 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)) : Nat}, w: Sa.Atoms.word(Sp.Pt{env, k, m, ls, h, e, fs}, Con{a, rest}, vs), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, vs}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Con{a, rest}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), Sa.all.length(h, vs, ws, good, all), len)
      cell.op(x, fine, n, d, 2n+List.length(&2, Fl.Atom, rest), room, env, k, m, ls, h, e, fs, at, Fl.Val.exp{f, vs}, Nt.Cell.exp{}, Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Sl.Atom.exps(env, Con{a, rest})}, Con{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ws}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Re.Val.tree(vs, True{})},
        Sc.exps.con(h, Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Sl.Atom.exps(env, Con{a, rest}), ls, Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ws, Se.exp.imm(h, Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ls), g),
        Sa.all.con(h, Gc.Tree.leaf{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}}, Re.Val.tree(vs, True{}), Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, ws, Sp.leaf.here(h, Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f}, {==}), all),
        exp.shape(2n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), f, ws, Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, rest), List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), Sa.exps.length(rest, env))),
          Equal.cong(Nat, Nat, x => 1n+x, 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Nt.Wd, ws), Equal.sym(Nat, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), lw)), K.le.add(2n, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest))), high),
        held.eq(Fl.Val.length(vs), List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), len),
        (%Sa.exps.length(rest, env) : {1n+List.length(&2, Nt.Wd, ws) == 2n+_ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, ws), 1n+List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), lw)), good, ih)

def exp.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, vs}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Con{a, rest}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (fits, high) = p
  exp.con(x, fine, n, f, a, rest, d, room, env, k, m, ls, h, e, fs, at, vs, ev, high, rest.length(a, rest, env, e, vs, ev), Sa.atoms.word(Con{a, rest}, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n+List.length(&2, Fl.Atom, rest), room), at, fits, vs, ev), ih)

def exp.go(as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), fits: Vd.T(Fl.Atoms.hold(as, 1n)), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, vs}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, ev) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, _}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Nil{}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.exp{f, Fl.Val.nil{}}), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, Nil{}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Nt.Wd.exp{f}), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, Nt.Exp.imm{Nt.Wd.exp{f}}, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.exp{f}, Se.exp.imm(h, Nt.Wd.exp{f}, ls)),
        Sa.bind.point(x, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.exp{f, Fl.Val.nil{}}, h, Sa.at.live(x, Nat.add(1n, room), env, k, m, ls, h, e, fs, at), after.same(1n, h), Nt.Wd.exp{f}, Sp.leaf.here(h, Nt.Wd.exp{f}, {==}), {==}, ih))
    case Con{+a, +rest}:
      exp.pair(x, fine, n, f, a, rest, d, room, env, k, m, ls, h, e, fs, at, vs, ev, H.hold.con(a, rest, 1n, fits), ih)

def exp.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Atoms.hold(as, 1n)), +v: Fl.Val,
  i: Mapped(Fl.Atom.vals(e, as), vs => Fl.Val.exp{f, vs}, v), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Sl.Hold.cell(Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      exp.go(as, x, fine, n, f, d, room, env, k, m, ls, h, e, fs, at, fits, vs, ev, ih)

def sim.exp(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.exp{f, as})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.exp{f, as}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.exp{f, as}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 1n+List.length(&2, Fl.Atom, as), i => Sl.Op.ins(Fl.Op.exp{f, as}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.exp{f, as}, e), Fl.Op.is_fine(Fl.Op.exp{f, as}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.exp{f, as}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          has.step(Fl.Op.run(Fl.Op.exp{f, as}, e), Fl.Op.is_fine(Fl.Op.exp{f, as}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => exp.op(x, fine, n, f, as, d, room, env, k, m, ls, h, e, fs, at, fits, v, mapped(Fl.Atom.vals(e, as), vs => Fl.Val.exp{f, vs}, v, ev), ih)))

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
def frame.point(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +f: Nt.Fn, +vs: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q),
  +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(a, h, i), +holds: Ss.Here.holds(i, Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}), w)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, Nt.Exp.loc{m}, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, w, i)
  ih(Sp.Pt.frame(p1, Nt.Exp.loc{m}, Fl.Frame{f, vs}), Sp.at.frame(x, room, p1, Sp.at.local(x, a, room, p0, at, w, i, live, after), Nt.Exp.loc{m}, f, vs, Sp.at.last(x, Nat.add(a, room), p0, at, w, i, Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}), holds), good))

def push.made(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +f: Nt.Fn, +vs: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree,
  tree: {Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, ws), zs} == Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}) : Gc.Tree}, len: {List.length(&2, Nt.Wd, ws) == a : Nat},
  +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), after: Ss.Here.after(List.length(&2, Nt.Wd, ws), h, i), holds: Ss.Here.holds(i, Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, ws), zs}, w)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, Nt.Exp.loc{m}, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x))):
  frame.point(x, n, d, a, room, env, k, m, ls, h, e, fs, at, f, vs, good, ih, w, i, live, (%len : Ss.Here.after(_, h, i); after), (%tree : Ss.Here.holds(i, _, w); holds))

def push.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +vs: Fl.Val, +lv: {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat}, high: Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, as)), Nt.Cell.limit()),
  w1: Sa.Atoms.word(Sp.Pt{env, k, m, ls, h, e, fs}, as, vs), w2: Se.Evals(k, Re.Frames.tree(fs), ls, h), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, Sn.Gen.code(Sl.Code.gen(d, env, Nt.Exp.loc{m}, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match w1 w2:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}} Tuple{+wk, Tuple{gk, hk}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.all.length(h, vs, ws, good, all), lv)
      +ys = {Con{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}} : List<&2, Nt.Wd>}
      +zs = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}} : Gc.Tree}
      +len = {Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : {List.length(&2, Nt.Wd, ys) == Nat.add(2n, List.length(&2, Fl.Atom, as)) : Nat}}
      Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, Sn.Gen.code(Sl.Code.gen(d, env, Nt.Exp.loc{m}, 1n+m)), ls, h, Ss.Fix.fs(x), ys, zs,
        Sc.exps.con(h, Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}, ls, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}, Se.exp.imm(h, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, ls), Sc.exps.con(h, k, Sl.Atom.exps(env, as), ls, wk, ws, gk, g)),
        Sh.cell(x, fine, h, Sa.at.live(x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), env, k, m, ls, h, e, fs, at), Nt.Cell.frame{}, ys, zs,
          Sa.all.con(h, Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}, Sp.leaf.here(h, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, {==}), Sa.all.con(h, Re.Frames.tree(fs), Re.Val.tree(vs, True{}), wk, ws, hk, all)),
          frame.shape(Nat.add(2n, List.length(&2, Fl.Atom, as)), f, Con{wk, ws}, Nat.add(2n, List.length(&2, Fl.Atom, as)), {==}, Equal.sym(Nat, List.length(&2, Nt.Wd, ys), Nat.add(2n, List.length(&2, Fl.Atom, as)), len), K.le.add(2n, List.length(&2, Fl.Atom, as)), high),
          (%Equal.sym(Nat, List.length(&2, Nt.Wd, ys), Nat.add(2n, List.length(&2, Fl.Atom, as)), len) : Ss.Here.room(h, _); Sa.at.room(x, Nat.add(2n, List.length(&2, Fl.Atom, as)), room, env, k, m, ls, h, e, fs, at, {==}))),
        +w => +i => live => after => holds => push.made(x, n, d, Nat.add(2n, List.length(&2, Fl.Atom, as)), room, env, k, m, ls, h, e, fs, at, f, vs, good, ih, ys, zs,
          frames.eq(Nat.add(2n, List.length(&2, Fl.Atom, as)), f, vs, fs, Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, as), Fl.Val.length(vs), Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), lv))), len, w, i, live, after, holds))

def push.op(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atoms.fit(as)), Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, as)), Nt.Cell.limit())), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, Sn.Gen.code(Sl.Code.gen(d, env, Nt.Exp.loc{m}, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (fits, high) = p
  push.go(x, fine, n, f, as, d, room, env, k, m, ls, h, e, fs, at, vs, Sa.vals.length(as, e, vs, ev), high, Sa.atoms.word(as, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), at, fits, vs, ev), Sn.frame.word(Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), at), ih)

def sim.push(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +fits: Vd.T(Fl.Atoms.hold(as, 2n)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.push{f, as, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.push{f, as, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, env, Nt.Exp.loc{m}, 1n+m), Nat.add(2n, List.length(&2, Fl.Atom, as)), i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, i}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Atom.vals(e, as), True{}, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{k, Sl.Atom.exps(env, as)}}, Sn.Gen.code(Sl.Code.gen(d, env, Nt.Exp.loc{m}, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          has.step(Fl.Atom.vals(e, as), True{}, Ss.Fix.bs(x), s, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{f, vs}, fs}}}, {==}, {==}),
          +vs => +ev => _ => push.op(x, fine, n, f, as, d, room, env, k, m, ls, h, e, fs, at, vs, ev, push.high(as, fits), ih)))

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

