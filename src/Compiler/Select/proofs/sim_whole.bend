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
    case True{} Ss.Here{+m, +r0, +g0, _, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{c}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), a, ls), Nt.State.exp(Hp.State.of(m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, _, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, e2, ls), Some{c}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), a, ls), Nt.State.exp(Hp.State.of(m, r0, g0), b, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

# whether the word w is a pair of the quantity Q2, when the expression x gives it
def test.q2(+h: Ss.Here, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Bool, g: {Nt.State.exp(Ss.Here.state(h), x, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{c} : Maybe<&2, Bool>}) -> {Nt.State.test(Ss.Here.state(h), Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls) == Some{c} : Maybe<&2, Bool>}:
  Sw.test.two(h, Nt.Test.pair{Bk.Quan.Q2{}}, x, Sl.Exp.any(), ls, w, Nt.Wd.none{}, c, g, Se.exp.imm(h, Nt.Wd.none{}, ls), t)

# The rest of the code
# --------------------

# the value of a after the new cell, at the point after it
def given.next(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +a: Fl.Atom, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +fits: Ss.T(Fl.Atom.fits(a)),
  +u: Fl.Val, +eu: {Fl.Atom.val(e, a) == Some{u} : Maybe<&2, Fl.Val>}, +wc: Nt.Wd, +i: Ss.Here, +live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, h, i)) -> Hp.Ex(Sv.Ad, l => St.Given(Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, wc, i), a, u, l)):
  +p1 = Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, wc, i)
  St.given.word(p1, a, u, Sn.atom.word(a, p1, x, fine, room, Sp.at.local(x, 2n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, wc, i, live, after), fits, u, eu))

# the expression of the last local: the new cell when the expression y gives a pair of the quantity Q2,
# else that word
def Last(+y: Nt.Exp, +m: Nat) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.loc{m}, y}

# the expression of the field i of the new cell
def Field(+y: Nt.Exp, +i: Nat) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, i}, y}

def Rest(+d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat) -> Nt.Ins:
  Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 2n+m))

# the code goes on with the value v, which the word w of the last local holds
def whole.end(+x: Ss.Fix, +n: Nat, +y: Nt.Exp, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)),
  +v: Fl.Val, +wc: Nt.Wd, +i: Ss.Here, +live: Ss.Here.live(x, i), +after: Ss.Here.after(2n, h, i), +w: Nt.Wd,
  g: {Nt.State.exp(Ss.Here.state(i), Last(y, m), Nt.Wds.snoc(ls, wc)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(i, Re.Tree.of(v), w), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Last(y, m), Rest(d, env, k, m)}, Nt.Wds.snoc(ls, wc), Ss.Here.state(i), Ss.Fix.fs(x))):
  +p0 = {Sp.Pt{env, k, m, ls, h, e, fs} : Sp.Pt}
  +p1 = Sp.Pt.local(p0, wc, i)
  +a1 = Sp.at.local(x, 2n, room, p0, at, wc, i, live, after)
  +p2 = Sp.Pt.local(p1, w, i)
  +a2 = Sp.at.local(x, 0n, room, p1, a1, w, i, live, Sh.after.refl(i))
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.let{Last(y, m), Rest(d, env, k, m)}, Nt.Wds.snoc(ls, wc), Ss.Here.state(i), Ss.Fix.fs(x)),
    Nt.Ins.run(n, Rest(d, env, k, m), Nt.Wds.snoc(Nt.Wds.snoc(ls, wc), w), Ss.Here.state(i), Ss.Fix.fs(x)), Sr.run.let(n, Last(y, m), Rest(d, env, k, m), Nt.Wds.snoc(ls, wc), Ss.Here.state(i), Ss.Fix.fs(x), w, g),
    ih(Sp.Pt.value(p2, Nt.Exp.loc{1n+m}, v), Sp.at.value(x, room, p2, a2, Nt.Exp.loc{1n+m}, v, Sp.at.last(x, room, p1, a1, w, i, Re.Tree.of(v), holds), good)))

# the cell is a pair of two copies of the word of u, which nothing reads
def whole.same(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Fl.Atom.val(e, a) == Some{u} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, l),
  tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  tq2: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, u), fs}}, Nt.Ins.run(n, Sl.Whole.ins(Sl.Atom.exp(env, a), m, Rest(d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given:
    case Tuple{_, Tuple{+g, +holds}}:
      +y = Sl.Atom.exp(env, a)
      +w = Sv.Val.word(u, l)
      +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(u))
      +t = tq(l)
      +f0 = if.run(False{}, h, Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 0n}, y, ls, w, test.q2(h, y, ls, w, False{}, g, t), g)
      +f1 = if.run(False{}, h, Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 1n}, y, ls, w, test.q2(h, y, ls, w, False{}, g, t), g)
      Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, u), fs}}, Nt.Cell.pair{Bk.Quan.Q1{}}, [Field(y, 0n), Field(y, 1n)], Nt.Ins.let{Last(y, m), Rest(d, env, k, m)}, ls, h, Ss.Fix.fs(x), [w, w], zs, Sc.exps.con(h, Field(y, 0n), [Field(y, 1n)], ls, w, [w], f0, Sc.exps.one(h, Field(y, 1n), ls, w, f1)), Sh.cell(x, fine, h, Sa.at.live(x, Nat.add(2n, room), env, k, m, ls, h, e, fs, at), Nt.Cell.pair{Bk.Quan.Q1{}}, [w, w], zs, So.all.two(h, Re.Tree.of(u), Re.Tree.of(u), w, w, holds, holds), {==}, Sa.at.room(x, 2n, room, env, k, m, ls, h, e, fs, at, {==})), +wc => +i => +live => +after => _ => {\{Tuple: +l2 => \{Tuple: good => \{Tuple: +g2 => holds2 => (+y2 = Sl.Atom.exp(env, a); +w2 = Sv.Val.word(u, l2); whole.end(x, n, y2, d, room, env, k, m, ls, h, e, fs, at, u, wc, i, live, after, w2, if.run(False{}, i, Nt.Test.pair{Bk.Quan.Q2{}}, y2, Sl.Exp.any(), Nt.Exp.loc{m}, y2, Nt.Wds.snoc(ls, wc), w2, test.q2(i, y2, Nt.Wds.snoc(ls, wc), w2, False{}, g2, tq2(l2)), g2), holds2, good, ih)); \{}}; \{}}; \{}} : @given2: Hp.Ex(Sv.Ad, l3 => St.Given(Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, wc, i), a, u, l3)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, u), fs}}, Nt.Ins.run(n, Nt.Ins.let{Last(Sl.Atom.exp(env, a), m), Rest(d, env, k, m)}, Nt.Wds.snoc(ls, wc), Ss.Here.state(i), Ss.Fix.fs(x)))}(given.next(x, fine, a, room, env, k, m, ls, h, e, fs, at, fits, u, eu, wc, i, live, after)))

# The operation
# -------------

def Goal(+x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Whole.ins(Sl.Atom.exp(env, a), m, Rest(d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)))

# the code of the value u of a goes on with Val.whole(u)
def whole.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), eu: {Fl.Atom.val(e, a) == Some{u} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(u)),
  given: Hp.Ex(Sv.Ad, l => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, l)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Goal(x, n, a, d, env, k, m, ls, h, e, fs, Fl.Val.whole(u)):
  match u given:
    case Fl.Val.tup{Bk.Quan.Q2{}, +u1, +u2} Tuple{+l, g}:
      match g:
        case Tuple{+good, Tuple{+g5, +holds}}:
          +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)
          +zs = Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2))
          +q2 = Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2})
          +live = Sa.at.live(x, Nat.add(2n, room), env, k, m, ls, h, e, fs, at)
          {\{Tuple: +w1 => \{Tuple: e1 => +h1 => \{Tuple: +w2 => \{Tuple: e2 => +h2 => (+y = Sl.Atom.exp(env, a); +w3 = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l); +zs2 = Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2)); +t = test.q2(h, y, ls, w3, True{}, g5, {==}); +f02 = if.run(True{}, h, Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 0n}, y, ls, w1, t, e1); +f1 = if.run(True{}, h, Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 1n}, y, ls, w2, t, e2); +T1 = Fl.Val.is_term(u1); +T2 = Fl.Val.is_term(u2); +G1 = Re.Val.is_good(u1, Re.Place.value{}); +G2 = Re.Val.is_good(u2, Re.Place.value{}); +g3 = K.and.l(T1 && T2 && G1, G2, good); +g2 = K.and.l(T1 && T2, G1, g3); +tree = So.cell.eq(Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [w1, w2]), Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), zs2, Sa.pair.data(Bk.Quan.Q1{}, u1, u2, w1, w2, Sa.word.is_data(u1, w1, h, K.and.l(T1, T2, g2), K.and.r(T1 && T2, G1, g3), h1), Sa.word.is_data(u2, w2, h, K.and.r(T1, T2, g2), K.and.r(T1 && T2 && G1, G2, good), h2))); Sa.cell.use(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), fs}}, Nt.Cell.pair{Bk.Quan.Q1{}}, [Field(y, 0n), Field(y, 1n)], Nt.Ins.let{Last(y, m), Rest(d, env, k, m)}, ls, h, Ss.Fix.fs(x), [w1, w2], zs2, Sc.exps.con(h, Field(y, 0n), [Field(y, 1n)], ls, w1, [w2], f02, Sc.exps.one(h, Field(y, 1n), ls, w2, f1)), Sh.cell(x, fine, h, Sa.at.live(x, Nat.add(2n, room), env, k, m, ls, h, e, fs, at), Nt.Cell.pair{Bk.Quan.Q1{}}, [w1, w2], zs2, So.all.two(h, Re.Tree.of(u1), Re.Tree.of(u2), w1, w2, h1, h2), {==}, Sa.at.room(x, 2n, room, env, k, m, ls, h, e, fs, at, {==})), +wc => +i => +live2 => +after => hc => {\{Tuple: +l2 => \{Tuple: _ => \{Tuple: g4 => _ => whole.end(x, n, Sl.Atom.exp(env, a), d, room, env, k, m, ls, h, e, fs, at, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, wc, i, live2, after, wc, if.run(True{}, i, Nt.Test.pair{Bk.Quan.Q2{}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.loc{m}, Sl.Atom.exp(env, a), Nt.Wds.snoc(ls, wc), wc, test.q2(i, Sl.Atom.exp(env, a), Nt.Wds.snoc(ls, wc), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l2), True{}, g4, {==}), Sq.get.new(x, Nat.add(2n, room), Sp.Pt{env, k, m, ls, h, e, fs}, at, wc, i)), (%tree : Ss.Here.holds(i, _, wc); hc), good, ih); \{}}; \{}}; \{}} : @given2: Hp.Ex(Sv.Ad, l3 => St.Given(Sp.Pt.local(Sp.Pt{env, k, m, ls, h, e, fs}, wc, i), a, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l3)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), fs}}, Nt.Ins.run(n, Nt.Ins.let{Last(Sl.Atom.exp(env, a), m), Rest(d, env, k, m)}, Nt.Wds.snoc(ls, wc), Ss.Here.state(i), Ss.Fix.fs(x)))}(given.next(x, fine, a, room, env, k, m, ls, h, e, fs, at, fits, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, eu, wc, i, live2, after)))); \{}}; \{}}; \{}}; \{}} : @r12: Hp.Ex(Nt.Wd, w4 => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Sl.Atom.exp(env, a), 0n}, ls) == Some{w4} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u1), w4))) -> @r22: Hp.Ex(Nt.Wd, w4 => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Sl.Atom.exp(env, a), 1n}, ls) == Some{w4} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u2), w4))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), fs}}, Nt.Ins.run(n, Sl.Whole.ins(Sl.Atom.exp(env, a), m, Rest(d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Sh.load(x, fine, h, live, Nt.Cell.pair{Bk.Quan.Q2{}}, {==}, q2, zs, w, holds, 0n, Re.Tree.of(u1), {==}, Sp.tree.value(u1), Sl.Atom.exp(env, a), ls, g5), Sh.load(x, fine, h, live, Nt.Cell.pair{Bk.Quan.Q2{}}, {==}, q2, zs, w, holds, 1n, Re.Tree.of(u2), {==}, Sp.tree.value(u2), Sl.Atom.exp(env, a), ls, g5))
    case Fl.Val.tup{Bk.Quan.Q1{}, +u1, +u2} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => {==}, +j => {==}, ih)
    case Fl.Val.tup{Bk.Quan.Q0{}, +u1, +u2} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => {==}, +j => {==}, ih)
    case Fl.Val.lab{+k0} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.rfl{} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.opq{} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.ctor{+k0, +vs} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.nat{+n0} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.u32{+x0} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.word{+n0, +w0} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.odd{+k0} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.fun{+f0, +vs} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.exp{+f0, +vs} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.nil{} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.con{+x0, +z0} Tuple{+l, g}:
      whole.same(u, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, l, g, +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(u, Bk.Quan.Q2{}, j, term, {==}), ih)

def sim.whole(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.whole{a})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.whole{a}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.whole{a}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{1n+m}), k, 2n+m), 2n, i => Sl.Whole.ins(Sl.Atom.exp(env, a), m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.whole{a}, e), Fl.Op.is_fine(Fl.Op.whole{a}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Whole.ins(Sl.Atom.exp(env, a), m, Rest(d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(Fl.Op.whole{a}, e), Fl.Op.is_fine(Fl.Op.whole{a}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => {\{Tuple: +u2 => \{Tuple: +eu => ew => (%ew : Goal(x, n, a, d, env, k, m, ls, h, e, fs, _); whole.go(u2, x, fine, n, a, d, room, env, k, m, ls, h, e, fs, at, fits, eu, So.term.of(Fl.Atom.val(e, a), u2, eu, terms), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u2, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at, fits, u2, eu)), ih)); \{}}; \{}} : @i2: So.Mapped(Fl.Atom.val(e, a), u3 => Fl.Val.whole(u3), v) -> Goal(x, n, a, d, env, k, m, ls, h, e, fs, v)}(So.mapped(Fl.Atom.val(e, a), u => Fl.Val.whole(u), v, ev))))
