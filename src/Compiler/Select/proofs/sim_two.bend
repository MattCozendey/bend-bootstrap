# selection: codes with two atoms
# ===============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_num.bend as Su
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St

# the step of s, which looks at the values of two atoms; q: what a fine state has
def Two(+bs: List<&2, Fl.Block>, +s: Fl.State, +a: Maybe<&2, Fl.Val>, +b: Maybe<&2, Fl.Val>, -q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step) -> Data:
  Gc.Alt({Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step},
    Hp.Ex(Fl.Val, v => Hp.Ex(Fl.Val, w => Gc.And({a == Some{v} : Maybe<&2, Fl.Val>}, Gc.And({b == Some{w} : Maybe<&2, Fl.Val>}, Gc.And(Ss.T(q(v, w)), {Fl.State.step(bs, s) == f(v, w) : Fl.Step}))))))

def Val.or(m: Maybe<&2, Fl.Val>) -> Fl.Val:
  Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})

def step.bad(b: Bool, -bs: List<&2, Fl.Block>, -s: Fl.State, e: {Fl.State.is_fine(s) == b : Bool}, g: {Fl.State.step.of(bs, s) == Fl.Step.wrong{} : Fl.Step}) -> {Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}:
  match b:
    case True{}:
      Sn.step.fine(bs, s, Fl.Step.wrong{}, e, g)
    case False{}:
      Sn.step.unfine(bs, s, e)

def two.some(b: Bool, +bs: List<&2, Fl.Block>, +s: Fl.State, +v: Fl.Val, +w: Fl.Val, -q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step, t: {q(v, w) == b : Bool}, e: {Fl.State.is_fine(s) == b : Bool},
  g: {Fl.State.step.of(bs, s) == f(v, w) : Fl.Step}) -> Two(bs, s, Some{v}, Some{w}, q, f):
  match b:
    case True{}:
      Inr{(v, (w, ({==}, ({==}, (t, Sn.step.fine(bs, s, f(v, w), e, g))))))}
    case False{}:
      Inl{Sn.step.unfine(bs, s, e)}

def two.step(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, +bs: List<&2, Fl.Block>, +s: Fl.State, q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step, e: {Fl.State.is_fine(s) == q(Val.or(a), Val.or(b)) : Bool},
  g: {Fl.State.step.of(bs, s) == Fl.Step.with2(a, b, f) : Fl.Step}) -> Two(bs, s, a, b, q, f):
  match a b:
    case Some{+v} Some{+w}:
      two.some(q(v, w), bs, s, v, w, q, f, {==}, e, g)
    case Some{+v} None{}:
      Inl{step.bad(q(v, Fl.Val.nil{}), bs, s, e, g)}
    case None{} +b0:
      Inl{step.bad(q(Fl.Val.nil{}, Val.or(b0)), bs, s, e, g)}

# as St.with.one, for two atoms
def with.two(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +a: Fl.Atom, +b: Fl.Atom, fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)), +s: Fl.State,
  -q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step, -r: Nt.Res, o: Two(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.val(Sp.Pt.e(p), b), q, f),
  go: @+v: Fl.Val -> @+w: Fl.Val -> @+i: Sv.Ad -> @+j: Sv.Ad -> Ss.T(q(v, w)) -> St.Given(p, a, v, i) -> St.Given(p, b, w, j) -> Ss.Ends(x, y, k, n, f(v, w), r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{(+v, (+w, (ev, (ew, (t, es)))))}:
      Sn.ends.go(x, y, k, n, s, f(v, w), r, r, es, {==},
        St.given.use(p, a, v, Ss.Ends(x, y, k, n, f(v, w), r), St.given.word(p, a, v, Sn.atom.word(a, p, x, fine, room, at, fa, v, ev)), +i => g1 =>
          St.given.use(p, b, w, Ss.Ends(x, y, k, n, f(v, w), r), St.given.word(p, b, w, Sn.atom.word(b, p, x, fine, room, at, fb, w, ew)), +j => g2 => go(v, w, i, j, t, g1, g2))))

# the test o of the words that two expressions give
def test.two(h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Nt.Wd, +b: Bool, g1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  g2: {Nt.State.exp(Ss.Here.state(h), i, ls) == Some{u} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, u) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(Ss.Here.state(h), o, e, i, ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g1) : {Nt.Exp.test.run(o, _, Nt.State.exp(Hp.State.of(m, r, g0), i, ls)) == Some{b} : Maybe<&2, Bool>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), i, ls), Some{u}, g2) : {Nt.Exp.test.run(o, Some{w}, _) == Some{b} : Maybe<&2, Bool>}
      t

def second.eq(two: Bool, +e: Fl.Val, +b: Fl.Atom) -> {Fl.Second.is_fine(two, e, b) == Su.Second.ok(two, Val.or(Fl.Atom.val(e, b))) : Bool}:
  match two:
    case True{}:
      {==}
    case False{}:
      {==}

# Relations
# ---------

def pick.go(b: Bool, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(b, c, d, e, fs), Nt.Ins.run(n, Sr.Pick(b, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match b:
    case True{}:
      i1
    case False{}:
      i2

def test.go(t: Maybe<&2, Bool>, +x: Ss.Fix, +n: Nat, +r: Nt.Rel, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +v: Fl.Val, +w: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, e1: {Fl.Rel.run(r, v, w) == t : Maybe<&2, Bool>},
  second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)), g1: St.Has(h, ls, ea, v, i), g2: St.Has(h, ls, eb, w, j), i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.test(t, c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match t g1 g2:
    case Some{+b} Tuple{h1, _} Tuple{h2, _}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(b, c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.run.if(n, b, Nt.Test.rel{r}, ea, eb, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x),
          test.two(h, Nt.Test.rel{r}, ea, eb, ls, Sv.Val.word(v, i), Sv.Val.word(w, j), b, h1, h2, Su.test.rel(v, r, w, i, j, b, second, e1))),
        pick.go(b, x, n, c, d, env, k, m, ls, h, e, fs, i1, i2))
    case None{} _ _:
      Inl{(0n, {==})}

def test.use(+x: Ss.Fix, +n: Nat, +r: Nt.Rel, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +eb: Nt.Exp, +v: Fl.Val, +w: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, second: Ss.T(Su.Second.ok(Nt.Rel.is_two(r), w)),
  g1: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), St.Has(h, ls, ea, v, i)), g2: Gc.And(Ss.T(Re.Val.is_good(w, Re.Place.value{})), St.Has(h, ls, eb, w, j)), i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.test(Fl.Rel.run(r, v, w), c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match g1 g2:
    case Tuple{_, h1} Tuple{_, h2}:
      test.go(Fl.Rel.run(r, v, w), x, n, r, c, d, env, k, m, ls, h, e, fs, ea, eb, v, w, i, j, {==}, second, h1, h2, i1, i2)

def sim.test(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)),
  i1: Sn.Sim(x, n, c, p), i2: Sn.Sim(x, n, d, p)) -> Sn.Sim(x, n, Fl.Code.test{r, a, b, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.test{r, a, b, c, d}, e, fs} : Fl.State}
      +ea = Sl.Atom.exp(env, a)
      +eb = Sl.Atom.exp(env, b)
      St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, env, k, m), Sl.Code.gen(d, env, k, m), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, ea, eb, ch, cm}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.two(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, a, b, fa, fb, s, v => w => Su.Second.ok(Nt.Rel.is_two(r), w), v => w => Fl.Step.test(Fl.Rel.run(r, v, w), c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rel{r}, ea, eb, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          two.step(Fl.Atom.val(e, a), Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => w => Su.Second.ok(Nt.Rel.is_two(r), w), v => w => Fl.Step.test(Fl.Rel.run(r, v, w), c, d, e, fs), second.eq(Nt.Rel.is_two(r), e, b), {==}),
          +v => +w => +i => +j => t => g1 => g2 => test.use(x, n, r, c, d, env, k, m, ls, h, e, fs, ea, eb, v, w, i, j, t, g1, g2, i1, i2)))
