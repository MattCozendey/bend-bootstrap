# selection: codes that test a value
# ==================================

import Base
import ../../../Shared/shared.bend as Sd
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

# The value of an atom
# --------------------

# e gives the word of the value v, whose cell is at a
def Has(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, +a: Sv.Ad) -> Data:
  Gc.And({Nt.State.exp(Ss.Here.state(h), e, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)))

def has.at(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(v), w),
  +a: Sv.Ad, +q: {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd}) -> Has(h, ls, e, v, a):
  ((%q : {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%q : Ss.Here.holds(h, Re.Tree.of(v), _); holds))

def has.eq(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Tree.of(v), w),
  i: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd})) -> Hp.Ex(Sv.Ad, a => Has(h, ls, e, v, a)):
  (+a, q) = i
  (a, has.at(h, ls, e, v, w, g, holds, a, q))

def has.of(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, evals: Se.Evals(e, Re.Tree.of(v), ls, h)) -> Hp.Ex(Sv.Ad, a => Has(h, ls, e, v, a)):
  (+w, (g, +holds)) = evals
  has.eq(h, ls, e, v, w, g, holds, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

# what is known of the value v of the atom b
def Given(+p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, +a: Sv.Ad) -> Data:
  Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Has(Sp.Pt.h(p), Sp.Pt.ls(p), Sl.Atom.exp(Sp.Pt.env(p), b), v, a))

def given.has(+p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), h: Hp.Ex(Sv.Ad, a => Has(Sp.Pt.h(p), Sp.Pt.ls(p), Sl.Atom.exp(Sp.Pt.env(p), b), v, a))) -> Hp.Ex(Sv.Ad, a => Given(p, b, v, a)):
  (+a, g) = h
  (a, (good, g))

def given.word(p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, w: Sn.Atom.word(p, b, v)) -> Hp.Ex(Sv.Ad, a => Given(p, b, v, a)):
  match p w:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{evals, good}:
      given.has(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, good, has.of(h, ls, Sl.Atom.exp(env, b), v, evals))

def given.use(-p: Sp.Pt, -b: Fl.Atom, -v: Fl.Val, -g: Data, i: Hp.Ex(Sv.Ad, a => Given(p, b, v, a)), f: @+a: Sv.Ad -> Given(p, b, v, a) -> g) -> g:
  (+a, h) = i
  f(a, h)

# the code of the state s, whose step looks at the value v of a term that the atom b has: the
# rest of the proof can take v and its word
def with.one(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.One(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Fl.Atom.val(Sp.Pt.e(p), b) == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(Fl.Val.is_term(v)) -> Given(p, b, v, a) -> Ss.Ends(x, y, k, n, f(v), r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{(+v, (+ev, (term, es)))}:
      Sn.ends.go(x, y, k, n, s, f(v), r, r, es, {==},
        given.use(p, b, v, Ss.Ends(x, y, k, n, f(v), r), given.word(p, b, v, Sn.atom.word(b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, term, g)))

# the same for one that looks at any value
def with.any(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.Any(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Fl.Atom.val(Sp.Pt.e(p), b) == Some{v} : Maybe<&2, Fl.Val>} -> Given(p, b, v, a) -> Ss.Ends(x, y, k, n, f(v), r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{(+v, (+ev, es))}:
      Sn.ends.go(x, y, k, n, s, f(v), r, r, es, {==},
        given.use(p, b, v, Ss.Ends(x, y, k, n, f(v), r), given.word(p, b, v, Sn.atom.word(b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, g)))

# Ends of both runs
# -----------------

def stuck.run(+n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Status.none()}, ls, Ss.Here.state(h), fs, Nt.Status.none(), Se.exp.imm(h, Nt.Status.none(), ls))

# where Flow is stuck, and the code says so
def ends.halt(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> Ss.Ends(x, y, k, n, Fl.Step.stuck{}, Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), fs)):
  Inr{Inl{((0n, {==}), Inl{(Ss.Here.state(h), stuck.run(n, ls, h, fs))})}}

# the run of a test of the word that e gives
def run.one(+n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(n, Nt.Ins.if{o, e, Sl.Exp.any(), i, j}, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sr.Pick(b, i, j), ls, Ss.Here.state(h), fs) : Nt.Res}:
  Sr.run.if(n, b, o, e, Sl.Exp.any(), i, j, ls, Ss.Here.state(h), fs, Sn.test.one(h, o, e, ls, w, b, g, t))

# the same end for a run that is the same
def ends.same(-x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Ss.Ends(x, y, k, n, t, q)) -> Ss.Ends(x, y, k, n, t, r):
  %Equal.sym(Nt.Res, r, q, g) : Ss.Ends(x, y, k, n, t, _)
  h

# the code of a point, which starts with the instructions f, then those of d
def ends.with(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +g: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  h: Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, f(Sn.Gen.code(g)), ls, s, fs))) -> Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.with(g, m, f)), ls, s, fs)):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.with(g, m, f)), f(Sn.Gen.code(g)), Sn.code.with(g, m, f)) : Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, _, ls, s, fs))
  h

def ends.or(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +g: Sl.Gen, +i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  h: Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, f(Sn.Gen.code(g), Sn.Gen.code(i)), ls, s, fs))) -> Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.or(g, i, f)), ls, s, fs)):
  %Equal.sym(Nt.Ins, Sn.Gen.code(Sl.Gen.or(g, i, f)), f(Sn.Gen.code(g), Sn.Gen.code(i)), Sn.code.or(g, i, f)) : Ss.Ends(x, y, k, n, t, Nt.Ins.run(n, _, ls, s, fs))
  h

# Data, and the proof of an equality
# ----------------------------------

# the code goes on with d when b says so, else it is stuck
def if.go(b: Bool, +x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>,
  ih: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, e, fs}), Nt.Ins.run(n, Sr.Pick(b, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match b:
    case True{}:
      ih
    case False{}:
      ends.halt(x, Sn.Code.steps(x), 1n, n, ls, h, Ss.Fix.fs(x))

def data.use(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)),
  given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Has(h, ls, ea, v, a)), ih: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}),
    Nt.Ins.run(n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (good, (w, _)) = given
  +c = Sn.Gen.code(Sl.Code.gen(d, env, k, m))
  +b = Fl.Val.is_data(v)
  ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, e, fs}), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), c, Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
    Nt.Ins.run(n, Sr.Pick(b, c, Sl.Ins.stuck()), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
    run.one(n, b, Nt.Test.data{}, ea, c, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), w, Sv.test.data(v, a, term, good)),
    if.go(b, x, n, d, env, k, m, ls, h, e, fs, ih))

def sim.data(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: Ss.T(Fl.Atom.fits(b)), ih: Sn.Sim(x, n, d, p)) -> Sn.Sim(x, n, Fl.Code.data{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.data{b, d}, e, fs} : Fl.State}
      +g = Sl.Code.gen(d, env, k, m)
      +ea = Sl.Atom.exp(env, b)
      ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g, 0n, i => Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), i, Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}),
          Nt.Ins.run(n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), Sn.Gen.code(g), Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), {==}, {==}),
          +v => +a => ev => +term => given => data.use(x, n, d, env, k, m, ls, h, e, fs, ea, v, a, term, given, ih)))

# The proof of an equality
# ------------------------

def step.rfl(v: Fl.Val, +s: Fl.State) -> {Fl.Step.rfl(v, s) == Fl.Step.if(Sv.Is.rfl(v), s) : Fl.Step}:
  match v:
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def rfl.use(+x: Ss.Fix, +n: Nat, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Has(h, ls, ea, v, a)), ih: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.rfl(v, Fl.State{d, e, fs}), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (_, (w, _)) = given
  +c = Sn.Gen.code(Sl.Code.gen(d, env, k, m))
  +b = Sv.Is.rfl(v)
  %Equal.sym(Fl.Step, Fl.Step.rfl(v, Fl.State{d, e, fs}), Fl.Step.if(b, Fl.State{d, e, fs}), step.rfl(v, Fl.State{d, e, fs})) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), c, Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, e, fs}), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), c, Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, c, Sl.Ins.stuck()), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
    run.one(n, b, Nt.Test.rfl{}, ea, c, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), w, Sv.test.rfl(v, a, Nt.Wd.none{}, term)), if.go(b, x, n, d, env, k, m, ls, h, e, fs, ih))

def sim.rfl(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: Ss.T(Fl.Atom.fits(b)), ih: Sn.Sim(x, n, d, p)) -> Sn.Sim(x, n, Fl.Code.rfl{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.rfl{b, d}, e, fs} : Fl.State}
      +g = Sl.Code.gen(d, env, k, m)
      +ea = Sl.Atom.exp(env, b)
      ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g, 0n, i => Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), i, Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.rfl(v, Fl.State{d, e, fs}), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), Sn.Gen.code(g), Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.rfl(v, Fl.State{d, e, fs}), {==}, {==}),
          +v => +a => ev => +term => given => rfl.use(x, n, d, env, k, m, ls, h, e, fs, ea, v, a, term, given, ih)))

# Labels
# ------

# what Flow does when the word is the label (b), or another one (c)
def Mat.step(b: Bool, c: Bool, h: Fl.State, m: Fl.State) -> Fl.Step:
  match b c:
    case True{} _:
      Fl.Step.next{h}
    case False{} True{}:
      Fl.Step.next{m}
    case False{} False{}:
      Fl.Step.stuck{}

def mat.pick(b: Bool, +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>) -> {Fl.Step.pick(b, c, d, e, fs) == Mat.step(b, True{}, Fl.State{c, e, fs}, Fl.State{d, e, fs}) : Fl.Step}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def step.mat(v: Fl.Val, +j: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, +e: Fl.Val, +fs: List<&2, Fl.Frame>) -> {Fl.Step.mat(v, j, c, d, e, fs) == Mat.step(Sv.Is.lab(v, j), Sv.Is.label(v), Fl.State{c, e, fs}, Fl.State{d, e, fs}) : Fl.Step}:
  match v:
    case Fl.Val.lab{+k1}:
      mat.pick(Sd.Name.is_eq(k1, j), c, d, e, fs)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def mat.go(b: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(Nt.Test.is_lab{}, w, Nt.Wd.none{}) == Some{b2} : Maybe<&2, Bool>},
  i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Mat.step(b, b2, Fl.State{c, e, fs}, Fl.State{d, e, fs}), Nt.Ins.run(n, Sr.Pick(b, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()}), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match b b2:
    case True{} _:
      i1
    case False{} True{}:
      ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        run.one(n, True{}, Nt.Test.is_lab{}, ea, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), w, g, t), i2)
    case False{} False{}:
      ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        run.one(n, False{}, Nt.Test.is_lab{}, ea, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), w, g, t), ends.halt(x, Sn.Code.steps(x), 1n, n, ls, h, Ss.Fix.fs(x)))

def mat.use(+x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Has(h, ls, ea, v, a)), i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.mat(v, j, c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (_, (+w, _)) = given
  +y = Sn.Gen.code(Sl.Code.gen(c, env, k, m))
  +z = {Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()} : Nt.Ins}
  +b = Sv.Is.lab(v, j)
  %Equal.sym(Fl.Step, Fl.Step.mat(v, j, c, d, e, fs), Mat.step(b, Sv.Is.label(v), Fl.State{c, e, fs}, Fl.State{d, e, fs}), step.mat(v, j, c, d, e, fs)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), y, z}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  ends.same(x, Sn.Code.steps(x), 1n, n, Mat.step(b, Sv.Is.label(v), Fl.State{c, e, fs}, Fl.State{d, e, fs}), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), y, z}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, y, z), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
    run.one(n, b, Nt.Test.lab{j}, ea, y, z, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), w, Sv.test.lab(v, j, a, Nt.Wd.none{}, term)),
    mat.go(b, Sv.Is.label(v), x, n, c, d, env, k, m, ls, h, e, fs, ea, Sv.Val.word(v, a), w, Sv.test.label(v, a, Nt.Wd.none{}, term), i1, i2))

def sim.mat(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: Ss.T(Fl.Atom.fits(b)), i1: Sn.Sim(x, n, c, p), i2: Sn.Sim(x, n, d, p)) ->
  Sn.Sim(x, n, Fl.Code.mat{b, j, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.mat{b, j, c, d}, e, fs} : Fl.State}
      +ea = Sl.Atom.exp(env, b)
      ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, env, k, m), Sl.Code.gen(d, env, k, m), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), cm, Sl.Ins.stuck()}}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.mat(v, j, c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sl.Ins.stuck()}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.mat(v, j, c, d, e, fs), {==}, {==}),
          +v => +a => ev => +term => given => mat.use(x, n, j, c, d, env, k, m, ls, h, e, fs, ea, v, a, term, given, i1, i2)))

# Lists
# -----

def nil.con(b: Fl.Val, +c: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(c))) -> {Nt.Test.run(Nt.Test.nil{}, Sv.Val.word(Fl.Val.con{c, b}, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match b:
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      Sv.test.nil(c, a, Nt.Wd.none{}, term)
    case Fl.Val.con{+a1, +b1}:
      {==}

def more.use(v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +a: Sv.Ad, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), w: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>},
  i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.more(v, c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sn.Gen.code(Sl.Code.gen(c, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      Inl{(0n, {==})}
    case Fl.Val.rfl{}:
      Inl{(0n, {==})}
    case Fl.Val.opq{}:
      Inl{(0n, {==})}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{(0n, {==})}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.nat{+n1}:
      Inl{(0n, {==})}
    case Fl.Val.u32{+u1}:
      Inl{(0n, {==})}
    case Fl.Val.word{+n1, +w1}:
      Inl{(0n, {==})}
    case Fl.Val.odd{+k1}:
      Inl{(0n, {==})}
    case Fl.Val.fun{+f1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{(0n, {==})}
    case Fl.Val.nil{}:
      ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sn.Gen.code(Sl.Code.gen(c, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        run.one(n, True{}, Nt.Test.nil{}, ea, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, h, Ss.Fix.fs(x), Nt.Wd.nil{}, w, {==}), i2)
    case Fl.Val.con{+a1, +b1}:
      ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c, e, fs}}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sn.Gen.code(Sl.Code.gen(c, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        run.one(n, False{}, Nt.Test.nil{}, ea, Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sn.Gen.code(Sl.Code.gen(c, env, k, m)), ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.con{a1, b1}, a), w,
          nil.con(b1, a1, a, K.and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), good)))), i1)

def more.has(+v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +ea: Nt.Exp, +a: Sv.Ad, given: Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Has(h, ls, ea, v, a)),
  i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.more(v, c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sn.Gen.code(Sl.Code.gen(c, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  (good, (w, _)) = given
  more.use(v, x, n, c, d, env, k, m, ls, h, e, fs, ea, a, good, w, i1, i2)

def sim.more(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: Ss.T(Fl.Atom.fits(b)), i1: Sn.Sim(x, n, c, p), i2: Sn.Sim(x, n, d, p)) ->
  Sn.Sim(x, n, Fl.Code.more{b, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.more{b, c, d}, e, fs} : Fl.State}
      +ea = Sl.Atom.exp(env, b)
      ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, env, k, m), Sl.Code.gen(d, env, k, m), ch => cm => Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), cm, ch}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        with.any(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, v => Fl.Step.more(v, c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), Sn.Gen.code(Sl.Code.gen(c, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          Sn.any.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.more(v, c, d, e, fs), {==}, {==}),
          +v => +a => ev => given => more.has(v, x, n, c, d, env, k, m, ls, h, e, fs, ea, a, given, i1, i2)))
