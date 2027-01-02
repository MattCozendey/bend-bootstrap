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
import ../../../Shared/proofs/split.bend as By
import ./rt_kit.bend as Srt_kit
import ./terms.bend as Te
import ../../Spirv/Build/proofs/terms.bend as Te2

# The value of an atom
# --------------------

# e gives the word of the value v, whose cell is at a
def Has(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, +a: Sv.Ad) -> Data:
  Gc.And({Ss.exp.state(h, e, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, Sv.holds.of(h, v, a))

def has.of(+h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, evals: Se.Evals(e, Re.Tree.of(v), ls, h)) -> Hp.Ex(Sv.Ad, a => Has(h, ls, e, v, a)):
  (+w, (g, +holds)) = evals
  {\{Tuple: +a2 => q_c => (+q = {q_c : {w == Sv.Tree.word(Re.Val.tree(v, False{}), a2) : Nt.Wd}}; (a2, ((%q : {Ss.exp.state(h, e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%q : Ss.Here.holds(h, Re.Tree.of(v), _); holds)))); \{}} : @i2: Hp.Ex(Sv.Ad, a3 => {w == Sv.word.of(v, a3) : Nt.Wd}) -> Hp.Ex(Sv.Ad, a3 => Has(h, ls, e, v, a3))}(Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

# what is known of the value v of the atom b
def Given(+p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, +a: Sv.Ad) -> Data:
  Gc.And(K.Yes(Re.is_good.value(v)), Has(Sp.Pt.h(p), Sp.Pt.ls(p), Sl.Atom.exp(Sp.Pt.env(p), b), v, a))

def given.word(p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, w: Sn.Atom.word(p, b, v)) -> Hp.Ex(Sv.Ad, a => Given(p, b, v, a)):
  match p w:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{evals, good}:
      {\{Tuple: a2 => g => (a2, (good, g)); \{}} : @h2: Hp.Ex(Sv.Ad, a3 => Has(Sp.Pt.h(p), Sp.Pt.ls(p), Sl.Atom.exp(Sp.Pt.env(p), b), v, a3)) -> Hp.Ex(Sv.Ad, a3 => Given(p, b, v, a3))}(has.of(h, ls, Sl.Atom.exp(env, b), v, evals))

def given.use(-p: Sp.Pt, -b: Fl.Atom, -v: Fl.Val, -g: Data, i: Hp.Ex(Sv.Ad, a => Given(p, b, v, a)), f: @+a: Sv.Ad -> Given(p, b, v, a) -> g) -> g:
  (+a, h) = i
  f(a, h)

# the code of the state s, whose step looks at the value v of a term that the atom b has: the
# rest of the proof can take v and its word
def with.one(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +b: Fl.Atom, fits: K.Yes(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.One(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Fl.Atom.val(Sp.Pt.e(p), b) == Some{v} : Maybe<&2, Fl.Val>} -> K.Yes(Fl.Val.is_term(v)) -> Given(p, b, v, a) -> Ss.Ends(x, y, k, n, f(v), r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{(+v, (+ev, (term, es)))}:
      Sn.ends.go(x, y, k, n, s, f(v), r, r, es, {==},
        given.use(p, b, v, Ss.Ends(x, y, k, n, f(v), r), given.word(p, b, v, Sn.atom.word(b, p, x, fine, room, at, fits, v, ev)), a => g => go(v, a, ev, term, g)))

# the same for one that looks at any value
def with.any(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +b: Fl.Atom, fits: K.Yes(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.Any(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Fl.Atom.val(Sp.Pt.e(p), b) == Some{v} : Maybe<&2, Fl.Val>} -> Given(p, b, v, a) -> Ss.Ends(x, y, k, n, f(v), r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{(+v, (+ev, es))}:
      Sn.ends.go(x, y, k, n, s, f(v), r, r, es, {==},
        given.use(p, b, v, Ss.Ends(x, y, k, n, f(v), r), given.word(p, b, v, Sn.atom.word(b, p, x, fine, room, at, fits, v, ev)), a => g => go(v, a, ev, g)))

# Ends of both runs
# -----------------

def stuck.run(+n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Ss.run.stuck(n, ls, h, fs) == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Status.none()}, ls, Ss.Here.state(h), fs, Nt.Status.none(), Se.exp.imm(h, Nt.Status.none(), ls))

# where Flow is stuck, and the code says so
def ends.halt(-x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> Ss.Ends(x, y, k, n, Fl.Step.stuck{}, Ss.run.stuck(n, ls, h, fs)):
  Inr{Inl{((0n, {==}), Inl{(Ss.Here.state(h), stuck.run(n, ls, h, fs))})}}

# the run of a test of the word that e gives
def run.one(+n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, g: {Ss.exp.state(h, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(n, Nt.Ins.if{o, e, Sl.Exp.any(), i, j}, ls, Ss.Here.state(h), fs) == Nt.Ins.run(n, Sr.Pick(b, i, j), ls, Ss.Here.state(h), fs) : Nt.Res}:
  Sr.run.if(n, b, o, e, Sl.Exp.any(), i, j, ls, Ss.Here.state(h), fs, Srt_kit.test.one(h, o, e, ls, w, b, g, t))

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
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, e, fs}), Nt.Ins.run(n, Sr.Pick(b, Sn.code.gen2(d, env, k, m), Sl.Ins.stuck()), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match b:
    case True{}:
      ih
    case False{}:
      ends.halt(x, Sn.Code.steps(x), 1n, n, ls, h, Ss.Fix.fs(x))

def sim.data(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: K.Yes(Fl.Atom.fits(b)), ih: Sn.Sim(x, n, d, p)) -> Sn.Sim(x, n, Fl.Code.data{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t1 = Ss.Here.state(h)
      +s = {Fl.State{Fl.Code.data{b, d}, e, fs} : Fl.State}
      +g = Sl.Code.gen(d, env, k, m)
      +ea = Sl.Atom.exp(env, b)
      ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g, 0n, i => Te2.if.data(ea, i), ls, t1, Ss.Fix.fs(x),
        with.one(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}),
          Nt.Ins.run(n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), Sn.Gen.code(g), Sl.Ins.stuck()}, ls, t1, Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), {==}, {==}),
          +v => +a => ev => term => given => {\{Tuple: good => \{Tuple: w => _ => (+c = Sn.code.gen2(d, env, k, m); +b2 = Fl.Val.is_data(v); ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b2, Fl.State{d, e, fs}), Nt.Ins.run(n, Te2.if.data(ea, c), ls, t1, Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b2, c, Sl.Ins.stuck()), ls, t1, Ss.Fix.fs(x)), run.one(n, b2, Nt.Test.data{}, ea, c, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), w, Sv.test.data(v, a, term, good)), if.go(b2, x, n, d, env, k, m, ls, h, e, fs, ih))); \{}}; \{}} : @given2: Gc.And(K.Yes(Re.is_good.value(v)), Has(h, ls, ea, v, a)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(Fl.Val.is_data(v), Fl.State{d, e, fs}), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.data{}, ea, Sl.Exp.any(), Sn.code.gen2(d, env, k, m), Sl.Ins.stuck()}, ls, t1, Ss.Fix.fs(x)))}(given)))

def sim.rfl(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: K.Yes(Fl.Atom.fits(b)), ih: Sn.Sim(x, n, d, p)) -> Sn.Sim(x, n, Fl.Code.rfl{b, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t2 = Ss.Here.state(h)
      -t1: Fl.State = Fl.State{d, e, fs}
      +s = {Fl.State{Fl.Code.rfl{b, d}, e, fs} : Fl.State}
      +g = Sl.Code.gen(d, env, k, m)
      +ea = Sl.Atom.exp(env, b)
      ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, g, 0n, i => Te2.if.rfl(ea, i), ls, t2, Ss.Fix.fs(x),
        with.one(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.rfl(v, t1), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), Sn.Gen.code(g), Sl.Ins.stuck()}, ls, t2, Ss.Fix.fs(x)),
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.rfl(v, t1), {==}, {==}),
          +v => +a => ev => term => given => {\{Tuple: _ => \{Tuple: w => _ => (+c = Sn.code.gen2(d, env, k, m); -t3 = Nt.Ins.run(n, Te2.if.rfl(ea, c), ls, t2, Ss.Fix.fs(x)); +b2 = Sv.Is.rfl(v); %Equal.sym(Fl.Step, Fl.Step.rfl(v, t1), Fl.Step.if(b2, t1), {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> {Fl.Step.rfl(v2, t1) == Fl.Step.if(Sv.Is.rfl(v2), t1) : Fl.Step}}(v)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, t3); ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b2, t1), t3, Nt.Ins.run(n, Sr.Pick(b2, c, Sl.Ins.stuck()), ls, t2, Ss.Fix.fs(x)), run.one(n, b2, Nt.Test.rfl{}, ea, c, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), w, Sv.test.rfl(v, a, Nt.Wd.none{}, term)), if.go(b2, x, n, d, env, k, m, ls, h, e, fs, ih))); \{}}; \{}} : @given2: Gc.And(K.Yes(Re.is_good.value(v)), Has(h, ls, ea, v, a)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.rfl(v, t1), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.rfl{}, ea, Sl.Exp.any(), Sn.code.gen2(d, env, k, m), Sl.Ins.stuck()}, ls, t2, Ss.Fix.fs(x)))}(given)))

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

def sim.mat(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +j: List<&2, Word(8n)>, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: K.Yes(Fl.Atom.fits(b)), i1: Sn.Sim(x, n, c, p), i2: Sn.Sim(x, n, d, p)) ->
  Sn.Sim(x, n, Fl.Code.mat{b, j, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t9 = Sn.code.gen2(c, env, k, m)
      +t6 = Sn.code.gen2(d, env, k, m)
      +t3 = Ss.Here.state(h)
      +s = {Fl.State{Fl.Code.mat{b, j, c, d}, e, fs} : Fl.State}
      +ea = Sl.Atom.exp(env, b)
      +t1: Nt.Ins = Nt.Ins.if{Nt.Test.is_lab{}, ea, Sl.Exp.any(), t6, Sl.Ins.stuck()}
      -t4 = Nt.Ins.run(n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), t9, t1}, ls, t3, Ss.Fix.fs(x))
      ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, env, k, m), Sl.Code.gen(d, env, k, m), ch => cm => Te2.if.lab(j, ea, ch, cm), ls, t3, Ss.Fix.fs(x),
        with.one(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.mat(v, j, c, d, e, fs), t4,
          Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.mat(v, j, c, d, e, fs), {==}, {==}),
          +v => +a => ev => +term => given => (+t8 = Sv.Val.word(v, a); {\{Tuple: _ => \{Tuple: +w => _ => (+y = t9; +z = {t1 : Nt.Ins}; -t5 = Nt.Ins.run(n, Nt.Ins.if{Nt.Test.lab{j}, ea, Sl.Exp.any(), y, z}, ls, t3, Ss.Fix.fs(x)); +b4 = Sv.Is.lab(v, j); -t7 = Mat.step(b4, Sv.Is.label(v), Fl.State{c, e, fs}, Fl.State{d, e, fs}); %Equal.sym(Fl.Step, Fl.Step.mat(v, j, c, d, e, fs), t7, {\{Fl.Val.lab: k1 => By.bool(Sd.Name.is_eq(k1, j), b2 => {Fl.Step.pick(b2, c, d, e, fs) == Mat.step(b2, True{}, Fl.State{c, e, fs}, Fl.State{d, e, fs}) : Fl.Step}, {==}, {==}); \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> {Fl.Step.mat(v2, j, c, d, e, fs) == Mat.step(Sv.Is.lab(v2, j), Sv.Is.label(v2), Fl.State{c, e, fs}, Fl.State{d, e, fs}) : Fl.Step}}(v)) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, _, t5); ends.same(x, Sn.Code.steps(x), 1n, n, t7, t5, Nt.Ins.run(n, Sr.Pick(b4, y, z), ls, t3, Ss.Fix.fs(x)), run.one(n, b4, Nt.Test.lab{j}, ea, y, z, ls, h, Ss.Fix.fs(x), t8, w, Sv.test.lab(v, j, a, Nt.Wd.none{}, term)), {\{True: _ => t2 => i1; \{False: \{True: t2 => ends.same(x, Sn.Code.steps(x), 1n, n, Te.next.State2(d, e, fs), Nt.Ins.run(n, t1, ls, t3, Ss.Fix.fs(x)), Nt.Ins.run(n, t6, ls, t3, Ss.Fix.fs(x)), run.one(n, True{}, Nt.Test.is_lab{}, ea, t6, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), t8, w, t2), i2); \{False: t2 => ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Nt.Ins.run(n, t1, ls, t3, Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.stuck(), ls, t3, Ss.Fix.fs(x)), run.one(n, False{}, Nt.Test.is_lab{}, ea, t6, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), t8, w, t2), ends.halt(x, Sn.Code.steps(x), 1n, n, ls, h, Ss.Fix.fs(x))); \{}}}; \{}}} : @b3: Bool -> @b22: Bool -> @t2: {Nt.Test.run(Nt.Test.is_lab{}, t8, Nt.Wd.none{}) == Some{b22} : Maybe<&2, Bool>} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Mat.step(b3, b22, Fl.State{c, e, fs}, Fl.State{d, e, fs}), Nt.Ins.run(n, Sr.Pick(b3, t9, t1), ls, t3, Ss.Fix.fs(x)))}(b4, Sv.Is.label(v), Sv.test.label(v, a, Nt.Wd.none{}, term)))); \{}}; \{}} : @given2: Gc.And(K.Yes(Re.is_good.value(v)), Has(h, ls, ea, v, a)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.mat(v, j, c, d, e, fs), t4)}(given))))

# Lists
# -----

def nil.con(b: Fl.Val, +c: Fl.Val, +a: Sv.Ad, term: K.Yes(Fl.Val.is_term(c))) -> {Nt.Test.run(Nt.Test.nil{}, Sv.word.con(c, b, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match b:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      Sv.test.nil(c, a, Nt.Wd.none{}, term)
    case Fl.Val.con{_, _}:
      {==}

def sim.more(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), fits: K.Yes(Fl.Atom.fits(b)), i1: Sn.Sim(x, n, c, p), i2: Sn.Sim(x, n, d, p)) ->
  Sn.Sim(x, n, Fl.Code.more{b, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t4 = Ss.Here.state(h)
      +t3 = Sn.code.gen2(c, env, k, m)
      +t2 = Sn.code.gen2(d, env, k, m)
      +s = {Fl.State{Fl.Code.more{b, c, d}, e, fs} : Fl.State}
      +ea = Sl.Atom.exp(env, b)
      -t1 = Nt.Ins.run(n, Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), t2, t3}, ls, t4, Ss.Fix.fs(x))
      ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(c, env, k, m), Sl.Code.gen(d, env, k, m), ch => cm => Nt.Ins.if{Nt.Test.nil{}, ea, Sl.Exp.any(), cm, ch}, ls, t4, Ss.Fix.fs(x),
        with.any(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.more(v, c, d, e, fs), t1,
          Sn.any.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.more(v, c, d, e, fs), {==}, {==}),
          +v => +a => ev => given => {\{Tuple: good => \{Tuple: w => _ => {\{Fl.Val.lab: _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.rfl: good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.opq: good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.tup: _ => _ => _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.ctor: _ => _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.nat: _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.u32: _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.word: _ => _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.odd: _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.fun: _ => _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.exp: _ => _ => good2 => w2 => Inl{(0n, {==})}; \{Fl.Val.nil: good2 => w2 => ends.same(x, Sn.Code.steps(x), 1n, n, Te.next.State2(d, e, fs), t1, Nt.Ins.run(n, t2, ls, t4, Ss.Fix.fs(x)), run.one(n, True{}, Nt.Test.nil{}, ea, t2, t3, ls, h, Ss.Fix.fs(x), Nt.Wd.nil{}, w2, {==}), i2); \{Fl.Val.con: +a1 => +b1 => good2 => w2 => ends.same(x, Sn.Code.steps(x), 1n, n, Te.next.State2(c, e, fs), t1, Nt.Ins.run(n, t3, ls, t4, Ss.Fix.fs(x)), run.one(n, False{}, Nt.Test.nil{}, ea, t2, t3, ls, h, Ss.Fix.fs(x), Sv.word.con(a1, b1, a), w2, nil.con(b1, a1, a, K.and.l(Fl.Val.is_term(a1), Re.is_good.value(a1), K.and.l(Fl.Val.is_term(a1) && Re.is_good.value(a1), Re.is_good.value(b1), good2)))), i1); \{}}}}}}}}}}}}}} : @v2: Fl.Val -> @good2: K.Yes(Re.is_good.value(v2)) -> @w2: {Ss.exp.state(h, ea, ls) == Some{Sv.Val.word(v2, a)} : Maybe<&2, Nt.Wd>} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.more(v2, c, d, e, fs), t1)}(v, good, w); \{}}; \{}} : @given2: Gc.And(K.Yes(Re.is_good.value(v)), Has(h, ls, ea, v, a)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.more(v, c, d, e, fs), t1)}(given)))
