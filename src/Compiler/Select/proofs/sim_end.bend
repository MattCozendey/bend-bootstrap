# selection: one instruction in both runs
# =======================================

import Base
import ./sim_path.bend as Ph
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp

# Ends
# ----

# where Flow is at a state whose next step is wrong, or stuck
def ends.wrong(-x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.State, -r: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Ss.Ends(x, b, k, n, Fl.Step.next{s}, r):
  Inl{(1n, e)}

def ends.stuck(-x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.State, -r: Nt.Res, +t: Nt.State, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step},
  g: {r == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}) -> Ss.Ends(x, b, k, n, Fl.Step.next{s}, r):
  Inr{Inl{((1n, e), Inl{(t, g)})}}

def ends.more(-x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, l: Gc.Lt(n, b)) -> Ss.Ends(x, b, k, n, t, r):
  Inr{Inr{Inl{(g, l)}}}

# Flow makes one step first
def ends.step(+x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, -r: Nt.Res, +l: Ph.Inner(s), h: Ss.Ends(x, b, k, n, Fl.State.step(Ss.Fix.bs(x), s), r)) -> Ss.Ends(x, b, k, n, Fl.Step.next{s}, r):
  match h:
    case Inl{(+i, e)}:
      Inl{(1n+i, e)}
    case Inr{Inl{((+i, e), g)}}:
      Inr{Inl{((1n+i, e), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(g, Inl{l})}}}}:
      Inr{Inr{Inr{Inl{(g, Inl{l})}}}}
    case Inr{Inr{Inr{Inl{(g, Inr{(+i, (+u, (e, l)))})}}}}:
      Inr{Inr{Inr{Inl{(g, Inr{(1n+i, (u, (e, l)))})}}}}
    case Inr{Inr{Inr{Inr{(+i, (+u, (+c, (+p, (e, g)))))}}}}:
      Inr{Inr{Inr{Inr{(1n+i, (u, (c, (p, (Ph.step(Ss.Fix.bs(x), i, s, u, l, e), g)))))}}}}

# both make a step, and go on
def ends.go(+x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -t: Fl.Step, -r: Nt.Res, -q: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, g: {r == q : Nt.Res},
  h: Ss.Ends(x, b, k, n, t, q)) -> Ss.Ends(x, b, k, n, Fl.Step.next{s}, r):
  %Equal.sym(Nt.Res, r, q, g) : Ss.Ends(x, b, k, n, Fl.Step.next{s}, _)
  ends.step(x, b, k, n, s, q, l, (%Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), t, e) : Ss.Ends(x, b, k, n, _, q); h))

# Steps of Flow
# -------------

# the step of s, which looks at the value of an atom: that of a term, or any
def One(+bs: List<&2, Fl.Block>, +s: Fl.State, +m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Step) -> Data:
  Gc.Alt({Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step},
    Hp.Ex(Fl.Val, v => Gc.And({m == Some{v} : Maybe<&2, Fl.Val>}, Gc.And(Ss.T(Fl.Val.is_term(v)), {Fl.State.step(bs, s) == f(v) : Fl.Step}))))

def Any(+bs: List<&2, Fl.Block>, +s: Fl.State, +m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Step) -> Data:
  Gc.Alt({Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}, Hp.Ex(Fl.Val, v => Gc.And({m == Some{v} : Maybe<&2, Fl.Val>}, {Fl.State.step(bs, s) == f(v) : Fl.Step})))

def step.unfine(-bs: List<&2, Fl.Block>, -s: Fl.State, e: {Fl.State.is_fine(s) == False{} : Bool}) -> {Fl.State.step(bs, s) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(s), False{}, e) : {Fl.State.step.if(_, bs, s) == Fl.Step.wrong{} : Fl.Step}
  {==}

def step.fine(-bs: List<&2, Fl.Block>, -s: Fl.State, -t: Fl.Step, e: {Fl.State.is_fine(s) == True{} : Bool}, g: {Fl.State.step.of(bs, s) == t : Fl.Step}) -> {Fl.State.step(bs, s) == t : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(s), True{}, e) : {Fl.State.step.if(_, bs, s) == t : Fl.Step}
  g

def one.some(b: Bool, +bs: List<&2, Fl.Block>, +s: Fl.State, +v: Fl.Val, -f: Fl.Val -> Fl.Step, t: {Fl.Val.is_term(v) == b : Bool}, e: {Fl.State.is_fine(s) == b : Bool}, g: {Fl.State.step.of(bs, s) == f(v) : Fl.Step}) ->
  One(bs, s, Some{v}, f):
  match b:
    case True{}:
      Inr{(v, ({==}, (t, step.fine(bs, s, f(v), e, g))))}
    case False{}:
      Inl{step.unfine(bs, s, e)}

def one.step(m: Maybe<&2, Fl.Val>, +bs: List<&2, Fl.Block>, +s: Fl.State, -f: Fl.Val -> Fl.Step, e: {Fl.State.is_fine(s) == Fl.Val.is_term(Maybe.default(&2, Fl.Val, m, Fl.Val.nil{})) : Bool},
  g: {Fl.State.step.of(bs, s) == Fl.Step.with(m, f) : Fl.Step}) -> One(bs, s, m, f):
  match m:
    case Some{+v}:
      one.some(Fl.Val.is_term(v), bs, s, v, f, {==}, e, g)
    case None{}:
      Inl{step.unfine(bs, s, e)}

def any.step(m: Maybe<&2, Fl.Val>, +bs: List<&2, Fl.Block>, +s: Fl.State, -f: Fl.Val -> Fl.Step, e: {Fl.State.is_fine(s) == True{} : Bool},
  g: {Fl.State.step.of(bs, s) == Fl.Step.with(m, f) : Fl.Step}) -> Any(bs, s, m, f):
  match m:
    case Some{+v}:
      Inr{(v, ({==}, step.fine(bs, s, f(v), e, g)))}
    case None{}:
      Inl{step.fine(bs, s, Fl.Step.wrong{}, e, g)}

# Words of atoms
# --------------

def atom.holds(b: Fl.Atom, p: Sp.Pt, -x: Ss.Fix, -a: Nat, at: Sp.At(x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, +e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Gc.And(Se.Exp.holds(Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))):
  match b p at:
    case Fl.Atom.loc{+i} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{rel, Tuple{_, Tuple{ge, _}}}}}}:
      ((%K.add.zero(i) : Se.Exp.holds(Sl.Env.at(env, _), Re.Tree.of(v), ls, h); Se.rel.at(y, i, env, 0n, ls, h, v, rel, e)), Sp.good.at(y, i, v, ge, e))
    case Fl.Atom.imm{+u} Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} _:
      +f = fits
      %K.some.inj(Fl.Val, u, v, e) : Gc.And(Ss.Here.holds(h, Re.Tree.of(_), Sl.Wd.of(u)), Ss.T(Re.Val.is_good(_, Re.Place.value{})))
      (Sp.flat.holds(u, h, f), Sp.flat.good(u, f))

# the word w of the atom b, which holds the value v
def Atom.word(+p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val) -> Data:
  Gc.And(Se.Evals(Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))

def atom.word.of(p: Sp.Pt, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -a: Nat, at: Sp.At(x, p, a), +b: Fl.Atom, +v: Fl.Val,
  h: Gc.And(Se.Exp.holds(Sp.Pt.exp(p, b), Re.Tree.of(v), Sp.Pt.ls(p), Sp.Pt.h(p)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))) -> Atom.word(p, b, v):
  match p at h:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, _} Tuple{holds, good}:
      (Se.exp.eval(Sl.Atom.exp(env, b), x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), ls, holds), good)

def atom.word(+b: Fl.Atom, +p: Sp.Pt, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -a: Nat, +at: Sp.At(x, p, a), fits: Ss.T(Fl.Atom.fits(b)), +v: Fl.Val, e: {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>}) -> Atom.word(p, b, v):
  atom.word.of(p, x, fine, a, at, b, v, atom.holds(b, p, x, a, at, fits, v, e))

# the word of the frames
def frame.word(p: Sp.Pt, +x: Ss.Fix, +fine: Ss.Fix.fine(x), -a: Nat, at: Sp.At(x, p, a)) -> Se.Evals(Sp.Pt.k(p), Re.Frames.tree(Sp.Pt.fs(p)), Sp.Pt.ls(p), Sp.Pt.h(p)):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +y, +fs} Tuple{live, Tuple{_, Tuple{_, Tuple{_, Tuple{top, _}}}}}:
      Se.exp.eval(k, x, fine, h, live, Re.Frames.tree(fs), Sp.frames.value(fs), ls, top)

# Tests
# -----

# the test o of the word that e gives
def test.one(h: Ss.Here, +o: Nt.Test, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +b: Bool, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(Ss.Here.state(h), o, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), e, ls), Some{w}, g) : {Nt.Exp.test.run(o, _, Some{Nt.Wd.none{}}) == Some{b} : Maybe<&2, Bool>}
      t

# Codes
# -----

def Gen.code(g: Sl.Gen) -> Nt.Ins:
  match g:
    case Sl.Gen{c, _}:
      c

def code.with(g: Sl.Gen, -m: Nat, -f: Nt.Ins -> Nt.Ins) -> {Gen.code(Sl.Gen.with(g, m, f)) == f(Gen.code(g)) : Nt.Ins}:
  match g:
    case Sl.Gen{_, _}:
      {==}

def code.or(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> {Gen.code(Sl.Gen.or(g, h, f)) == f(Gen.code(g), Gen.code(h)) : Nt.Ins}:
  match g h:
    case Sl.Gen{_, _} Sl.Gen{_, _}:
      {==}

def code.or3(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins) -> {Gen.code(Sl.Gen.or3(g, h, i, f)) == f(Gen.code(g), Gen.code(h), Gen.code(i)) : Nt.Ins}:
  match g h i:
    case Sl.Gen{_, _} Sl.Gen{_, _} Sl.Gen{_, _}:
      {==}

# The runs from a point
# ---------------------

def Pt.step(+p: Sp.Pt, c: Fl.Code) -> Fl.Step:
  Fl.Step.next{Fl.State{c, Sp.Pt.e(p), Sp.Pt.fs(p)}}

# the instructions of c at the point p
def Pt.code(+p: Sp.Pt, c: Fl.Code) -> Nt.Ins:
  Gen.code(Sl.Code.gen(c, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p)))

# the run of the instructions i at the point p, with n steps
def Pt.run(x: Ss.Fix, +p: Sp.Pt, n: Nat, i: Nt.Ins) -> Nt.Res:
  Nt.Ins.run(n, i, Sp.Pt.ls(p), Sp.Pt.state(p), Ss.Fix.fs(x))

# enough steps for a code that calls a helper
def Code.steps(+x: Ss.Fix) -> Nat:
  1n+Gc.Steps(Ss.Fix.max(x))

# the code c does at the point p what Flow does
def Sim(+x: Ss.Fix, +n: Nat, +c: Fl.Code, +p: Sp.Pt) -> Data:
  Ss.Ends(x, Code.steps(x), 1n, n, Pt.step(p, c), Pt.run(x, p, n, Pt.code(p, c)))

# The continuation binds the result of the operation in the next local.
def Pt.bind(+p: Sp.Pt, d: Fl.Code) -> Nt.Ins:
  Gen.code(Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)))

def Pt.next(+p: Sp.Pt, d: Fl.Code, v: Fl.Val) -> Fl.Step:
  Fl.Step.next{Fl.State{d, Fl.Val.snoc(Sp.Pt.e(p), v), Sp.Pt.fs(p)}}

# Running i binds v and continues at d.
def Pt.goal(+x: Ss.Fix, +n: Nat, d: Fl.Code, +p: Sp.Pt, v: Fl.Val, i: Nt.Ins) -> Data:
  Ss.Ends(x, Code.steps(x), 1n, n, Pt.next(p, d, v), Pt.run(x, p, n, i))

# A continuation works at every point with enough room.
def Continue(+x: Ss.Fix, n: Nat, d: Fl.Code, room: Nat) -> Type:
  @+q: Sp.Pt -> Sp.At(x, q, room) -> Sim(x, n, d, q)
