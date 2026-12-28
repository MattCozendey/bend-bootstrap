# selection: how a function of the runtime ends its round
# =======================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_end.bend as Sn
import ./sim_tail.bend as Tl
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./sim_rstart.bend as Rs
import ./sim_makes.bend as Mk

# Ends
# ----

def fuel.one(+n: Nat, +p: Nat, np: {n == 1n+p : Nat}) -> Rd.Fuel(n, 1n, p):
  %Equal.sym(Nat, n, 1n+p, np) : Rd.Fuel(_, 1n, p)
  (K.le.lt(p, 1n+p, K.le.refl(p)), K.le.refl(1n+p))

def few.steps(+x: Ss.Fix, +n: Nat, e: {n == 0n : Nat}) -> Gc.Lt(n, Sn.Code.steps(x)):
  %Equal.sym(Nat, n, 0n, e) : Gc.Lt(_, Sn.Code.steps(x))
  {==}

# c goes over into the call d
def pass(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +d: Ss.Call, +r: Nt.Res, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, rank: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
  words: Ss.T(Ss.Call.is_good(d)) -> Gc.Le(Rd.Call.words(d), Nat.add(17n, Rd.Call.words(c))), mk: Mk.Makes(x, n, d, r)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  match mk:
    case Inl{Tuple{+n0, more}}:
      Inr{Inr{Inl{(more, few.steps(x, n, n0))}}}
    case Inr{Tuple{+p, Tuple{+np, +is2}}}:
      Inr{Inr{Inr{Inr{Inr{(d, (p, (e, (rank, (words(Rs.call.good(x, d, p, r, is2)), (fuel.one(n, p, np), is2))))))}}}}}

def run.none(+bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, e: {t == Fl.Step.next{s} : Fl.Step}) -> {Fl.State.run(0n, bs, t) == Fl.Step.next{s} : Fl.Step}:
  %Equal.sym(Fl.Step, t, Fl.Step.next{s}, e) : {Fl.State.run(0n, bs, _) == Fl.Step.next{s} : Fl.Step}
  {==}

# Flow goes from c to the state s, which calls d
def next(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +s: Fl.State, +d: Ss.Call, +r: Nt.Res, e1: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.next{s} : Fl.Step}, e2: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
  words: Ss.T(Ss.Call.is_good(d)) -> Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)), mk: Mk.Makes(x, n, d, r)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  match mk:
    case Inl{Tuple{+n0, more}}:
      Inr{Inr{Inl{(more, few.steps(x, n, n0))}}}
    case Inr{Tuple{+p, Tuple{+np, +is2}}}:
      Inr{Inr{Inr{Inr{Inl{(0n, (s, (d, (p, (run.none(Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s, e1), (e2, (words(Rs.call.good(x, d, p, r, is2)), (fuel.one(n, p, np), is2))))))))}}}}}

# both are stuck
def halt(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, +s: Nt.State, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.stuck{} : Fl.Step}, g: {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  Inr{Inl{((0n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.stuck{}, e) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.stuck{} : Fl.Step}; {==})), Inl{(s, g)})}}

# Flow is wrong at once, or after one step
def wrong(+x: Ss.Fix, +n: Nat, +c: Ss.Call, -r: Nt.Res, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  Inl{(0n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.wrong{}, e) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; {==}))}

def wrong.next(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +s: Fl.State, -r: Nt.Res, e: {Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.next{s} : Fl.Step}, g: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  Inl{(1n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.next{s}, e) : {Fl.State.run(1n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step};
    %Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), Fl.Step.wrong{}, g) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; {==}))}

def same(+x: Ss.Fix, +n: Nat, +c: Ss.Call, -r: Nt.Res, -q: Nt.Res, g: {r == q : Nt.Res}, h: Rd.Round(x, Sn.Code.steps(x), 1n, n, c, q)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  %Equal.sym(Nt.Res, r, q, g) : Rd.Round(x, Sn.Code.steps(x), 1n, n, c, _)
  h

# What Flow does
# --------------

def give.step(+bs: List<&2, Fl.Block>, +v: Fl.Val, fs: List<&2, Fl.Frame>) -> {Fl.Step.ret(bs, v, fs) == Ss.Call.step(bs, Ss.Give.call(v, fs)) : Fl.Step}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def eval.not(+bs: List<&2, Fl.Block>, v: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {Fl.Val.is_data(v) == False{} : Bool}) -> {Fl.Step.eval(bs, v, fs) == Ss.Call.step(bs, Ss.Eval.call(False{}, v, fs)) : Fl.Step}:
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

def eval.if(b: Bool, +bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {Fl.Val.is_data(v) == b : Bool}) -> {Fl.Step.eval(bs, v, fs) == Ss.Call.step(bs, Ss.Eval.call(b, v, fs)) : Fl.Step}:
  match b:
    case True{}:
      %Equal.sym(Bool, Fl.Val.is_data(v), True{}, e) : {Fl.Step.eval.if(_, bs, v, fs) == Ss.Call.step(bs, Ss.Give.call(v, fs)) : Fl.Step}
      give.step(bs, v, fs)
    case False{}:
      eval.not(bs, v, fs, e)

# the call that evaluates v does what Flow does for it
def eval.step(+bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> {Fl.Step.eval(bs, v, fs) == Ss.Call.step(bs, Ss.Eval.call(Fl.Val.is_data(v), v, fs)) : Fl.Step}:
  eval.if(Fl.Val.is_data(v), bs, v, fs, {==})

# the state that evaluates v, and nothing else
def Eval.state(v: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs}

def state.step(+bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, term: Ss.T(Fl.Val.is_term(v))) -> {Fl.State.step(bs, Eval.state(v, fs)) == Fl.Step.eval(bs, v, fs) : Fl.Step}:
  Sn.step.fine(bs, Eval.state(v, fs), Fl.Step.eval(bs, v, fs), term, {==})

def state.wrong(+bs: List<&2, Fl.Block>, +v: Fl.Val, +fs: List<&2, Fl.Frame>, no: {Fl.Val.is_term(v) == False{} : Bool}) -> {Fl.State.step(bs, Eval.state(v, fs)) == Fl.Step.wrong{} : Fl.Step}:
  Sn.step.unfine(bs, Eval.state(v, fs), no)

# Words
# -----

def seventeen(+a: Nat, +w: Nat, +b: Nat, h: Gc.Le(a, w), g: Gc.Le(w, b)) -> Gc.Le(a, Nat.add(17n, b)):
  L.lin([a, w, b], L.V{0n}, L.P{L.C{17n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}], (h, (g, Unit{})), {==})
