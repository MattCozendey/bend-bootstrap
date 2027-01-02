# Drive: how the run of a block is put together, one instruction after the other
# ==============================================================================

import Base
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./rel.bend as R
import ./tab_nat.bend as T
import ./run.bend as N
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L

# Words
# -----

# no words are few
def ever.zero(+x: R.Cx) -> R.Ever(x, 0n):
  (0n, (True{}, (R.Cx.words(x), ({==}, {==}))))

# the larger number is one of the two
def max.one(v: Nat, w: Nat) -> K1.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat}):
  match v w:
    case 0n w0:
      (False{}, {==})
    case 1n+v0 0n:
      (True{}, {==})
    case 1n+(+v0) 1n+(+w0):
      -t2 = Nat.max(v0, w0)
      -t1 = K1.Alt({Nat.max(1n+v0, 1n+w0) == 1n+v0 : Nat}, {Nat.max(1n+v0, 1n+w0) == 1n+w0 : Nat})
      {\{Tuple: b => e => By.bool(b, b2 => @e2: K1.Data.if(b2, {t2 == v0 : Nat}, {t2 == w0 : Nat}) -> t1, e2 => (True{}, (%e2 : {1n+t2 == 1n+_ : Nat}; {==})), e2 => (False{}, (%e2 : {1n+t2 == 1n+_ : Nat}; {==})))(e); \{}} : @h2: K1.Alt({t2 == v0 : Nat}, {t2 == w0 : Nat}) -> t1}(max.one(v0, w0))

def ever.max(+x: R.Cx, +v: Nat, +w: Nat, hv: R.Ever(x, v), hw: R.Ever(x, w)) -> R.Ever(x, Nat.max(v, w)):
  {\{Tuple: b => e => By.bool(b, b2 => @e2: K1.Data.if(b2, {Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat}) -> R.Ever(x, Nat.max(v, w)), e2 => (%Equal.sym(Nat, Nat.max(v, w), v, e2) : R.Ever(x, _); hv), e2 => (%Equal.sym(Nat, Nat.max(v, w), w, e2) : R.Ever(x, _); hw))(e); \{}} : @h2: K1.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat}) -> R.Ever(x, Nat.max(v, w))}(max.one(v, w))

# Runs
# ----

# the block comes to its end
def end(-p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +e: Fl.State, h: N.End.right(e, x, n, q)) -> N.Runs(p, x, n, q, e):
  (0n, (e, ({==}, (ever.zero(x), h))))

# the program does the next instruction, in the state s
def step(+p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +s: Fl.State, +s2: Fl.State, +e: {Fl.State.step(Fs.Prog.blocks(p), s) == Fl.Step.next{s2} : Fl.Step},
  w: R.Ever(x, Fs.State.words(s)), h: N.Runs(p, x, n, q, s2)) -> N.Runs(p, x, n, q, s):
  (+j, +t, +r, v, g) = h
  +bs = Fs.Prog.blocks(p)
  +t1 = Fl.State.step(bs, s)
  +b = Equal.sym(Fl.Step, t1, Fl.Step.next{s2}, e)
  (1n+j, (t, ((%b : {Fl.State.run(j, bs, _) == Fl.Step.next{t} : Fl.Step}; r : {Fl.State.run(j, bs, t1) == Fl.Step.next{t} : Fl.Step}),
    (ever.max(x, Fs.State.words(s), Fs.Run.words(j, bs, t1), w, (%b : R.Ever(x, Fs.Run.words(j, bs, _)); v : R.Ever(x, Fs.Run.words(j, bs, t1)))), g))))

# Fewer words, more steps
# -----------------------

# at most as many words were held too
def held.le(-x: R.Cx, -n: Nat, +c: Nat, +v: Nat, +w: Nat, l: T.Le(v, w), h: R.Held(x, n, c, w)) -> R.Held(x, n, c, v):
  (first, (+u, (a, b))) = h
  (first, (u, (a, K1.le.trans(v, w, Nat.add(c, u), l, b))))

def ever.le(-x: R.Cx, +v: Nat, +w: Nat, l: T.Le(v, w), h: R.Ever(x, w)) -> R.Ever(x, v):
  (n, g) = h
  (n, held.le(x, n, 8n, v, w, l, g))

# with some words more on both sides
def held.more(-x: R.Cx, -n: Nat, +c: Nat, +d: Nat, +w: Nat, l: T.Le(c, d), h: R.Held(x, n, c, w)) -> R.Held(x, n, d, w):
  (first, (+u, (a, b))) = h
  (first, (u, (a, K1.le.trans(w, Nat.add(c, u), Nat.add(d, u), b, L.le.sum(c, d, u, u, l, K1.le.refl(u))))))

def held.ever(-x: R.Cx, +n: Nat, +c: Nat, +w: Nat, l: T.Le(c, 8n), h: R.Held(x, n, c, w)) -> R.Ever(x, w):
  (n, held.more(x, n, c, 8n, w, l, h))

# Several instructions
# --------------------

def next.of(s: Fl.Step, d: Fl.State) -> Fl.State:
  match s:
    case Fl.Step.next{t}:
      t
    case _:
      d

def next.inj(+s: Fl.State, +t: Fl.State, e: {Fl.Step.next{s} == Fl.Step.next{t} : Fl.Step}) -> {s == t : Fl.State}:
  %e : {next.of(Fl.Step.next{s}, s) == next.of(_, s) : Fl.State}
  {==}

def is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

# a step that is an end stays so
def run.stays(j: Nat, -bs: List<&2, Fl.Block>, r: Fl.Step, +h: K1.No(is_next(r))) -> K1.No(is_next(Fl.State.run(j, bs, r))):
  match j r:
    case _ Fl.Step.next{_}:
      K1.ft(K1.No(is_next(Fl.State.run(j, bs, r))), h)
    case 0n Fl.Step.done{_}:
      {==}
    case _ Fl.Step.stuck{}:
      {==}
    case _ Fl.Step.wrong{}:
      {==}
    case 1n+_ Fl.Step.done{_}:
      {==}
def no.next(-G: Type, +j: Nat, +bs: List<&2, Fl.Block>, +r: Fl.Step, +h: K1.No(is_next(r)), -s: Fl.State, +e: {Fl.State.run(j, bs, r) == Fl.Step.next{s} : Fl.Step}) -> G:
  K1.ft(G, (%e : K1.No(is_next(_)); run.stays(j, bs, r, h)))
