# Drive: how the run of a block is put together, one instruction after the other
# ==============================================================================

import Base
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N

# Words
# -----

# no words are few
def ever.zero(+x: R.Cx) -> R.Ever(x, 0n):
  (0n, (True{}, (R.Cx.words(x), ({==}, {==}))))

def max.one.s(b: Bool, +v: Nat, +w: Nat, e: R.Data.if(b, {Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> N.Alt({Nat.max(1n+v, 1n+w) == 1n+v : Nat}, {Nat.max(1n+v, 1n+w) == 1n+w : Nat}):
  match b:
    case True{}:
      (True{}, Equal.cong(Nat, Nat, n => 1n+n, Nat.max(v, w), v, e))
    case False{}:
      (False{}, Equal.cong(Nat, Nat, n => 1n+n, Nat.max(v, w), w, e))

def max.one.of(+v: Nat, +w: Nat, h: N.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> N.Alt({Nat.max(1n+v, 1n+w) == 1n+v : Nat}, {Nat.max(1n+v, 1n+w) == 1n+w : Nat}):
  (b, e) = h
  max.one.s(b, v, w, e)

# the larger number is one of the two
def max.one(v: Nat, w: Nat) -> N.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat}):
  match v w:
    case 0n w0:
      (False{}, {==})
    case 1n+v0 0n:
      (True{}, {==})
    case 1n+(+v0) 1n+(+w0):
      max.one.of(v0, w0, max.one(v0, w0))

def ever.max.if(b: Bool, +x: R.Cx, +v: Nat, +w: Nat, hv: R.Ever(x, v), hw: R.Ever(x, w), e: R.Data.if(b, {Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> R.Ever(x, Nat.max(v, w)):
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.max(v, w), v, e) : R.Ever(x, _)
      hv
    case False{}:
      %Equal.sym(Nat, Nat.max(v, w), w, e) : R.Ever(x, _)
      hw

def ever.max.of(+x: R.Cx, +v: Nat, +w: Nat, hv: R.Ever(x, v), hw: R.Ever(x, w), h: N.Alt({Nat.max(v, w) == v : Nat}, {Nat.max(v, w) == w : Nat})) -> R.Ever(x, Nat.max(v, w)):
  (b, e) = h
  ever.max.if(b, x, v, w, hv, hw, e)

def ever.max(+x: R.Cx, +v: Nat, +w: Nat, hv: R.Ever(x, v), hw: R.Ever(x, w)) -> R.Ever(x, Nat.max(v, w)):
  ever.max.of(x, v, w, hv, hw, max.one(v, w))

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
  +b = Equal.sym(Fl.Step, Fl.State.step(bs, s), Fl.Step.next{s2}, e)
  (1n+j, (t, ((%b : {Fl.State.run(j, bs, _) == Fl.Step.next{t} : Fl.Step}; r : {Fl.State.run(j, bs, Fl.State.step(bs, s)) == Fl.Step.next{t} : Fl.Step}),
    (ever.max(x, Fs.State.words(s), Fs.Run.words(j, bs, Fl.State.step(bs, s)), w, (%b : R.Ever(x, Fs.Run.words(j, bs, _)); v : R.Ever(x, Fs.Run.words(j, bs, Fl.State.step(bs, s))))), g))))

# Fewer words, more steps
# -----------------------

def lt.le(m: Nat, n: Nat, k: Nat, h: R.True(Nat.is_lt(m, n)), g: R.True(Nat.is_le(n, k))) -> R.True(Nat.is_lt(m, k)):
  match m n k:
    case +m0 0n _:
      K.lt.zero(R.True(Nat.is_lt(m0, k)), m0, h)
    case +m0 1n+_ 0n:
      K.ff(R.True(Nat.is_lt(m0, 0n)), g)
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+m0 1n+n0 1n+k0:
      lt.le(m0, n0, k0, h, g)

# at most as many words were held too
def held.le(-x: R.Cx, -n: Nat, +c: Nat, +v: Nat, +w: Nat, l: T.Le(v, w), h: R.Held(x, n, c, w)) -> R.Held(x, n, c, v):
  (first, (+u, (a, b))) = h
  (first, (u, (a, T.le.trans(v, w, Nat.add(c, u), l, b))))

def ever.le(-x: R.Cx, +v: Nat, +w: Nat, l: T.Le(v, w), h: R.Ever(x, w)) -> R.Ever(x, v):
  (n, g) = h
  (n, held.le(x, n, 8n, v, w, l, g))

# with some words more on both sides
def held.more(-x: R.Cx, -n: Nat, +c: Nat, +d: Nat, +w: Nat, l: T.Le(c, d), h: R.Held(x, n, c, w)) -> R.Held(x, n, d, w):
  (first, (+u, (a, b))) = h
  (first, (u, (a, T.le.trans(w, Nat.add(c, u), Nat.add(d, u), b, T.le.add(c, d, u, u, l, T.le.refl(u))))))

def held.at.later(first: Bool, -x: R.Cx, +n: Nat, +m: Nat, -u: Nat, l: T.Le(n, m), h: R.Held.at(first, x, n, u)) -> R.Held.at(first, x, m, u):
  match first:
    case True{}:
      h
    case False{}:
      (+j, (t, (a, r))) = h
      (j, (t, (lt.le(j, n, m, a, l), r)))

# what was held before a step was held before a later one
def held.later(-x: R.Cx, +n: Nat, +m: Nat, -c: Nat, -w: Nat, l: T.Le(n, m), h: R.Held(x, n, c, w)) -> R.Held(x, m, c, w):
  (+first, (u, (a, b))) = h
  (first, (u, (held.at.later(first, x, n, m, u, l, a), b)))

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
  Equal.cong(Fl.Step, Fl.State, r => next.of(r, s), Fl.Step.next{s}, Fl.Step.next{t}, e)

def max.l(+v: Nat, +w: Nat) -> T.Le(v, Nat.max(v, w)):
  match v w:
    case 0n +w0:
      T.le.zero(w0)
    case 1n+(+v0) 0n:
      T.le.refl(v0)
    case 1n+v0 1n+w0:
      max.l(v0, w0)

def max.r(+v: Nat, +w: Nat) -> T.Le(w, Nat.max(v, w)):
  match v w:
    case 0n +w0:
      T.le.refl(w0)
    case 1n+_ 0n:
      {==}
    case 1n+v0 1n+w0:
      max.r(v0, w0)

def is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

# a step that is an end stays so
def run.stays(j: Nat, -bs: List<&2, Fl.Block>, r: Fl.Step, +h: {is_next(r) == False{} : Bool}) -> {is_next(Fl.State.run(j, bs, r)) == False{} : Bool}:
  match j r:
    case _ Fl.Step.next{s}:
      K.ft({is_next(Fl.State.run(j, bs, Fl.Step.next{s})) == False{} : Bool}, h)
    case 0n Fl.Step.done{_}:
      {==}
    case 0n Fl.Step.stuck{}:
      {==}
    case 0n Fl.Step.wrong{}:
      {==}
    case 1n+_ Fl.Step.done{_}:
      {==}
    case 1n+_ Fl.Step.stuck{}:
      {==}
    case 1n+_ Fl.Step.wrong{}:
      {==}

def no.next(-G: Type, +j: Nat, +bs: List<&2, Fl.Block>, +r: Fl.Step, +h: {is_next(r) == False{} : Bool}, -s: Fl.State, +e: {Fl.State.run(j, bs, r) == Fl.Step.next{s} : Fl.Step}) -> G:
  K.ft(G, (%e : {is_next(_) == False{} : Bool}; run.stays(j, bs, r, h)))

# the run goes on from the step r, if that is no end
def Goes(r: Fl.Step, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat) -> Data:
  match r:
    case Fl.Step.next{s}:
      N.Runs(p, x, n, q, s)
    case _:
      Unit

def after.step(r: Fl.Step, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +s: Fl.State, -s2: Fl.State, +i: Nat, +e0: {Fl.State.step(Fs.Prog.blocks(p), s) == r : Fl.Step},
  +e: {Fl.State.run(i, Fs.Prog.blocks(p), r) == Fl.Step.next{s2} : Fl.Step}, w: R.Ever(x, Fs.State.words(s)), g: Goes(r, p, x, n, q)) -> N.Runs(p, x, n, q, s):
  match r:
    case Fl.Step.next{+s1}:
      step(p, x, n, q, s, s1, e0, w, g)
    case Fl.Step.done{+v}:
      no.next(N.Runs(p, x, n, q, s), i, Fs.Prog.blocks(p), Fl.Step.done{v}, {==}, s2, e)
    case Fl.Step.stuck{}:
      no.next(N.Runs(p, x, n, q, s), i, Fs.Prog.blocks(p), Fl.Step.stuck{}, {==}, s2, e)
    case Fl.Step.wrong{}:
      no.next(N.Runs(p, x, n, q, s), i, Fs.Prog.blocks(p), Fl.Step.wrong{}, {==}, s2, e)

def after.go(j: Nat, r: Fl.Step, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +s2: Fl.State, +e: {Fl.State.run(j, Fs.Prog.blocks(p), r) == Fl.Step.next{s2} : Fl.Step},
  +w: R.Ever(x, Fs.Run.words(j, Fs.Prog.blocks(p), r)), h: N.Runs(p, x, n, q, s2)) -> Goes(r, p, x, n, q):
  match j r:
    case 0n Fl.Step.next{+s}:
      %Equal.sym(Fl.State, s, s2, next.inj(s, s2, e)) : N.Runs(p, x, n, q, _)
      h
    case 1n+(+i) Fl.Step.next{+s}:
      +bs = Fs.Prog.blocks(p)
      +a = Fs.State.words(s)
      +b = Fs.Run.words(i, bs, Fl.State.step(bs, s))
      after.step(Fl.State.step(bs, s), p, x, n, q, s, s2, i, {==}, e, ever.le(x, a, Nat.max(a, b), max.l(a, b), w),
        after.go(i, Fl.State.step(bs, s), p, x, n, q, s2, e, ever.le(x, b, Nat.max(a, b), max.r(a, b), w), h))
    case _ Fl.Step.done{_}:
      Unit{}
    case _ Fl.Step.stuck{}:
      Unit{}
    case _ Fl.Step.wrong{}:
      Unit{}

# the program does j instructions, from the state s to the state s2
def after(+j: Nat, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +s: Fl.State, +s2: Fl.State, +e: {Fl.State.run(j, Fs.Prog.blocks(p), Fl.Step.next{s}) == Fl.Step.next{s2} : Fl.Step},
  +w: R.Ever(x, Fs.Run.words(j, Fs.Prog.blocks(p), Fl.Step.next{s})), h: N.Runs(p, x, n, q, s2)) -> N.Runs(p, x, n, q, s):
  after.go(j, Fl.Step.next{s}, p, x, n, q, s2, e, w, h)
