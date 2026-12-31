# How many steps a call beside takes
# ==================================
#
# FACT other: a call beside takes the same number of steps whatever stands in its holes, and whatever frames wait below. So a lane that runs it with holes takes as many as the program does later with the values.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../calls.bend as Nc
import ./acts.bend as Ac
import ./alike.bend as A
import ./below.bend as Bl
import ./calls.bend as Cc
import ./ends_above.bend as Ea
import ./left.bend as L
import ./one.bend as On

# A run in the middle
# -------------------

# j steps and then one more
def run.succ(j: Nat, +bs: L.Bs(), s: Fl.Step, +t: Fl.State, h: {Fl.State.run(j, bs, s) == Fl.Step.next{t} : Fl.Step}) -> {Fl.State.run(1n+j, bs, s) == Fl.State.step(bs, t) : Fl.Step}:
  match j s:
    case 0n Fl.Step.next{+u}:
      Equal.cong(Fl.State, Fl.Step, z => Fl.State.step(bs, z), u, t, L.next.of(u, t, h))
    case 1n+(+i) Fl.Step.next{+u}:
      run.succ(i, bs, Fl.State.step(bs, u), t, h)
    case 0n Fl.Step.done{+v}:
      Bl.not.next({Fl.State.run(1n, bs, Fl.Step.done{v}) == Fl.State.step(bs, t) : Fl.Step}, Fl.Step.done{v}, t, {==}, h)
    case 0n Fl.Step.stuck{}:
      Bl.not.next({Fl.State.run(1n, bs, Fl.Step.stuck{}) == Fl.State.step(bs, t) : Fl.Step}, Fl.Step.stuck{}, t, {==}, h)
    case 0n Fl.Step.wrong{}:
      Bl.not.next({Fl.State.run(1n, bs, Fl.Step.wrong{}) == Fl.State.step(bs, t) : Fl.Step}, Fl.Step.wrong{}, t, {==}, h)
    case 1n+(+i) Fl.Step.done{+v}:
      Bl.not.next({Fl.State.run(2n+i, bs, Fl.Step.done{v}) == Fl.State.step(bs, t) : Fl.Step}, Fl.Step.done{v}, t, {==}, h)
    case 1n+(+i) Fl.Step.stuck{}:
      Bl.not.next({Fl.State.run(2n+i, bs, Fl.Step.stuck{}) == Fl.State.step(bs, t) : Fl.Step}, Fl.Step.stuck{}, t, {==}, h)
    case 1n+(+i) Fl.Step.wrong{}:
      Bl.not.next({Fl.State.run(2n+i, bs, Fl.Step.wrong{}) == Fl.State.step(bs, t) : Fl.Step}, Fl.Step.wrong{}, t, {==}, h)

# after j of j + i steps
def at(j: Nat, +i: Nat, +bs: L.Bs(), +gs: L.Fs(), s: Fl.Step, h: L.Left(bs, gs, s, Nat.add(j, i))) -> L.Left(bs, gs, Fl.State.run(j, bs, s), i):
  match j s:
    case 0n +s0:
      h
    case 1n+(+p) Fl.Step.next{+t}:
      (_, l) = h
      at(p, i, bs, gs, Fl.State.step(bs, t), l)
    case 1n+(+p) Fl.Step.done{+v}:
      K.ff(L.Left(bs, gs, Fl.Step.done{v}, i), h)
    case 1n+(+p) Fl.Step.stuck{}:
      K.ff(L.Left(bs, gs, Fl.Step.stuck{}, i), h)
    case 1n+(+p) Fl.Step.wrong{}:
      K.ff(L.Left(bs, gs, Fl.Step.wrong{}, i), h)

# Two runs
# --------

# after j steps, with i left, as Left says of its first step
def Here(+bs: L.Bs(), +gs: L.Fs(), +s: Fl.Step, i: Nat) -> Data:
  match i:
    case 0n:
      Sigma<&2, &2, Fl.Val, y => {s == Fl.Step.ret(bs, y, gs) : Fl.Step}>
    case 1n+_:
      Sigma<&2, &2, Fl.State, t => K.P2({s == Fl.Step.next{t} : Fl.Step}, L.Up(t, gs))>

def eq.of(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, p, q, eq.of(p, q, h))
    case 0n 1n+(+q):
      K.ff({0n == 1n+q : Nat}, h)
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, h)

def Pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def up.left(-i: Nat, -p: Nat, -q: Nat, h: K.P2({i == 0n : Nat}, {q == p : Nat})) -> K.P2({i == 0n : Nat}, {1n+q == 1n+p : Nat}):
  (a, b) = h
  (a, Equal.cong(Nat, Nat, z => 1n+z, q, p, b))

# m <= j and j + i is m
def none.left(j: Nat, +i: Nat, m: Nat, l: L.Le(m, j), e: {Nat.add(j, i) == m : Nat}) -> K.P2({i == 0n : Nat}, {m == j : Nat}):
  match j m:
    case 0n 0n:
      (e, {==})
    case 0n 1n+(+q):
      K.ff(K.P2({i == 0n : Nat}, {1n+q == 0n : Nat}), l)
    case 1n+(+p) 1n+(+q):
      up.left(i, p, q, none.left(p, i, q, l, Equal.cong(Nat, Nat, z => Pred(z), 1n+Nat.add(p, i), 1n+q, e)))
    case 1n+(+p) 0n:
      K.ft(K.P2({i == 0n : Nat}, {0n == 1n+p : Nat}), Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 1n+Nat.add(p, i), 0n, e))

# the real run is a state above its frames
def real.no(-G: Type, i: Nat, +bs: L.Bs(), +gs: L.Fs(), +s: Fl.Step, +t: Fl.State, +b: L.Starts(bs, gs), e: {s == Fl.Step.next{t} : Fl.Step}, u: L.Up(t, gs), h: L.Left(bs, gs, s, i), more: {Nat.is_eq(i, 0n) == True{} : Bool}) -> G:
  match i:
    case 0n:
      (+y, f) = h
      L.not.given(G, bs, y, gs, gs, t, b, K.le.refl(L.Len(gs)), u, (%e : {_ == Fl.Step.ret(bs, y, gs) : Fl.Step}; f))
    case 1n+_:
      K.ff(G, more)

# the real run gave a value after m of its steps, and d are left: then d is 0
def given.zero(d: Nat, +bs: L.Bs(), +gs: L.Fs(), +s: Fl.Step, +y: Fl.Val, +b: L.Starts(bs, gs), +e: {s == Fl.Step.ret(bs, y, gs) : Fl.Step}, h: L.Left(bs, gs, s, d)) -> {d == 0n : Nat}:
  match d s:
    case 0n _:
      {==}
    case 1n+(+p) Fl.Step.next{+t}:
      (u, _) = h
      L.not.given({1n+p == 0n : Nat}, bs, y, gs, gs, t, b, K.le.refl(L.Len(gs)), u, e)
    case 1n+(+p) Fl.Step.done{_}:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) Fl.Step.stuck{}:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) Fl.Step.wrong{}:
      K.ff({1n+p == 0n : Nat}, h)

# d: the steps of the real run after the first m
def Rest(+k: Nat, +m: Nat, +bs: L.Bs(), +gs: L.Fs(), +s: Fl.Step) -> Data:
  Sigma<&2, &2, Nat, d => K.P2({k == Nat.add(m, d) : Nat}, L.Left(bs, gs, Fl.State.run(m, bs, s), d))>

def rest.of(+k: Nat, +m: Nat, +bs: L.Bs(), +gs: L.Fs(), +s: Fl.Step, +l: L.Le(m, k), h: L.Left(bs, gs, s, k)) -> Rest(k, m, bs, gs, s):
  +e = K.le.sub(m, k, l)
  (Nat.sub(k, m), (Equal.sym(Nat, Nat.add(m, Nat.sub(k, m)), k, e), at(m, Nat.sub(k, m), bs, gs, s, (%Equal.sym(Nat, Nat.add(m, Nat.sub(k, m)), k, e) : L.Left(bs, gs, s, _); h))))

# the stage more
def Holds.more(+gs: L.Fs(), +s: Fl.Step) -> Data:
  Sigma<&2, &2, Fl.Code, c => Sigma<&2, &2, Fl.Val, e => Sigma<&2, &2, L.Fs(), js => {s == Fl.Step.next{Fl.State{c, e, L.On(js, gs)}} : Fl.Step}>>>

def more.of(+gs: L.Fs(), +s: Fl.Step, h: Sigma<Fl.Code, c => Sigma<Fl.Val, e => Sigma<L.Fs(), js => {s == Fl.Step.next{Fl.State{c, e, List.append(&2, Fl.Frame, js, gs)}} : Fl.Step}>>>) -> Holds.more(gs, s):
  (+c, (+e, (+js, q))) = h
  (c, (e, (js, q)))

def more.here(i: Nat, +bs: L.Bs(), +g: Fl.Frame, +fs: L.Fs(), +s: Fl.Step, +g2: Fl.Frame, +fs2: L.Fs(), +t: Fl.Step, +b: L.Starts(bs, Con{g, fs}), +hs: Holds.more(Con{g, fs}, s), +ht: Holds.more(Con{g2, fs2}, t), h: L.Left(bs, Con{g, fs}, s, i)) -> Here(bs, Con{g2, fs2}, t, i):
  match i:
    case 0n:
      (+c, (+e, (+js, q))) = hs
      real.no(Here(bs, Con{g2, fs2}, t, 0n), 0n, bs, Con{g, fs}, s, Fl.State{c, e, L.On(js, Con{g, fs})}, b, q, (js, {==}), h, {==})
    case 1n+_:
      (+c, (+e, (+js, q))) = ht
      (Fl.State{c, e, L.On(js, Con{g2, fs2})}, (q, (js, {==})))

def back.zero(+i: Nat, +j: Nat, +m: Nat, +bs: L.Bs(), +g2: Fl.Frame, +fs2: L.Fs(), +t: Fl.Step, +y: Fl.Val, ht: {Fl.State.run(m, bs, t) == Fl.Step.ret(bs, y, Con{g2, fs2}) : Fl.Step}, z: K.P2({i == 0n : Nat}, {m == j : Nat})) -> Here(bs, Con{g2, fs2}, Fl.State.run(j, bs, t), i):
  (ei, ej) = z
  %Equal.sym(Nat, i, 0n, ei) : Here(bs, Con{g2, fs2}, Fl.State.run(j, bs, t), _)
  (y, (%ej : {Fl.State.run(_, bs, t) == Fl.Step.ret(bs, y, Con{g2, fs2}) : Fl.Step}; ht))

def ended.no(-G: Type, +z: Fl.Step, n: {L.Is.next(z) == False{} : Bool}, +bs: L.Bs(), +gs: L.Fs(), +k: Nat, +m: Nat, +s: Fl.Step, +b: L.Starts(bs, gs), e: {Fl.State.run(m, bs, s) == z : Fl.Step}, r: Rest(k, m, bs, gs, s)) -> G:
  (+d, (_, h)) = r
  L.other.left(G, d, z, bs, gs, n, b, (%e : L.Left(bs, gs, _, d); h))

def back.here(+i: Nat, +j: Nat, +m: Nat, +bs: L.Bs(), +g: Fl.Frame, +fs: L.Fs(), +s: Fl.Step, +g2: Fl.Frame, +fs2: L.Fs(), +t: Fl.Step, +y: Fl.Val, +b: L.Starts(bs, Con{g, fs}), +l: L.Le(m, j), hs: {Fl.State.run(m, bs, s) == Fl.Step.ret(bs, y, Con{g, fs}) : Fl.Step},
  +ht: {Fl.State.run(m, bs, t) == Fl.Step.ret(bs, y, Con{g2, fs2}) : Fl.Step}, r: Rest(Nat.add(j, i), m, bs, Con{g, fs}, s)) -> Here(bs, Con{g2, fs2}, Fl.State.run(j, bs, t), i):
  (+d, (+e, h)) = r
  back.zero(i, j, m, bs, g2, fs2, t, y, ht, none.left(j, i, m, l, Equal.trans(Nat, Nat.add(j, i), Nat.add(m, d), m, e, (%Equal.sym(Nat, d, 0n, given.zero(d, bs, Con{g, fs}, Fl.State.run(m, bs, s), y, b, hs, h)) : {Nat.add(m, _) == m : Nat}; K.add.zero(m)))))

def stage.here(st: Nc.Stage, +m: Nat, +j: Nat, +i: Nat, +bs: L.Bs(), +g: Fl.Frame, +fs: L.Fs(), +s: Fl.Step, +g2: Fl.Frame, +fs2: L.Fs(), +t: Fl.Step, +b: L.Starts(bs, Con{g, fs}), a: A.T(Nc.Stage.is_after(st, m, j)),
  hs: Nc.Stage.holds(st, bs, Con{g, fs}, Fl.State.run(m, bs, s)), ht: Nc.Stage.holds(st, bs, Con{g2, fs2}, Fl.State.run(m, bs, t)), +h: L.Left(bs, Con{g, fs}, s, Nat.add(j, i))) -> Here(bs, Con{g2, fs2}, Fl.State.run(j, bs, t), i):
  match st:
    case Nc.Stage.more{}:
      +e = eq.of(m, j, a)
      more.here(i, bs, g, fs, Fl.State.run(j, bs, s), g2, fs2, Fl.State.run(j, bs, t), b, (%e : Holds.more(Con{g, fs}, Fl.State.run(_, bs, s)); more.of(Con{g, fs}, Fl.State.run(m, bs, s), hs)), (%e : Holds.more(Con{g2, fs2}, Fl.State.run(_, bs, t)); more.of(Con{g2, fs2}, Fl.State.run(m, bs, t), ht)),
        at(j, i, bs, Con{g, fs}, s, h))
    case Nc.Stage.back{+y}:
      +l = {a : L.Le(m, j)}
      back.here(i, j, m, bs, g, fs, s, g2, fs2, t, y, b, l, hs, ht, rest.of(Nat.add(j, i), m, bs, Con{g, fs}, s, K.le.trans(m, j, Nat.add(j, i), l, K.le.add(j, i)), h))
    case Nc.Stage.stuck{}:
      ended.no(Here(bs, Con{g2, fs2}, Fl.State.run(j, bs, t), i), Fl.Step.stuck{}, {==}, bs, Con{g, fs}, Nat.add(j, i), m, s, b, hs, rest.of(Nat.add(j, i), m, bs, Con{g, fs}, s, K.le.trans(m, j, Nat.add(j, i), a, K.le.add(j, i)), h))
    case Nc.Stage.wrong{}:
      ended.no(Here(bs, Con{g2, fs2}, Fl.State.run(j, bs, t), i), Fl.Step.wrong{}, {==}, bs, Con{g, fs}, Nat.add(j, i), m, s, b, hs, rest.of(Nat.add(j, i), m, bs, Con{g, fs}, s, K.le.trans(m, j, Nat.add(j, i), a, K.le.add(j, i)), h))

# The call
# --------

def Start(c: Fl.Code, e: Fl.Val, fs: L.Fs()) -> Fl.Step:
  Fl.Step.next{Fl.State{c, e, fs}}

# after j steps of the call c with the values u, when with the values e it has i left then. e0: the values as they were found
def here(+j: Nat, +i: Nat, +bs: L.Bs(), +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +e: Fl.Val, +u: Fl.Val, +se: A.Same(hs, e0, e), +su: A.Same(hs, e0, u), +g: Fl.Frame, +fs: L.Fs(), +g2: Fl.Frame, +fs2: L.Fs(), +b: L.Starts(bs, Con{g, fs}),
  +h: L.Left(bs, Con{g, fs}, Start(c, e, Con{g, fs}), Nat.add(j, i))) -> Here(bs, Con{g2, fs2}, Fl.State.run(j, bs, Start(c, u, Con{g2, fs2})), i):
  stage.here(Cc.stage.of(bs, j, c, e0, hs, Nil{}, On.one(bs, j, c, e0, hs, Nil{}, q)), Cc.stage.steps(bs, j, c, e0, hs, Nil{}, On.one(bs, j, c, e0, hs, Nil{}, q)), j, i, bs, g, fs, Start(c, e, Con{g, fs}), g2, fs2, Start(c, u, Con{g2, fs2}), b,
    Cc.stage.after(bs, j, c, e0, hs, Nil{}, On.one(bs, j, c, e0, hs, Nil{}, q)), Cc.stage.at(bs, j, c, e0, hs, Nil{}, On.one(bs, j, c, e0, hs, Nil{}, q), e, se, g, fs), Cc.stage.at(bs, j, c, e0, hs, Nil{}, On.one(bs, j, c, e0, hs, Nil{}, q), u, su, g2, fs2), h)

def left.next(+p: Nat, +j: Nat, +bs: L.Bs(), +gs: L.Fs(), +s: Fl.Step, h: Here(bs, gs, Fl.State.run(j, bs, s), 1n+p), l: L.Left(bs, gs, Fl.State.run(1n+j, bs, s), p)) -> L.Left(bs, gs, Fl.State.run(j, bs, s), 1n+p):
  (+t, (+e, u)) = h
  %Equal.sym(Fl.Step, Fl.State.run(j, bs, s), Fl.Step.next{t}, e) : L.Left(bs, gs, _, 1n+p)
  (u, (%run.succ(j, bs, s, t, e) : L.Left(bs, gs, _, p); l))

def left.from(i: Nat, +j: Nat, +bs: L.Bs(), +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +e: Fl.Val, +u: Fl.Val, +se: A.Same(hs, e0, e), +su: A.Same(hs, e0, u), +g: Fl.Frame, +fs: L.Fs(), +g2: Fl.Frame, +fs2: L.Fs(), +b: L.Starts(bs, Con{g, fs}),
  +h: L.Left(bs, Con{g, fs}, Start(c, e, Con{g, fs}), Nat.add(j, i))) -> L.Left(bs, Con{g2, fs2}, Fl.State.run(j, bs, Start(c, u, Con{g2, fs2})), i):
  match i:
    case 0n:
      here(j, 0n, bs, c, e0, hs, q, e, u, se, su, g, fs, g2, fs2, b, h)
    case 1n+(+p):
      left.next(p, j, bs, Con{g2, fs2}, Start(c, u, Con{g2, fs2}), here(j, 1n+p, bs, c, e0, hs, q, e, u, se, su, g, fs, g2, fs2, b, h),
        left.from(p, 1n+j, bs, c, e0, hs, q, e, u, se, su, g, fs, g2, fs2, b, (%K.add.succ(j, p) : L.Left(bs, Con{g, fs}, Start(c, e, Con{g, fs}), _); h)))

# FACT: the call c with the values e takes k steps on the frames g, fs. So it does with the values u, which may be others in the holes hs, on any frames
def other(+k: Nat, +bs: L.Bs(), +c: Fl.Code, +e0: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +e: Fl.Val, +u: Fl.Val, +se: A.Same(hs, e0, e), +su: A.Same(hs, e0, u), +g: Fl.Frame, +fs: L.Fs(), +g2: Fl.Frame, +fs2: L.Fs(), +b: L.Starts(bs, Con{g, fs}),
  +h: L.Left(bs, Con{g, fs}, Start(c, e, Con{g, fs}), k)) -> L.Left(bs, Con{g2, fs2}, Start(c, u, Con{g2, fs2}), k):
  left.from(k, 0n, bs, c, e0, hs, q, e, u, se, su, g, fs, g2, fs2, b, h)
