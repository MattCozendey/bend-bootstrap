# A run that ends takes the frames below it in time
# =================================================
#
# FACT above: a run that ends with a value, and starts above the frame f, gives a value to f after some steps, and fewer steps are left then. So each call that a run which ends makes has an end too, and it takes fewer steps
# than the run has left.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ./over_run.bend as Ov

def Fs() -> Data:
  Ov.Fs()

# the frames of a state
def Fr(s: Fl.State) -> Fs():
  match s:
    case Fl.State{_, _, js}:
      js

# a run of n steps from s: so many (1 + k) until y goes to the frames gs, and r until the end
def Parts(+n: Nat, +bs: Ov.Bs(), +s: Fl.Step, +gs: Fs(), +v: Fl.Val, +k: Nat, +r: Nat, +y: Fl.Val) -> Data:
  K.P2({n == 1n+Nat.add(k, r) : Nat}, K.P2({Fl.State.run(1n+k, bs, s) == Fl.Step.ret(bs, y, gs) : Fl.Step}, {Fl.State.run(r, bs, Fl.Step.ret(bs, y, gs)) == Fl.Step.done{v} : Fl.Step}))

def Gives(+n: Nat, +bs: Ov.Bs(), +s: Fl.Step, +gs: Fs(), +v: Fl.Val) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Nat, r => Sigma<&2, &2, Fl.Val, y => Parts(n, bs, s, gs, v, k, r, y)>>>

def is_done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case _:
      False{}

def run.stuck(m: Nat, +bs: Ov.Bs()) -> {is_done(Fl.State.run(m, bs, Fl.Step.stuck{})) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run.wrong(m: Nat, +bs: Ov.Bs()) -> {is_done(Fl.State.run(m, bs, Fl.Step.wrong{})) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def not.done(-G: Type, -s: Fl.Step, -v: Fl.Val, e: {is_done(s) == False{} : Bool}, h: {s == Fl.Step.done{v} : Fl.Step}) -> G:
  K.ft(G, (%h : {is_done(_) == False{} : Bool}; e))

# the first step goes to t
def later(+m: Nat, +bs: Ov.Bs(), +s: Fl.State, +t: Fl.Step, +gs: Fs(), +v: Fl.Val, +e: {Fl.State.step(bs, s) == t : Fl.Step}, h: Gives(m, bs, t, gs, v)) -> Gives(1n+m, bs, Fl.Step.next{s}, gs, v):
  (+k, (+r, (+y, (n, (a, b))))) = h
  (1n+k, (r, (y, (Equal.cong(Nat, Nat, z => 1n+z, m, 1n+Nat.add(k, r), n), ((%Equal.sym(Fl.Step, Fl.State.step(bs, s), t, e) : {Fl.State.run(1n+k, bs, _) == Fl.Step.ret(bs, y, gs) : Fl.Step}; a), b)))))

# the frames of all states below n
def Below(+n: Nat, +bs: Ov.Bs(), +gs: Fs(), +v: Fl.Val) -> Type:
  @+s: Fl.State -> @+top: Fs() -> {Fr(s) == Ov.On(top, gs) : Fs()} -> {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.done{v} : Fl.Step} -> Gives(n, bs, Fl.Step.next{s}, gs, v)

def above.step(t: Fl.Step, +m: Nat, +bs: Ov.Bs(), +s: Fl.State, +gs: Fs(), +v: Fl.Val, +e: {Fl.State.step(bs, s) == t : Fl.Step}, a: Ov.Above(t, gs), h: {Fl.State.run(m, bs, t) == Fl.Step.done{v} : Fl.Step}, ih: Below(m, bs, gs, v)) -> Gives(1n+m, bs, Fl.Step.next{s}, gs, v):
  match t:
    case Fl.Step.next{Fl.State{+c, +env, +js}}:
      (+top, o) = a
      later(m, bs, s, Fl.Step.next{Fl.State{c, env, js}}, gs, v, e, ih(Fl.State{c, env, js})(top)(o)(h))
    case Fl.Step.done{+u}:
      Empty.absurd(Gives(1n+m, bs, Fl.Step.next{s}, gs, v), a)
    case Fl.Step.stuck{}:
      not.done(Gives(1n+m, bs, Fl.Step.next{s}, gs, v), Fl.State.run(m, bs, Fl.Step.stuck{}), v, run.stuck(m, bs), h)
    case Fl.Step.wrong{}:
      not.done(Gives(1n+m, bs, Fl.Step.next{s}, gs, v), Fl.State.run(m, bs, Fl.Step.wrong{}), v, run.wrong(m, bs), h)

def above.if(b: Bool, +z: Bool, +m: Nat, +bs: Ov.Bs(), +s: Fl.State, +gs: Fs(), +v: Fl.Val, a: Ov.If(b, K.P2({z == True{} : Bool}, Ov.Gets(bs, Fl.State.step(bs, s), gs)), Ov.Above(Fl.State.step(bs, s), gs)),
  h: {Fl.State.run(m, bs, Fl.State.step(bs, s)) == Fl.Step.done{v} : Fl.Step}, ih: Below(m, bs, gs, v)) -> Gives(1n+m, bs, Fl.Step.next{s}, gs, v):
  match b:
    case True{}:
      (_, (+y, +e)) = a
      (0n, (m, (y, ({==}, (e, (%e : {Fl.State.run(m, bs, _) == Fl.Step.done{v} : Fl.Step}; h))))))
    case False{}:
      above.step(Fl.State.step(bs, s), m, bs, s, gs, v, {==}, a, h, ih)

def above.of(+z: Bool, +m: Nat, +bs: Ov.Bs(), +s: Fl.State, +gs: Fs(), +v: Fl.Val, a: Ov.Splits(bs, z, Fl.State.step(bs, s), gs), h: {Fl.State.run(m, bs, Fl.State.step(bs, s)) == Fl.Step.done{v} : Fl.Step}, ih: Below(m, bs, gs, v)) ->
  Gives(1n+m, bs, Fl.Step.next{s}, gs, v):
  (b, g) = a
  above.if(b, z, m, bs, s, gs, v, g, h, ih)

# FACT
def above(n: Nat, +bs: Ov.Bs(), +f: Fl.Frame, +fs: Fs(), +v: Fl.Val, s: Fl.State, +top: Fs(), e: {Fr(s) == Ov.On(top, Con{f, fs}) : Fs()}, h: {Fl.State.run(n, bs, Fl.Step.next{s}) == Fl.Step.done{v} : Fl.Step}) -> Gives(n, bs, Fl.Step.next{s}, Con{f, fs}, v):
  match n s:
    case 0n +s0:
      not.done(Gives(0n, bs, Fl.Step.next{s0}, Con{f, fs}, v), Fl.Step.next{s0}, v, {==}, h)
    case 1n+(+m) Fl.State{+c, +env, +js}:
      above.of(Ov.Quits(c, top), m, bs, Fl.State{c, env, js}, Con{f, fs}, v, (%Equal.sym(Fs(), js, Ov.On(top, Con{f, fs}), e) : Ov.Splits(bs, Ov.Quits(c, top), Fl.State.step(bs, Fl.State{c, env, _}), Con{f, fs}); Ov.split(c, bs, env, top, f, fs)), h,
        +s2 => +top2 => e2 => h2 => above(m, bs, f, fs, v, s2, top2, e2, h2))
