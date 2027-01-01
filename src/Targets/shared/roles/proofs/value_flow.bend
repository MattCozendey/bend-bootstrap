# The value that a helper comes to is the one of the call
# =======================================================
#
# The program of a helper has the blocks bs of the program and more blocks ms, one of them the hook, which is stuck. A
# helper runs the call b over a frame of the hook. b is not wrong while some frames f and fs of the program wait for it
# (Safe). Then the run of the helper is not wrong (hook.fine), and when it comes to the hook with y, b gives y (hook.gives).
#
# T is a frame of the runtime that is stuck at once with any value. It is there in both programs, so it compares them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/one.bend as On
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../cut.bend as Cu
import ./more_run.bend as M

def Eq(+s: Fl.Step, +t: Fl.Step) -> Data:
  {s == t : Fl.Step}

# a run that is not wrong is no other run
def Fine(+s: Fl.Step) -> Data:
  M.F(M.Step.is_wrong(s))

def fine.of(s: Fl.Step, h: {s == Fl.Step.wrong{} : Fl.Step} -> Empty) -> Fine(s):
  match s:
    case Fl.Step.wrong{}:
      Empty.absurd(Fine(Fl.Step.wrong{}), h({==}))
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}

def fine.to(-s: Fl.Step, -t: Fl.Step, e: Eq(s, t), h: Fine(t)) -> Fine(s):
  %Equal.sym(Fl.Step, s, t, e) : Fine(_)
  h

def not.wrong(-G: Type, -s: Fl.Step, e: Eq(s, Fl.Step.wrong{}), h: Fine(s)) -> G:
  K.ft(G, (%e : Fine(_); h))

def is_stuck(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

def run.stuck(m: Nat, +bs: M.Bs()) -> Eq(Fl.State.run(m, bs, Fl.Step.stuck{}), Fl.Step.stuck{}):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

# A frame that is stuck at once
# -----------------------------

# the state where it has y
def At(+c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val) -> Fl.Step:
  Wa.St(c0, Fl.Val.con{y, v0}, Nil{})

def Stops(+bs: M.Bs(), +c0: Fl.Code, +v0: Fl.Val) -> Type:
  @+y: Fl.Val -> Eq(Fl.State.step(bs, Fl.State{c0, Fl.Val.con{y, v0}, Nil{}}), Fl.Step.stuck{})

def at.after(+i: Nat, +bs: M.Bs(), +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, st: Stops(bs, c0, v0)) -> Eq(Fl.State.run(1n+i, bs, At(c0, v0, y)), Fl.Step.stuck{}):
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c0, Fl.Val.con{y, v0}, Nil{}}), Fl.Step.stuck{}, st(y)) : Eq(Fl.State.run(i, bs, _), Fl.Step.stuck{})
  run.stuck(i, bs)

def head(s: Fl.Step) -> Fl.Val:
  match s:
    case Fl.Step.next{Fl.State{_, Fl.Val.con{y, _}, _}}:
      y
    case _:
      Fl.Val.nil{}

def stuck.not(-G: Type, +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, e: Eq(Fl.Step.stuck{}, At(c0, v0, y))) -> G:
  K.ft(G, Equal.cong(Fl.Step, Bool, s => is_stuck(s), Fl.Step.stuck{}, At(c0, v0, y), e))

def wrong.not(-G: Type, +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, e: Eq(Fl.Step.wrong{}, At(c0, v0, y))) -> G:
  K.ft(G, Equal.cong(Fl.Step, Bool, s => M.Step.is_wrong(s), Fl.Step.wrong{}, At(c0, v0, y), e))

def at.next(i: Nat, +bs: M.Bs(), +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, +z: Fl.Val, st: Stops(bs, c0, v0), h: Eq(Fl.State.run(i, bs, At(c0, v0, y)), At(c0, v0, z))) -> {y == z : Fl.Val}:
  match i:
    case 0n:
      Equal.cong(Fl.Step, Fl.Val, s => head(s), At(c0, v0, y), At(c0, v0, z), h)
    case 1n+(+p):
      stuck.not({y == z : Fl.Val}, c0, v0, z, Equal.trans(Fl.Step, Fl.Step.stuck{}, Fl.State.run(1n+p, bs, At(c0, v0, y)), At(c0, v0, z),
        Equal.sym(Fl.Step, Fl.State.run(1n+p, bs, At(c0, v0, y)), Fl.Step.stuck{}, at.after(p, bs, c0, v0, y, st)), h))

# the run of s after m steps is t, so after n steps it is what comes from t
def run.on(+m: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +l: A.T(Nat.is_le(m, n)), e: Eq(Fl.State.run(m, bs, s), t)) -> Eq(Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, m), bs, t)):
  %K.le.sub(m, n, l) : Eq(Fl.State.run(_, bs, s), Fl.State.run(Nat.sub(n, m), bs, t))
  %e : Eq(Fl.State.run(Nat.add(m, Nat.sub(n, m)), bs, s), Fl.State.run(Nat.sub(n, m), bs, _))
  Rf.run.add(m, Nat.sub(n, m), bs, s)

# it has a value only once
def at.once(+m: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, +z: Fl.Val, st: Stops(bs, c0, v0), +l: A.T(Nat.is_le(m, n)),
  hm: Eq(Fl.State.run(m, bs, s), At(c0, v0, y)), hn: Eq(Fl.State.run(n, bs, s), At(c0, v0, z))) -> {y == z : Fl.Val}:
  at.next(Nat.sub(n, m), bs, c0, v0, y, z, st, Equal.trans(Fl.Step, Fl.State.run(Nat.sub(n, m), bs, At(c0, v0, y)), Fl.State.run(n, bs, s), At(c0, v0, z),
    Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, m), bs, At(c0, v0, y)), run.on(m, n, bs, s, At(c0, v0, y), l, hm)), hn))

# The stages of the call, as names
# --------------------------------

def Count(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs)) -> Nat:
  Cc.stage.steps(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q))

def Way(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs)) -> Nc.Stage:
  Cc.stage.of(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q))

def kind.after(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs)) -> A.T(Nc.Stage.is_after(Way(bs, n, c, e, hs, q), Count(bs, n, c, e, hs, q), n)):
  Cc.stage.after(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q))

def Holds(+h: Nc.Stage, +m: Nat, +bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Ac.Fs()) -> Type:
  Nc.Stage.holds(h, bs, Con{f, fs}, Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs})))

def kind.at(+bs: M.Bs(), +n: Nat, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs()) -> Holds(Way(bs, n, c, e, hs, q), Count(bs, n, c, e, hs, q), bs, c, e, f, fs):
  Cc.stage.at(bs, n, c, e, hs, Nil{}, On.one(bs, n, c, e, hs, Nil{}, q), e, A.same.refl(hs, e), f, fs)

# The run of the helper is not wrong
# ----------------------------------

# frames f and fs of the program with which the call c is never wrong
def Safe(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Ac.Fs()) -> Type:
  @+n: Nat -> Eq(Fl.State.run(n, bs, Wa.St(c, e, Con{f, fs})), Fl.Step.wrong{}) -> Empty

# the run of the program is one of the helper, step by step
def same.run(+m: Nat, +bs: M.Bs(), +ms: M.Bs(), +s: Fl.Step, h: Fine(Fl.State.run(m, bs, s))) -> Eq(Fl.State.run(m, bs, s), Fl.State.run(m, M.More(bs, ms), s)):
  M.run(m, bs, ms, s)(h)

def safe.more(+bs: M.Bs(), +ms: M.Bs(), +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Ac.Fs(), +m: Nat, +w: Fine(Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs}))),
  h: Eq(Fl.State.run(m, M.More(bs, ms), Wa.St(c, e, Con{f, fs})), Fl.Step.wrong{})) -> Empty:
  not.wrong(Empty, Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs})), Equal.trans(Fl.Step, Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs})), Fl.State.run(m, M.More(bs, ms), Wa.St(c, e, Con{f, fs})), Fl.Step.wrong{}, same.run(m, bs, ms, Wa.St(c, e, Con{f, fs}), w), h), w)

def next.fine(-bs: M.Bs(), +fs: Ac.Fs(), +s: Fl.Step, w: Nc.Stage.holds(Nc.Stage.more{}, bs, fs, s)) -> Fine(s):
  (+c, (+e, (+js, q))) = w
  fine.to(s, Fl.Step.next{Fl.State{c, e, List.append(&2, Fl.Frame, js, fs)}}, q, {==})

# after the end t no step is wrong
def still.fine(+m: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, l: A.T(Nat.is_le(m, n)), e: Eq(Fl.State.run(m, bs, s), t), w: @+i: Nat -> Fine(Fl.State.run(i, bs, t))) -> Fine(Fl.State.run(n, bs, s)):
  fine.to(Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, m), bs, t), run.on(m, n, bs, s, t, l, e), w(Nat.sub(n, m)))

def at.fine(i: Nat, +bs: M.Bs(), +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, st: Stops(bs, c0, v0)) -> Fine(Fl.State.run(i, bs, At(c0, v0, y))):
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      fine.to(Fl.State.run(1n+p, bs, At(c0, v0, y)), Fl.Step.stuck{}, at.after(p, bs, c0, v0, y, st), {==})

# the frame g is stuck with each value
def Ends(+bs: M.Bs(), +g: Fl.Frame, +c0: Fl.Code, +v0: Fl.Val) -> Type:
  @+y: Fl.Val -> Eq(Fl.Step.ret(bs, y, [g]), At(c0, v0, y))

def stage.fine(h: Nc.Stage, +m: Nat, +n: Nat, +bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Ac.Fs(), +g: Fl.Frame, +c0: Fl.Code, +v0: Fl.Val, en: Ends(bs, g, c0, v0), st: Stops(bs, c0, v0), +a: A.T(Nc.Stage.is_after(h, m, n)),
  hg: Holds(h, m, bs, c, e, g, Nil{}), hf: Holds(h, m, bs, c, e, f, fs), w: Eq(Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs})), Fl.Step.wrong{}) -> Empty) -> Fine(Fl.State.run(n, bs, Wa.St(c, e, [g]))):
  match h:
    case Nc.Stage.more{}:
      %K.eq.nat(m, n, a) : Fine(Fl.State.run(_, bs, Wa.St(c, e, [g])))
      next.fine(bs, [g], Fl.State.run(m, bs, Wa.St(c, e, [g])), hg)
    case Nc.Stage.back{+y}:
      still.fine(m, n, bs, Wa.St(c, e, [g]), At(c0, v0, y), a, Equal.trans(Fl.Step, Fl.State.run(m, bs, Wa.St(c, e, [g])), Fl.Step.ret(bs, y, [g]), At(c0, v0, y), hg, en(y)), +i => at.fine(i, bs, c0, v0, y, st))
    case Nc.Stage.stuck{}:
      still.fine(m, n, bs, Wa.St(c, e, [g]), Fl.Step.stuck{}, a, hg, +i => fine.to(Fl.State.run(i, bs, Fl.Step.stuck{}), Fl.Step.stuck{}, run.stuck(i, bs), {==}))
    case Nc.Stage.wrong{}:
      Empty.absurd(Fine(Fl.State.run(n, bs, Wa.St(c, e, [g]))), w(hf))

def hook.fine(+bs: M.Bs(), +ms: M.Bs(), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: Safe(bs, c, e, f, fs),
  +g: Fl.Frame, +c0: Fl.Code, +v0: Fl.Val, en: Ends(M.More(bs, ms), g, c0, v0), st: Stops(M.More(bs, ms), c0, v0), +n: Nat) -> Fine(Fl.State.run(n, M.More(bs, ms), Wa.St(c, e, [g]))):
  stage.fine(Way(M.More(bs, ms), n, c, e, hs, q), Count(M.More(bs, ms), n, c, e, hs, q), n, M.More(bs, ms), c, e, f, fs, g, c0, v0, en, st, kind.after(M.More(bs, ms), n, c, e, hs, q),
    kind.at(M.More(bs, ms), n, c, e, hs, q, g, Nil{}), kind.at(M.More(bs, ms), n, c, e, hs, q, f, fs),
    safe.more(bs, ms, c, e, f, fs, Count(M.More(bs, ms), n, c, e, hs, q), fine.of(Fl.State.run(Count(M.More(bs, ms), n, c, e, hs, q), bs, Wa.St(c, e, Con{f, fs})), s(Count(M.More(bs, ms), n, c, e, hs, q)))))

# Its value is the one of the call
# --------------------------------

# the end t after m steps is still there after n steps
def end.met(+m: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, l: A.T(Nat.is_le(m, n)), e: Eq(Fl.State.run(m, bs, s), t), r: Eq(Fl.State.run(Nat.sub(n, m), bs, t), t), hn: Eq(Fl.State.run(n, bs, s), u)) -> Eq(t, u):
  Equal.trans(Fl.Step, t, Fl.State.run(n, bs, s), u, Equal.sym(Fl.Step, Fl.State.run(n, bs, s), t, Equal.trans(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, m), bs, t), t, run.on(m, n, bs, s, t, l, e), r)), hn)

# the call came to the frame t with y, too
def back.other(h: Nc.Stage, +m: Nat, +n: Nat, +bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +g: Fl.Frame, +c0: Fl.Code, +v0: Fl.Val, +t: Fl.Frame, +y: Fl.Val, en: Ends(bs, g, c0, v0), st: Stops(bs, c0, v0), +a: A.T(Nc.Stage.is_after(h, m, n)),
  hg: Holds(h, m, bs, c, e, g, Nil{}), ht: Holds(h, m, bs, c, e, t, Nil{}), hn: Eq(Fl.State.run(n, bs, Wa.St(c, e, [g])), At(c0, v0, y))) -> A.Ex(Nat, i => Eq(Fl.State.run(i, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, y, [t]))):
  match h:
    case Nc.Stage.more{}:
      Cc.more.not(A.Ex(Nat, i => Eq(Fl.State.run(i, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, y, [t]))), bs, Fl.State.run(m, bs, Wa.St(c, e, [g])), y, g, Nil{}, hg,
        Equal.trans(Fl.Step, Fl.State.run(m, bs, Wa.St(c, e, [g])), At(c0, v0, y), Fl.Step.ret(bs, y, [g]), (%Equal.sym(Nat, m, n, K.eq.nat(m, n, a)) : Eq(Fl.State.run(_, bs, Wa.St(c, e, [g])), At(c0, v0, y)); hn),
          Equal.sym(Fl.Step, Fl.Step.ret(bs, y, [g]), At(c0, v0, y), en(y))))
    case Nc.Stage.back{+z}:
      (m, (%at.once(m, n, bs, Wa.St(c, e, [g]), c0, v0, z, y, st, a, Equal.trans(Fl.Step, Fl.State.run(m, bs, Wa.St(c, e, [g])), Fl.Step.ret(bs, z, [g]), At(c0, v0, z), hg, en(z)), hn) :
        Eq(Fl.State.run(m, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, _, [t])); ht))
    case Nc.Stage.stuck{}:
      stuck.not(A.Ex(Nat, i => Eq(Fl.State.run(i, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, y, [t]))), c0, v0, y, end.met(m, n, bs, Wa.St(c, e, [g]), Fl.Step.stuck{}, At(c0, v0, y), a, hg, run.stuck(Nat.sub(n, m), bs), hn))
    case Nc.Stage.wrong{}:
      wrong.not(A.Ex(Nat, i => Eq(Fl.State.run(i, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, y, [t]))), c0, v0, y, end.met(m, n, bs, Wa.St(c, e, [g]), Fl.Step.wrong{}, At(c0, v0, y), a, hg, Wa.run.wrong(Nat.sub(n, m), bs), hn))

def Gives(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +y: Fl.Val) -> Type:
  @+f: Fl.Frame -> @+fs: Ac.Fs() -> Sigma<Nat, n => {Fl.State.run(n, bs, Wa.St(c, e, Con{f, fs})) == Fl.Step.ret(bs, y, Con{f, fs}) : Fl.Step}>

# what the helper comes to after m steps, when the program does so without being wrong
def to.more(+m: Nat, +bs: M.Bs(), +ms: M.Bs(), +s: Fl.Step, +t: Fl.Step, +e: Eq(Fl.State.run(m, bs, s), t), f: Fine(t)) -> Eq(Fl.State.run(m, M.More(bs, ms), s), t):
  Equal.trans(Fl.Step, Fl.State.run(m, M.More(bs, ms), s), Fl.State.run(m, bs, s), t, Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.State.run(m, M.More(bs, ms), s), same.run(m, bs, ms, s, fine.to(Fl.State.run(m, bs, s), t, e, f))), e)

def more.gives(+m: Nat, +n: Nat, +bs: M.Bs(), +ms: M.Bs(), +c: Fl.Code, +e: Fl.Val, +t: Fl.Frame, +c1: Fl.Code, +v1: Fl.Val, +y: Fl.Val, en: Ends(bs, t, c1, v1), +q: {m == n : Nat}, ht: Holds(Nc.Stage.more{}, m, bs, c, e, t, Nil{}),
  hn: Eq(Fl.State.run(n, M.More(bs, ms), Wa.St(c, e, [t])), At(c1, v1, y)), +f: Fl.Frame, +fs: Ac.Fs()) -> Sigma<Nat, i => {Fl.State.run(i, bs, Wa.St(c, e, Con{f, fs})) == Fl.Step.ret(bs, y, Con{f, fs}) : Fl.Step}>:
  (+d, (+u, (+js, g))) = ht
  Cc.more.not(Sigma<Nat, i => {Fl.State.run(i, bs, Wa.St(c, e, Con{f, fs})) == Fl.Step.ret(bs, y, Con{f, fs}) : Fl.Step}>, bs, Fl.Step.next{Fl.State{d, u, List.append(&2, Fl.Frame, js, [t])}}, y, t, Nil{}, (d, (u, (js, {==}))),
    Equal.trans(Fl.Step, Fl.Step.next{Fl.State{d, u, List.append(&2, Fl.Frame, js, [t])}}, Fl.State.run(m, M.More(bs, ms), Wa.St(c, e, [t])), Fl.Step.ret(bs, y, [t]),
      Equal.sym(Fl.Step, Fl.State.run(m, M.More(bs, ms), Wa.St(c, e, [t])), Fl.Step.next{Fl.State{d, u, List.append(&2, Fl.Frame, js, [t])}}, to.more(m, bs, ms, Wa.St(c, e, [t]), Fl.Step.next{Fl.State{d, u, List.append(&2, Fl.Frame, js, [t])}}, g, {==})),
      Equal.trans(Fl.Step, Fl.State.run(m, M.More(bs, ms), Wa.St(c, e, [t])), At(c1, v1, y), Fl.Step.ret(bs, y, [t]), (%Equal.sym(Nat, m, n, q) : Eq(Fl.State.run(_, M.More(bs, ms), Wa.St(c, e, [t])), At(c1, v1, y)); hn),
        Equal.sym(Fl.Step, Fl.Step.ret(bs, y, [t]), At(c1, v1, y), en(y)))))

def stage.gives(h: Nc.Stage, +m: Nat, +n: Nat, +bs: M.Bs(), +ms: M.Bs(), +c: Fl.Code, +e: Fl.Val, +t: Fl.Frame, +c1: Fl.Code, +v1: Fl.Val, +y: Fl.Val, en: Ends(bs, t, c1, v1), st: Stops(M.More(bs, ms), c1, v1), +a: A.T(Nc.Stage.is_after(h, m, n)),
  ht: Holds(h, m, bs, c, e, t, Nil{}), w: {Nc.Stage.wrong{} == h : Nc.Stage} -> Empty, hn: Eq(Fl.State.run(n, M.More(bs, ms), Wa.St(c, e, [t])), At(c1, v1, y)), all: @+f: Fl.Frame -> @+fs: Ac.Fs() -> Holds(h, m, bs, c, e, f, fs)) -> Gives(bs, c, e, y):
  match h:
    case Nc.Stage.more{}:
      +f => +fs => more.gives(m, n, bs, ms, c, e, t, c1, v1, y, en, K.eq.nat(m, n, a), ht, hn, f, fs)
    case Nc.Stage.back{+z}:
      +f => +fs => (m, (%at.once(m, n, M.More(bs, ms), Wa.St(c, e, [t]), c1, v1, z, y, st, a, to.more(m, bs, ms, Wa.St(c, e, [t]), At(c1, v1, z), Equal.trans(Fl.Step, Fl.State.run(m, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, z, [t]), At(c1, v1, z), ht, en(z)), {==}), hn) :
        Eq(Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs})), Fl.Step.ret(bs, _, Con{f, fs})); all(f, fs)))
    case Nc.Stage.stuck{}:
      stuck.not(Gives(bs, c, e, y), c1, v1, y, end.met(m, n, M.More(bs, ms), Wa.St(c, e, [t]), Fl.Step.stuck{}, At(c1, v1, y), a, to.more(m, bs, ms, Wa.St(c, e, [t]), Fl.Step.stuck{}, ht, {==}), run.stuck(Nat.sub(n, m), M.More(bs, ms)), hn))
    case Nc.Stage.wrong{}:
      Empty.absurd(Gives(bs, c, e, y), w({==}))

def kind.wrong(+h: Nc.Stage, +m: Nat, +bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Ac.Fs(), hf: Holds(h, m, bs, c, e, f, fs), w: Eq(Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs})), Fl.Step.wrong{}) -> Empty, e0: {Nc.Stage.wrong{} == h : Nc.Stage}) -> Empty:
  w((%Equal.sym(Nc.Stage, Nc.Stage.wrong{}, h, e0) : Holds(_, m, bs, c, e, f, fs); hf))

# T, the frame of the runtime
def T() -> Fl.Frame:
  Fl.Frame{Fl.Rt.app(), Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}}

def T.code() -> Fl.Code:
  Fl.Code.app{False{}, Fl.Atom.loc{1n}, Fl.Atom.loc{0n}}

def T.rest() -> Fl.Val:
  Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}

# the block of the runtime that T calls
def Has.app(+bs: M.Bs()) -> Data:
  {Fl.Block.find(bs, Fl.Rt.app()) == Some{Fl.Block{Fl.Rt.app(), Fl.Way.frame{}, 2n, T.code()}} : Maybe<&2, Fl.Block>}

def t.ends(+bs: M.Bs(), +h: Has.app(bs)) -> Ends(bs, T(), T.code(), T.rest()):
  +y => (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, Fl.Rt.app()), Some{Fl.Block{Fl.Rt.app(), Fl.Way.frame{}, 2n, T.code()}}, h) : Eq(Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{y, T.rest()}, Nil{}), At(T.code(), T.rest(), y)); {==})

def t.stops(+bs: M.Bs()) -> Stops(bs, T.code(), T.rest()):
  +y => {==}

def app.more(+bs: M.Bs(), +ms: M.Bs(), +h: Has.app(bs)) -> Has.app(M.More(bs, ms)):
  Equal.sym(Maybe<&2, Fl.Block>, Some{Fl.Block{Fl.Rt.app(), Fl.Way.frame{}, 2n, T.code()}}, Fl.Block.find(M.More(bs, ms), Fl.Rt.app()), (%h : M.Same(_, Fl.Block.find(M.More(bs, ms), Fl.Rt.app())); M.grows(bs, ms, Fl.Rt.app())))

def back.gives(+bs: M.Bs(), +ms: M.Bs(), +ha: Has.app(bs), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: Safe(bs, c, e, f, fs), +y: Fl.Val,
  w: A.Ex(Nat, i => Eq(Fl.State.run(i, M.More(bs, ms), Wa.St(c, e, [T()])), Fl.Step.ret(M.More(bs, ms), y, [T()])))) -> Gives(bs, c, e, y):
  (+i, g) = w
  stage.gives(Way(bs, i, c, e, hs, q), Count(bs, i, c, e, hs, q), i, bs, ms, c, e, T(), T.code(), T.rest(), y, t.ends(bs, ha), t.stops(M.More(bs, ms)), kind.after(bs, i, c, e, hs, q), kind.at(bs, i, c, e, hs, q, T(), Nil{}),
    e0 => kind.wrong(Way(bs, i, c, e, hs, q), Count(bs, i, c, e, hs, q), bs, c, e, f, fs, kind.at(bs, i, c, e, hs, q, f, fs), s(Count(bs, i, c, e, hs, q)), e0),
    Equal.trans(Fl.Step, Fl.State.run(i, M.More(bs, ms), Wa.St(c, e, [T()])), Fl.Step.ret(M.More(bs, ms), y, [T()]), At(T.code(), T.rest(), y), g, t.ends(M.More(bs, ms), app.more(bs, ms, ha), y)), +g2 => +gs => kind.at(bs, i, c, e, hs, q, g2, gs))

# The hook
# --------

def Hook() -> Fl.Frame:
  Fl.Frame{Cu.Hook.fn(), Fl.Val.nil{}}

def Has.hook(+cs: M.Bs()) -> Data:
  {Fl.Block.find(cs, Cu.Hook.fn()) == Some{Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Fl.Code.stuck{}}} : Maybe<&2, Fl.Block>}

def hook.ends(+cs: M.Bs(), +h: Has.hook(cs)) -> Ends(cs, Hook(), Fl.Code.stuck{}, Fl.Val.nil{}):
  +y => (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, Cu.Hook.fn()), Some{Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Fl.Code.stuck{}}}, h) : Eq(Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{y, Fl.Val.nil{}}, Nil{}), At(Fl.Code.stuck{}, Fl.Val.nil{}, y)); {==})

def hook.stops(+cs: M.Bs()) -> Stops(cs, Fl.Code.stuck{}, Fl.Val.nil{}):
  +y => {==}

# the run of the helper from the start of the call is never wrong
def helper.fine(+bs: M.Bs(), +ms: M.Bs(), +hk: Has.hook(M.More(bs, ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: Safe(bs, c, e, f, fs), +n: Nat) ->
  Fine(Fl.State.run(n, M.More(bs, ms), Wa.St(c, e, [Hook()]))):
  hook.fine(bs, ms, c, e, hs, q, f, fs, s, Hook(), Fl.Code.stuck{}, Fl.Val.nil{}, hook.ends(M.More(bs, ms), hk), hook.stops(M.More(bs, ms)), n)

# when it comes to the hook with y, the call gives y
def helper.gives(+bs: M.Bs(), +ms: M.Bs(), +ha: Has.app(bs), +hk: Has.hook(M.More(bs, ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: Safe(bs, c, e, f, fs), +n: Nat, +y: Fl.Val,
  h: Eq(Fl.State.run(n, M.More(bs, ms), Wa.St(c, e, [Hook()])), At(Fl.Code.stuck{}, Fl.Val.nil{}, y))) -> Gives(bs, c, e, y):
  back.gives(bs, ms, ha, c, e, hs, q, f, fs, s, y, back.other(Way(M.More(bs, ms), n, c, e, hs, q), Count(M.More(bs, ms), n, c, e, hs, q), n, M.More(bs, ms), c, e, Hook(), Fl.Code.stuck{}, Fl.Val.nil{}, T(), y,
    hook.ends(M.More(bs, ms), hk), hook.stops(M.More(bs, ms)), kind.after(M.More(bs, ms), n, c, e, hs, q), kind.at(M.More(bs, ms), n, c, e, hs, q, Hook(), Nil{}), kind.at(M.More(bs, ms), n, c, e, hs, q, T(), Nil{}), h))
