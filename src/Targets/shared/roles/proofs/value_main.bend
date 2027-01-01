# What main does with the value of a helper
# =========================================
#
# Main offered the call b of the frame f, and then the call before b gave x to f. The run without helpers is not wrong
# from there on. Then it comes to r, the call b with the real values, and main comes with the cut of f to the hook, on
# the frames of r. Only there main has a use for the value y of the helper. By then the call r is needed, so its frames
# are safe, and the promise for y holds: the run without helpers goes on with u, for which y stands.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Lf
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../cut.bend as Cu
import ./more_run.bend as M
import ./cut_quiet.bend as Q
import ./cut_found.bend as F
import ./value_flow.bend as V
import ./value_helper.bend as H
import ./value_safe.bend as S

def Goes(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step) -> Data:
  A.Ex(Nat, n => V.Eq(Fl.State.run(n, bs, s), t))

def goes.trans(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, a: Goes(bs, s, t), b: Goes(bs, t, u)) -> Goes(bs, s, u):
  (+n, e) = a
  (+m, g) = b
  (Nat.add(n, m), Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.State.run(m, bs, Fl.State.run(n, bs, s)), u, Rf.run.add(n, m, bs, s),
    (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), t, e) : V.Eq(Fl.State.run(m, bs, _), u); g)))

def goes.of(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, h: Sigma<Nat, n => V.Eq(Fl.State.run(n, bs, s), t)>) -> Goes(bs, s, t):
  (+n, e) = h
  (n, e)

# the run without helpers is not wrong from s on
def Right(+bs: M.Bs(), +s: Fl.Step) -> Type:
  @+n: Nat -> V.Eq(Fl.State.run(n, bs, s), Fl.Step.wrong{}) -> Empty

def right.at(+bs: M.Bs(), +s: Fl.Step, g: Goes(bs, s, Fl.Step.wrong{}), h: Right(bs, s)) -> Empty:
  (+n, e) = g
  h(n, e)

def right.on(+bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +g: Goes(bs, s, t), h: Right(bs, s)) -> Right(bs, t):
  +m => w => right.at(bs, s, goes.trans(bs, s, t, Fl.Step.wrong{}, g, (m, w)), h)

# The hook of main
# ----------------

def Has.hook(+cs: M.Bs()) -> Data:
  {Fl.Block.find(cs, Cu.Hook.fn()) == Some{Fl.Block{Cu.Hook.fn(), Fl.Way.fun{False{}}, 1n, Fl.Code.stuck{}}} : Maybe<&2, Fl.Block>}

# the hook of main starts on these frames
def Asks(+fs: Ac.Fs()) -> Fl.Step:
  Wa.St(Fl.Code.stuck{}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, fs)

def stop.asks(+cs: M.Bs(), +hk: Has.hook(cs), +v: Fl.Val, +g: Fl.Frame, +fs: Ac.Fs()) ->
  V.Eq(Fl.State.step(cs, Fl.State{Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}, v, Con{g, fs}}), Asks(Con{g, fs})):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, Cu.Hook.fn()), Some{Fl.Block{Cu.Hook.fn(), Fl.Way.fun{False{}}, 1n, Fl.Code.stuck{}}}, hk) :
    V.Eq(Fl.Step.app.enter(_, False{}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, Con{g, fs}), Asks(Con{g, fs}))
  {==}

def found.asks(+cs: M.Bs(), +hk: Has.hook(cs), +c2: Fl.Code, +v: Fl.Val, r: Nc.Beside, +fs: Ac.Fs(), f: F.Found(cs, c2, v, Cu.End.value{}, r, Nil{}, fs)) -> Goes(cs, Wa.St(c2, v, fs), Asks(Nc.Beside.frames(r, fs))):
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      (j, w) = f
      %Equal.sym(Ac.Fs(), js, Nil{}, j) : Goes(cs, Wa.St(c2, v, fs), Asks(Con{g, List.append(&2, Fl.Frame, _, fs)}))
      goes.trans(cs, Wa.St(c2, v, fs), Wa.St(Fl.Code.app{False{}, Fl.Atom.imm{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.nil{}}}, Fl.Atom.imm{Fl.Val.opq{}}}, e, Con{g, fs}), Asks(Con{g, fs}), w, (1n, stop.asks(cs, hk, e, g, fs)))

# The value
# ---------

# what the program owes for y: a value u for which it stands, when the frames of the call are safe
def Promise(-L: Fl.Val -> Fl.Val -> Type, +bs: M.Bs(), +b: Nc.Beside, +y: Fl.Val) -> Type:
  @+f: Fl.Frame -> @+fs: Ac.Fs() -> S.Safe(bs, b, f, fs) -> Sigma<Fl.Val, u => L(y)(u) & Nc.Beside.gives(bs, b, u)>

def Uses(-L: Fl.Val -> Fl.Val -> Type, +bs: M.Bs(), +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs(), +y: Fl.Val) -> Type:
  Sigma<Fl.Val, u => L(y)(u) & Goes(bs, s, Fl.Step.ret(bs, u, Nc.Beside.frames(r, fs)))>

def Needed(+bs: M.Bs(), +b: Nc.Beside, +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs()) -> Type:
  @+u: Fl.Val -> Nc.Beside.gives(bs, b, u) -> Goes(bs, s, Fl.Step.ret(bs, u, Nc.Beside.frames(r, fs)))

def use.promise(-L: Fl.Val -> Fl.Val -> Type, +bs: M.Bs(), +b: Nc.Beside, +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs(), +y: Fl.Val, n: Needed(bs, b, s, r, fs), p: Sigma<Fl.Val, u => L(y)(u) & Nc.Beside.gives(bs, b, u)>) -> Uses(L, bs, s, r, fs, y):
  (+u, q) = p
  (l, g) = q
  (u, (l, n(u, g)))

# main asks the hook on the frames where the run without helpers goes on with the value u of the call
def Meets(-L: Fl.Val -> Fl.Val -> Type, +bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +fs: Ac.Fs(), +y: Fl.Val) -> Type:
  Sigma<Nc.Beside, r => Goes(bs, s, Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))) & Goes(cs, t, Asks(Nc.Beside.frames(r, fs))) & Uses(L, bs, s, r, fs, y)>

def Real(+bs: M.Bs(), +b: Nc.Beside, +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs()) -> Type:
  Goes(bs, s, Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))) & Needed(bs, b, s, r, fs)

def real.needs(+bs: M.Bs(), +b: Nc.Beside, +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs(), h: @+u: Fl.Val -> Nc.Beside.gives(bs, b, u) -> Sigma<Nat, n => V.Eq(Fl.State.run(n, bs, s), Fl.Step.ret(bs, u, Nc.Beside.frames(r, fs)))>) -> Needed(bs, b, s, r, fs):
  +u => g => goes.of(bs, s, Fl.Step.ret(bs, u, Nc.Beside.frames(r, fs)), h(u)(g))

# what the law says for the frames fs: the program comes to r, and it goes on with a value of the call
def At(+bs: M.Bs(), +b: Nc.Beside, +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs()) -> Type:
  Sigma<Nat, n => V.Eq(Fl.State.run(n, bs, s), Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs)))> &
    (@+u: Fl.Val -> Nc.Beside.gives(bs, b, u) -> Sigma<Nat, n => V.Eq(Fl.State.run(n, bs, s), Fl.Step.ret(bs, u, Nc.Beside.frames(r, fs)))>)

def real.two(+bs: M.Bs(), +b: Nc.Beside, +s: Fl.Step, +r: Nc.Beside, +fs: Ac.Fs(), h: At(bs, b, s, r, fs)) -> Real(bs, b, s, r, fs):
  (to, need) = h
  (goes.of(bs, s, Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs)), to), real.needs(bs, b, s, r, fs, need))

def real.of(+bs: M.Bs(), +b: Nc.Beside, +r: Nc.Beside, +f: Fl.Frame, +x: Fl.Val, +fs: Ac.Fs(), h: Nc.Beside.is_needed(bs, b, r, f, x)) -> Real(bs, b, Fl.Step.ret(bs, x, Con{f, fs}), r, fs):
  real.two(bs, b, Fl.Step.ret(bs, x, Con{f, fs}), r, fs, h(fs))

# main comes to the hook, and the frames of the call are safe
def real.meets(-L: Fl.Val -> Fl.Val -> Type, +bs: M.Bs(), +cs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +b: Nc.Beside, +q: Cc.Free(b), +r: Nc.Beside, +fs: Ac.Fs(), +y: Fl.Val, w: Right(bs, s), l: Nc.Beside.is_like(b, r), m: Real(bs, b, s, r, fs),
  a: Goes(cs, t, Asks(Nc.Beside.frames(r, fs))), p: Promise(L, bs, b, y)) -> Meets(L, bs, cs, s, t, fs, y):
  (+to, need) = m
  (r, (to, (a, use.promise(L, bs, b, s, r, fs, y, need, p(S.Beside.frame(r), S.Beside.rest(r, fs), S.call.safe(bs, b, r, fs, q, l, right.on(bs, s, Lf.Beside.start_of(r, fs), to, w)))))))

def comes.meets(-L: Fl.Val -> Fl.Val -> Type, +k: Nat, +bs: M.Bs(), +cs: M.Bs(), +hk: Has.hook(cs), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +u: Q.In([0n], hs), z: H.Cutting(bs, f, g, n, c, c2, Cu.End.value{}),
  +b: Nc.Beside, +q: Cc.Free(b), +ws: Fl.Val, +x: Fl.Val, +fs: Ac.Fs(), +y: Fl.Val, w: Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})), o: Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, ws}, x), p: Promise(L, bs, b, y)) ->
  Meets(L, bs, cs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), Wa.St(c2, Fl.Val.con{x, ws}, fs), fs, y):
  (+d, t) = z
  (+r, o1) = o
  (e, o2) = o1
  (l, m) = o2
  real.meets(L, bs, cs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), Wa.St(c2, Fl.Val.con{x, ws}, fs), b, q, r, fs, y, w, l, real.of(bs, b, r, Fl.Frame{f, ws}, x, fs, m),
    found.asks(cs, hk, c2, Fl.Val.con{x, ws}, r, fs, H.frame.found(k, bs, cs, f, g, n, c, ws, hs, x, c2, Cu.End.value{}, r, fs, u, d, t, e)), p)

def wrong.not(-G: Type, +bs: M.Bs(), +hs: Nc.Holes(), +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +fs: Ac.Fs(), w: Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})), e: Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, ws}, x)) -> G:
  (_, h) = e
  Empty.absurd(G, right.at(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), goes.of(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), Fl.Step.wrong{}, h(fs)), w))

# o: what the law of a fork says of b
def meets(-L: Fl.Val -> Fl.Val -> Type, +k: Nat, +bs: M.Bs(), +cs: M.Bs(), +hk: Has.hook(cs), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +hs: Nc.Holes(), +u: Q.In([0n], hs), z: H.Cutting(bs, f, g, n, c, c2, Cu.End.value{}),
  +b: Nc.Beside, +q: Cc.Free(b), +ws: Fl.Val, +x: Fl.Val, +fs: Ac.Fs(), +y: Fl.Val, w: Right(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})),
  o: Either<Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, ws}, x), Nc.Beside.comes(k, bs, hs, b, Fl.Frame{f, ws}, x)>, p: Promise(L, bs, b, y)) ->
  Meets(L, bs, cs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), Wa.St(c2, Fl.Val.con{x, ws}, fs), fs, y):
  match o:
    case Inl{e}:
      wrong.not(Meets(L, bs, cs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), Wa.St(c2, Fl.Val.con{x, ws}, fs), fs, y), bs, hs, f, ws, x, fs, w, e)
    case Inr{m}:
      comes.meets(L, k, bs, cs, hk, f, g, n, c, c2, hs, u, z, b, q, ws, x, fs, y, w, m, p)
