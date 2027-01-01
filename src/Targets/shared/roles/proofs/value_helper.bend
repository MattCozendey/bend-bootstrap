# What a helper gives for an offer
# ================================
#
# The offer: the frame f with the values vs, which have the holes hs, 0 among them. b: the call that Beside.find finds
# in it. A helper has the cut c2 of the code c of f. It starts c2 with the values and nothing in the place of the first
# one, over a frame of the hook. b is not wrong while some frames of the program wait for it.
# Then the helper is not wrong (fine), and the value y that it brings to the hook is one that b gives (gives).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../cut.bend as Cu
import ./more_run.bend as M
import ./cut_quiet.bend as Q
import ./cut_found.bend as F
import ./value_flow.bend as V

# The frame starts its code
# -------------------------

def MC() -> Data:
  Maybe<&2, Fl.Code>

def start.found(ok: Bool, +k: Nat, +bs: M.Bs(), +cs: M.Bs(), +n: Nat, +c: Fl.Code, +hs: Nc.Holes(), +v: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +fs: Ac.Fs(), +u: Q.In([0n], hs), +q: {Nat.is_eq(n, Fl.Val.length(v)) == ok : Bool},
  +t: {Cu.Code.cut(c, n, [0n], e) == Some{c2} : MC()}, h: {Nc.Beside.find(k, bs, Fl.Step.start(ok, c, v, Nil{}), hs) == Some{b} : Wa.MB()}) -> F.Found(cs, c2, v, e, b, Nil{}, fs):
  match ok:
    case True{}:
      F.found(k, bs, cs, c, [0n], hs, v, c2, e, b, Nil{}, fs, u, (%K.eq.nat(n, Fl.Val.length(v), q) : {Cu.Code.cut(c, _, [0n], e) == Some{c2} : MC()}; t), h)
    case False{}:
      Wa.not.found(F.Found(cs, c2, v, e, b, Nil{}, fs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), b, {==}, Wa.find.wrong(k, bs, hs), h)

# the cut code of the frame comes to b
def frame.found(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +x: Fl.Val, +c2: Fl.Code, +e: Cu.End, +b: Nc.Beside, +fs: Ac.Fs(), +u: Q.In([0n], hs),
  +d: {Fl.Block.find(bs, f) == Some{Fl.Block{g, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, +t: {Cu.Code.cut(c, n, [0n], e) == Some{c2} : MC()}, h: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, x) == Some{b} : Wa.MB()}) ->
  F.Found(cs, c2, Fl.Val.con{x, vs}, e, b, Nil{}, fs):
  start.found(Nat.is_eq(n, Fl.Val.length(Fl.Val.con{x, vs})), k, bs, cs, n, c, hs, Fl.Val.con{x, vs}, c2, e, b, fs, u, {==}, t,
    (%d : {Nc.Beside.find(k, bs, Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{x, vs}, Nil{}), hs) == Some{b} : Wa.MB()}; h))

# Runs that go on
# ---------------

def is.wrong(s: Fl.Step, +q: {M.Step.is_wrong(s) == True{} : Bool}) -> V.Eq(s, Fl.Step.wrong{}):
  match s:
    case Fl.Step.wrong{}:
      {==}
    case Fl.Step.next{+t}:
      K.ff(V.Eq(Fl.Step.next{t}, Fl.Step.wrong{}), q)
    case Fl.Step.done{+v}:
      K.ff(V.Eq(Fl.Step.done{v}, Fl.Step.wrong{}), q)
    case Fl.Step.stuck{}:
      K.ff(V.Eq(Fl.Step.stuck{}, Fl.Step.wrong{}), q)

# the run s comes to the state t after i steps. Then it is not wrong after j steps before
def before.if(w: Bool, +i: Nat, +j: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.State, +l: A.T(Nat.is_le(j, i)), +e: V.Eq(Fl.State.run(i, bs, s), Fl.Step.next{t}), +q: {M.Step.is_wrong(Fl.State.run(j, bs, s)) == w : Bool}) -> A.F(w):
  match w:
    case False{}:
      {==}
    case True{}:
      V.not.wrong(A.F(True{}), Fl.Step.next{t}, Equal.sym(Fl.Step, Fl.Step.wrong{}, Fl.Step.next{t},
        V.end.met(j, i, bs, s, Fl.Step.wrong{}, Fl.Step.next{t}, l, is.wrong(Fl.State.run(j, bs, s), q), Wa.run.wrong(Nat.sub(i, j), bs), e)), {==})

def lt.of(i: Nat, n: Nat, h: A.F(Nat.is_le(i, n))) -> A.F(Nat.is_lt(i, n)):
  match i n:
    case 0n +n0:
      K.ft(A.F(Nat.is_lt(0n, n0)), Equal.trans(Bool, True{}, Nat.is_le(0n, n0), False{}, Equal.sym(Bool, Nat.is_le(0n, n0), True{}, K.le.of_zero(n0)), h))
    case 1n+_ 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      lt.of(a, b, h)

def le.not(+i: Nat, +n: Nat, h: A.F(Nat.is_le(i, n))) -> A.T(Nat.is_le(n, i)):
  K.lt.not(i, n, lt.of(i, n, h))

# the run s comes to the state t after i steps, and t is never wrong. Then s is never wrong
def goes.if(ok: Bool, +i: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.State, +q: {Nat.is_le(i, n) == ok : Bool}, +e: V.Eq(Fl.State.run(i, bs, s), Fl.Step.next{t}), w: @+m: Nat -> V.Fine(Fl.State.run(m, bs, Fl.Step.next{t}))) ->
  V.Fine(Fl.State.run(n, bs, s)):
  match ok:
    case True{}:
      V.still.fine(i, n, bs, s, Fl.Step.next{t}, q, e, w)
    case False{}:
      before.if(M.Step.is_wrong(Fl.State.run(n, bs, s)), i, n, bs, s, t, le.not(i, n, q), e, {==})

def head.frames(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{Fl.State{_, _, Con{_, _}}}:
      True{}
    case _:
      False{}

# a state with a frame does not come after the hook
def after.not(-G: Type, i: Nat, +bs: M.Bs(), +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, st: V.Stops(bs, c0, v0), +c: Fl.Code, +v: Fl.Val, +g: Fl.Frame, +gs: Ac.Fs(), h: V.Eq(Fl.State.run(i, bs, V.At(c0, v0, y)), Wa.St(c, v, Con{g, gs}))) -> G:
  match i:
    case 0n:
      K.ff(G, Equal.cong(Fl.Step, Bool, s => head.frames(s), V.At(c0, v0, y), Wa.St(c, v, Con{g, gs}), h))
    case 1n+(+p):
      K.ff(G, Equal.cong(Fl.Step, Bool, s => head.frames(s), Fl.Step.stuck{}, Wa.St(c, v, Con{g, gs}), Equal.trans(Fl.Step, Fl.Step.stuck{}, Fl.State.run(1n+p, bs, V.At(c0, v0, y)), Wa.St(c, v, Con{g, gs}),
        Equal.sym(Fl.Step, Fl.State.run(1n+p, bs, V.At(c0, v0, y)), Fl.Step.stuck{}, V.at.after(p, bs, c0, v0, y, st)), h)))

# the run s comes to the state c, v with a frame after i steps, and to the hook after n. Then it does so from this state
def rest.if(ok: Bool, +i: Nat, +n: Nat, +bs: M.Bs(), +s: Fl.Step, +c: Fl.Code, +v: Fl.Val, +g: Fl.Frame, +gs: Ac.Fs(), +c0: Fl.Code, +v0: Fl.Val, +y: Fl.Val, st: V.Stops(bs, c0, v0), +q: {Nat.is_le(i, n) == ok : Bool},
  +e: V.Eq(Fl.State.run(i, bs, s), Wa.St(c, v, Con{g, gs})), +h: V.Eq(Fl.State.run(n, bs, s), V.At(c0, v0, y))) -> A.Ex(Nat, m => V.Eq(Fl.State.run(m, bs, Wa.St(c, v, Con{g, gs})), V.At(c0, v0, y))):
  match ok:
    case True{}:
      (Nat.sub(n, i), Equal.trans(Fl.Step, Fl.State.run(Nat.sub(n, i), bs, Wa.St(c, v, Con{g, gs})), Fl.State.run(n, bs, s), V.At(c0, v0, y), Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, i), bs, Wa.St(c, v, Con{g, gs})),
        V.run.on(i, n, bs, s, Wa.St(c, v, Con{g, gs}), q, e)), h))
    case False{}:
      after.not(A.Ex(Nat, m => V.Eq(Fl.State.run(m, bs, Wa.St(c, v, Con{g, gs})), V.At(c0, v0, y))), Nat.sub(i, n), bs, c0, v0, y, st, c, v, g, gs,
        Equal.trans(Fl.Step, Fl.State.run(Nat.sub(i, n), bs, V.At(c0, v0, y)), Fl.State.run(i, bs, s), Wa.St(c, v, Con{g, gs}), Equal.sym(Fl.Step, Fl.State.run(i, bs, s), Fl.State.run(Nat.sub(i, n), bs, V.At(c0, v0, y)),
          V.run.on(n, i, bs, s, V.At(c0, v0, y), le.not(i, n, q), h)), e))

# The two facts
# -------------

def Safe(+bs: M.Bs(), b: Nc.Beside, +f: Fl.Frame, +fs: Ac.Fs()) -> Type:
  @+n: Nat -> {Fl.State.run(n, bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs})) == Fl.Step.wrong{} : Fl.Step} -> Empty

def Hooked(+c2: Fl.Code, +vs: Fl.Val, +x: Fl.Val) -> Fl.Step:
  Wa.St(c2, Fl.Val.con{x, vs}, [V.Hook()])

def Ran(+cs: M.Bs(), +c2: Fl.Code, +vs: Fl.Val, +x: Fl.Val, +b: Nc.Beside) -> Data:
  F.Found(cs, c2, Fl.Val.con{x, vs}, Cu.End.call{}, b, Nil{}, [V.Hook()])

def ran.fine(+bs: M.Bs(), +ms: M.Bs(), +hk: V.Has.hook(M.More(bs, ms)), +c2: Fl.Code, +vs: Fl.Val, +x: Fl.Val, b: Nc.Beside, +q: Cc.Free(b), r: Ran(M.More(bs, ms), c2, vs, x, b), +f: Fl.Frame, +fs: Ac.Fs(), s: Safe(bs, b, f, fs), +n: Nat) ->
  V.Fine(Fl.State.run(n, M.More(bs, ms), Hooked(c2, vs, x))):
  match b:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      (_, p) = r
      (+i, w) = p
      goes.if(Nat.is_le(i, n), i, n, M.More(bs, ms), Hooked(c2, vs, x), Fl.State{c, e, [V.Hook()]}, {==}, w, V.helper.fine(bs, ms, hk, c, e, hs, q, f, fs, s))

def rest.gives(+bs: M.Bs(), +ms: M.Bs(), +ha: V.Has.app(bs), +hk: V.Has.hook(M.More(bs, ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: V.Safe(bs, c, e, f, fs), +y: Fl.Val,
  w: A.Ex(Nat, m => V.Eq(Fl.State.run(m, M.More(bs, ms), Wa.St(c, e, [V.Hook()])), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y)))) -> V.Gives(bs, c, e, y):
  (+m, h) = w
  V.helper.gives(bs, ms, ha, hk, c, e, hs, q, f, fs, s, m, y, h)

def ran.gives(+bs: M.Bs(), +ms: M.Bs(), +ha: V.Has.app(bs), +hk: V.Has.hook(M.More(bs, ms)), +c2: Fl.Code, +vs: Fl.Val, +x: Fl.Val, b: Nc.Beside, +q: Cc.Free(b), r: Ran(M.More(bs, ms), c2, vs, x, b), +f: Fl.Frame, +fs: Ac.Fs(), s: Safe(bs, b, f, fs), +n: Nat, +y: Fl.Val,
  h: V.Eq(Fl.State.run(n, M.More(bs, ms), Hooked(c2, vs, x)), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y))) -> Nc.Beside.gives(bs, b, y):
  match b:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      (_, p) = r
      (+i, w) = p
      rest.gives(bs, ms, ha, hk, c, e, hs, q, f, fs, s, y, rest.if(Nat.is_le(i, n), i, n, M.More(bs, ms), Hooked(c2, vs, x), c, e, V.Hook(), Nil{}, Fl.Code.stuck{}, Fl.Val.nil{}, y, V.hook.stops(M.More(bs, ms)), {==}, w, h))

# the block of f and its cut c2
def Cutting(+bs: M.Bs(), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +c2: Fl.Code, +e: Cu.End) -> Data:
  K.P2({Fl.Block.find(bs, f) == Some{Fl.Block{g, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, {Cu.Code.cut(c, n, [0n], e) == Some{c2} : MC()})

def offer.ran(+k: Nat, +bs: M.Bs(), +cs: M.Bs(), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +x: Fl.Val, +c2: Fl.Code, +b: Nc.Beside, +u: Q.In([0n], hs), z: Cutting(bs, f, g, n, c, c2, Cu.End.call{}),
  h: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, x) == Some{b} : Wa.MB()}) -> Ran(cs, c2, vs, x, b):
  (d, t) = z
  frame.found(k, bs, cs, f, g, n, c, vs, hs, x, c2, Cu.End.call{}, b, [V.Hook()], u, d, t, h)

def offer.free(+k: Nat, +bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +x: Fl.Val, +b: Nc.Beside, h: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, x) == Some{b} : Wa.MB()}) -> Cc.Free(b):
  Cc.find.free(k, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), hs, b, h)

def fine(+k: Nat, +bs: M.Bs(), +ms: M.Bs(), +hk: V.Has.hook(M.More(bs, ms)), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +x: Fl.Val, +c2: Fl.Code, +b: Nc.Beside, +u: Q.In([0n], hs), +z: Cutting(bs, f, g, n, c, c2, Cu.End.call{}),
  +h: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, x) == Some{b} : Wa.MB()}, +w: Fl.Frame, +ws: Ac.Fs(), s: Safe(bs, b, w, ws), +m: Nat) -> V.Fine(Fl.State.run(m, M.More(bs, ms), Hooked(c2, vs, x))):
  ran.fine(bs, ms, hk, c2, vs, x, b, offer.free(k, bs, f, vs, hs, x, b, h), offer.ran(k, bs, M.More(bs, ms), f, g, n, c, vs, hs, x, c2, b, u, z, h), w, ws, s, m)

def gives(+k: Nat, +bs: M.Bs(), +ms: M.Bs(), +ha: V.Has.app(bs), +hk: V.Has.hook(M.More(bs, ms)), +f: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +x: Fl.Val, +c2: Fl.Code, +b: Nc.Beside, +u: Q.In([0n], hs), +z: Cutting(bs, f, g, n, c, c2, Cu.End.call{}),
  +h: {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, x) == Some{b} : Wa.MB()}, +w: Fl.Frame, +ws: Ac.Fs(), s: Safe(bs, b, w, ws), +m: Nat, +y: Fl.Val,
  e: V.Eq(Fl.State.run(m, M.More(bs, ms), Hooked(c2, vs, x)), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y))) -> Nc.Beside.gives(bs, b, y):
  ran.gives(bs, ms, ha, hk, c2, vs, x, b, offer.free(k, bs, f, vs, hs, x, b, h), offer.ran(k, bs, M.More(bs, ms), f, g, n, c, vs, hs, x, c2, b, u, z, h), w, ws, s, m, y, e)
