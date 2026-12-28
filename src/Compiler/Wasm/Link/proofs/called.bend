# Link: a call and what comes after it
# ====================================
#
# c1 is the run before the call, c2 the start of the function. done: when the function does
# what its result r1 says, and the code after the call does what f says of its word, then
# the two do what Native says of both. The function has the fuel p, and the caller 1 + p.
# refuse: the engine refuses the call.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./does.bend as Do

# Bounds
# ------
#
# z bounds what the call takes, b what comes after it, q what the function takes.

def into(-fx: Ex.Wasm.Fixed, -c0: R.Cfg, -c1: R.Cfg, -c2: R.Cfg, +a: Nat, +x: Nat, +q: Nat, pre: R.Goes(fx, c0, c1, a, 1n+x), st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, lq: {Nat.is_le(q, x) == True{} : Bool}) -> R.Goes(fx, c0, c2, a, q):
  R.trans(fx, c0, c1, c2, a, 1n+x, q, pre, R.wide(fx, c1, c2, 1n+x, x, 1n+x, q, R.one(fx, c1, c2, x, st), K.le.refl(1n+x), lq))

def past.le(+q: Nat, +z: Nat, +b: Nat, lq: {Nat.is_le(q, z) == True{} : Bool}) -> {Nat.is_le(Nat.add(b, q), Nat.add(z, b)) == True{} : Bool}:
  %K.add.comm(b, z) : {Nat.is_le(Nat.add(b, q), _) == True{} : Bool}
  K.le.mono(b, q, z, lq)

def past(-fx: Ex.Wasm.Fixed, -c0: R.Cfg, -c1: R.Cfg, -c2: R.Cfg, -c3: R.Cfg, +a: Nat, +z: Nat, +b: Nat, +q: Nat, pre: R.Goes(fx, c0, c1, a, 1n+Nat.add(z, b)), st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, lq: {Nat.is_le(q, z) == True{} : Bool},
  g: R.Goes(fx, c2, c3, q, 0n)) -> R.Goes(fx, c0, c3, a, b):
  +x = Nat.add(z, b)
  R.trans(fx, c0, c1, c3, a, 1n+x, b, pre, R.trans(fx, c1, c2, c3, 1n+x, x, b, R.one(fx, c1, c2, x, st),
    R.wide(fx, c2, c3, Nat.add(b, q), Nat.add(b, 0n), x, b, R.more(fx, c2, c3, q, 0n, b, g), past.le(q, z, b, lq), K.le.add(b, 0n))))

# The engine grants the call
# --------------------------

def give(+r: Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +c0: R.Cfg, +c1: R.Cfg, +c2: R.Cfg, +a: Nat, +b: Nat, +z: Nat, +q: Nat, +o: Ms.Out, +n: Nu.Nums, +fr: Do.Frames(), +callers: Do.Frames(), +cs: Do.Asks(), +cs1: Do.Asks(), +w: Nt.Wd, +s: Nt.State,
  lq: {Nat.is_le(q, z) == True{} : Bool}, pre: R.Goes(fx, c0, c1, a, 1n+Nat.add(z, b)), st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, kp: Do.Keeps(cs, cs1), x: Do.Gives(fx, c2, q, o, n, fr, cs1, w, s),
  rest: @+v: Sx.Wasm.Value -> @+gl: Pc.Values() -> @+mem: Ms.Two -> @+ds: Do.Asks() -> Sa.Val(n, w, v) -> Do.Glob(fx, n, gl, mem, s) -> Do.Does(r, 1n+p, fx, R.Cfg.returned([v], fr, Do.Store(o, gl, mem, s), ds), b, o, n, callers, ds)) ->
  Do.Does(r, 1n+p, fx, c0, a, o, n, callers, cs):
  (+v, x1) = x
  (+gl, x2) = x1
  (+mem, x3) = x2
  (+ds, x4) = x3
  (y1, x5) = x4
  (y2, x6) = x5
  (y3, g) = x6
  +c3 = R.Cfg.returned([v], fr, Do.Store(o, gl, mem, s), ds)
  Do.before(r, 1n+p, fx, c0, a, o, n, callers, cs, ds, Do.keeps.then(cs, cs1, ds, kp, y3),
    Do.step(r, 1n+p, fx, c0, c3, a, b, o, n, callers, ds, past(fx, c0, c1, c2, c3, a, z, b, q, pre, st, lq, g), rest(v, gl, mem, ds, y1, y2)))

def done.of(r1: Nt.Res, f: Nt.Wd -> Nt.State -> Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +c0: R.Cfg, +c1: R.Cfg, +c2: R.Cfg, +a: Nat, +b: Nat, +z: Nat, +q: Nat, +o: Ms.Out, +n: Nu.Nums, +fr: Do.Frames(), +callers: Do.Frames(), +cs: Do.Asks(), +cs1: Do.Asks(),
  +lq: {Nat.is_le(q, z) == True{} : Bool}, +pre: R.Goes(fx, c0, c1, a, 1n+Nat.add(z, b)), +st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, +kp: Do.Keeps(cs, cs1), +i: R.Goes(fx, c0, c2, a, q), h: Do.Does(r1, p, fx, c2, q, o, n, fr, cs1),
  rest: @+w: Nt.Wd -> @+s: Nt.State -> @+v: Sx.Wasm.Value -> @+gl: Pc.Values() -> @+mem: Ms.Two -> @+ds: Do.Asks() -> Sa.Val(n, w, v) -> Do.Glob(fx, n, gl, mem, s) -> Do.Does(f(w, s), 1n+p, fx, R.Cfg.returned([v], fr, Do.Store(o, gl, mem, s), ds), b, o, n, callers, ds)) ->
  Do.Does(Nt.Res.then(r1, f), 1n+p, fx, c0, a, o, n, callers, cs):
  match r1:
    case Nt.Res.ret{+w, +s}:
      match h:
        case Inl{x}:
          Do.any(f(w, s), 1n+p, fx, c0, a, o, n, callers, cs, Do.refuse.before(fx, c0, a, cs, cs1, kp, Do.refuse.step(fx, c0, c2, a, q, cs1, i, x)))
        case Inr{x}:
          give(f(w, s), p, fx, c0, c1, c2, a, b, z, q, o, n, fr, callers, cs, cs1, w, s, lq, pre, st, kp, x, rest(w, s))
    case Nt.Res.trap{}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c0, a, cs, cs1, kp, Do.refuse.step(fx, c0, c2, a, q, cs1, i, x))}
        case Inr{x}:
          Inr{Do.trap.step(fx, c0, c2, a, q, i, x)}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match h:
        case Inl{x}:
          Inl{Do.refuse.before(fx, c0, a, cs, cs1, kp, Do.refuse.step(fx, c0, c2, a, q, cs1, i, x))}
        case Inr{x}:
          Inr{R.long(1n+p, fx, c0, c1, a, 1n+Nat.add(z, b), pre, (%Equal.sym(R.Cfg, R.Cfg.step(fx, c1), c2, st) : {R.Cfg.is_on(R.Cfg.steps(p, fx, _)) == True{} : Bool}; x : R.Long(1n+p, fx, c1)))}

def done(+r1: Nt.Res, f: Nt.Wd -> Nt.State -> Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +c0: R.Cfg, +c1: R.Cfg, +c2: R.Cfg, +a: Nat, +b: Nat, +z: Nat, +q: Nat, +o: Ms.Out, +n: Nu.Nums, +fr: Do.Frames(), +callers: Do.Frames(), +cs: Do.Asks(), +cs1: Do.Asks(),
  +lq: {Nat.is_le(q, z) == True{} : Bool}, +pre: R.Goes(fx, c0, c1, a, 1n+Nat.add(z, b)), +st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, +kp: Do.Keeps(cs, cs1), h: Do.Does(r1, p, fx, c2, q, o, n, fr, cs1),
  rest: @+w: Nt.Wd -> @+s: Nt.State -> @+v: Sx.Wasm.Value -> @+gl: Pc.Values() -> @+mem: Ms.Two -> @+ds: Do.Asks() -> Sa.Val(n, w, v) -> Do.Glob(fx, n, gl, mem, s) -> Do.Does(f(w, s), 1n+p, fx, R.Cfg.returned([v], fr, Do.Store(o, gl, mem, s), ds), b, o, n, callers, ds)) ->
  Do.Does(Nt.Res.then(r1, f), 1n+p, fx, c0, a, o, n, callers, cs):
  done.of(r1, f, p, fx, c0, c1, c2, a, b, z, q, o, n, fr, callers, cs, cs1, lq, pre, st, kp, into(fx, c0, c1, c2, a, Nat.add(z, b), q, pre, st, K.le.trans(q, z, Nat.add(z, b), lq, K.le.add(z, b))), h, rest)

# The engine refuses it
# ---------------------

# it does not hold the frames that a program may need
def small.if(b: Bool, +cs: Do.Asks(), +k: Nat, +l: {Nat.is_le(k, Pg.Program.frames()) == True{} : Bool}, eh: {Do.Holds(cs) == b : Bool}, eg: {Wm.Wasm.grants.call(cs, k) == False{} : Bool}) -> {Do.Holds(cs) == False{} : Bool}:
  match b:
    case False{}:
      eh
    case True{}:
      K.ft({Do.Holds(cs) == False{} : Bool}, Equal.trans(Bool, True{}, Wm.Wasm.grants.call(cs, k), False{}, Equal.sym(Bool, Wm.Wasm.grants.call(cs, k), True{}, Ca.holds(cs, Pg.Program.frames(), k, eh, l)), eg))

def refuse(+r: Nt.Res, -k: Nat, -fx: Ex.Wasm.Fixed, -c0: R.Cfg, -c1: R.Cfg, +a: Nat, +x: Nat, +s: Ex.Wasm.Store, +ds: Do.Asks(), -o: Ms.Out, -n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +l: {Nat.is_le(2n+List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames()) == True{} : Bool},
  eg: {Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, callers)) == False{} : Bool}, pre: R.Goes(fx, c0, c1, a, 1n+x), st: {R.Cfg.step(fx, c1) == R.Cfg.off{R.End.refused{}, s, ds} : R.Cfg}) -> Do.Does(r, k, fx, c0, a, o, n, callers, cs):
  Do.any(r, k, fx, c0, a, o, n, callers, cs, (small.if(Do.Holds(cs), cs, 2n+List.length(&2, Ex.Wasm.Frame, callers), l, {==}, eg), (s, (ds, into(fx, c0, c1, R.Cfg.off{R.End.refused{}, s, ds}, a, x, 0n, pre, st, K.le.of_zero(x))))))

def next.if(b: Bool, +cs: Do.Asks(), e: {Do.Holds(cs) == b : Bool}) -> Do.Keeps(cs, List.drop(&2, Nat, cs, 1n)):
  match b:
    case True{}:
      Inr{Ca.holds.next(cs, Pg.Program.frames(), e)}
    case False{}:
      Inl{e}

# the engine's answers after a call
def next(+cs: Do.Asks()) -> Do.Keeps(cs, List.drop(&2, Nat, cs, 1n)):
  next.if(Do.Holds(cs), cs, {==})

# Frames
# ------

# a function of the bound d calls one of the bound x < d
def frames.next(+x: Nat, +d: Nat, +c: Nat, +m: Nat, h: {Nat.is_lt(x, d) == True{} : Bool}, g: {Nat.is_le(Nat.add(d, 1n+c), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(x, 2n+c), m) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(x, 2n+c), 1n+Nat.add(x, 1n+c), K.add.succ(x, 1n+c)) : {Nat.is_le(_, m) == True{} : Bool}
  K.le.trans(1n+Nat.add(x, 1n+c), Nat.add(d, 1n+c), m, (%K.add.comm(1n+c, 1n+x) : {Nat.is_le(_, Nat.add(d, 1n+c)) == True{} : Bool}; %K.add.comm(1n+c, d) : {Nat.is_le(Nat.add(1n+c, 1n+x), _) == True{} : Bool}; K.le.mono(1n+c, 1n+x, d, K.lt.le(x, d, h)) : {Nat.is_le(1n+Nat.add(x, 1n+c), Nat.add(d, 1n+c)) == True{} : Bool}), g)

# and goes on with one of the bound x <= d
def frames.same(+x: Nat, +d: Nat, +c: Nat, +m: Nat, h: {Nat.is_le(x, d) == True{} : Bool}, g: {Nat.is_le(Nat.add(d, 1n+c), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(x, 1n+c), m) == True{} : Bool}:
  K.le.trans(Nat.add(x, 1n+c), Nat.add(d, 1n+c), m, (%K.add.comm(1n+c, x) : {Nat.is_le(_, Nat.add(d, 1n+c)) == True{} : Bool}; %K.add.comm(1n+c, d) : {Nat.is_le(Nat.add(1n+c, x), _) == True{} : Bool}; K.le.mono(1n+c, x, d, h) : {Nat.is_le(Nat.add(x, 1n+c), Nat.add(d, 1n+c)) == True{} : Bool}), g)

def frames.few(+x: Nat, +c: Nat, +m: Nat, h: {Nat.is_le(Nat.add(x, 2n+c), m) == True{} : Bool}) -> {Nat.is_le(2n+c, m) == True{} : Bool}:
  K.le.trans(2n+c, Nat.add(x, 2n+c), m, Co.add.r(x, 2n+c), h)

# A tail call
# -----------

def tail.of(r: Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +c0: R.Cfg, +c1: R.Cfg, +c2: R.Cfg, +a: Nat, +x: Nat, +q: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(),
  pre: R.Goes(fx, c0, c1, a, 1n+x), st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, i: R.Goes(fx, c0, c2, a, q), h: Do.Does(r, p, fx, c2, q, o, n, callers, cs)) -> Do.Does(r, 1n+p, fx, c0, a, o, n, callers, cs):
  match r:
    case Nt.Res.ret{+w, +s}:
      Do.ret.step(fx, c0, c2, a, q, o, n, callers, cs, w, s, i, h)
    case Nt.Res.trap{}:
      Do.traps.step(fx, c0, c2, a, q, cs, i, h)
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match h:
        case Inl{y}:
          Inl{Do.refuse.step(fx, c0, c2, a, q, cs, i, y)}
        case Inr{y}:
          Inr{R.long(1n+p, fx, c0, c1, a, 1n+x, pre, (%Equal.sym(R.Cfg, R.Cfg.step(fx, c1), c2, st) : {R.Cfg.is_on(R.Cfg.steps(p, fx, _)) == True{} : Bool}; y : R.Long(1n+p, fx, c1)))}

# the next function has the fuel p, and gives its result to the same caller
def tail(+r: Nt.Res, +p: Nat, +fx: Ex.Wasm.Fixed, +c0: R.Cfg, +c1: R.Cfg, +c2: R.Cfg, +a: Nat, +x: Nat, +q: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(),
  +pre: R.Goes(fx, c0, c1, a, 1n+x), +st: {R.Cfg.step(fx, c1) == c2 : R.Cfg}, +lq: {Nat.is_le(q, x) == True{} : Bool}, h: Do.Does(r, p, fx, c2, q, o, n, callers, cs)) -> Do.Does(r, 1n+p, fx, c0, a, o, n, callers, cs):
  tail.of(r, p, fx, c0, c1, c2, a, x, q, o, n, callers, cs, pre, st, into(fx, c0, c1, c2, a, x, q, pre, st, lq), h)
