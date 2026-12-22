# Link: a run of code does what Native says
# =========================================
#
# Does(r, k, fx, c, a, ...): the run from the configuration c does what the result r of
# Native says, in at most a steps; or the engine refuses a call. k is the fuel of Native:
# when that is not enough, the run takes more than k steps too.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/run.bend as R
import ../../shared/wasm/step.bend as S
import ../../shared/wasm/memstep.bend as Ms
import ../../shared/wasm/grow.bend as Gw
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa

def Frames() -> Data:
  List<&2, Ex.Wasm.Frame>

def Asks() -> Data:
  List<&2, Nat>

# The engine's answers
# --------------------

# whether an engine with the answers cs holds as many frames as a program may need
def Holds(cs: Asks()) -> Bool:
  Wm.Wasm.holds(cs, Pg.Program.frames())

# when it does with the answers cs, it does with ds, which are left of them
def Keeps(+cs: Asks(), +ds: Asks()) -> Data:
  Either<&2, &2, {Holds(cs) == False{} : Bool}, {Holds(ds) == True{} : Bool}>

def keeps.if(b: Bool, +cs: Asks(), e: {Holds(cs) == b : Bool}) -> Keeps(cs, cs):
  match b:
    case True{}:
      Inr{e}
    case False{}:
      Inl{e}

def keeps.same(+cs: Asks()) -> Keeps(cs, cs):
  keeps.if(Holds(cs), cs, {==})

def keeps.then(+cs: Asks(), +ds: Asks(), +es: Asks(), p: Keeps(cs, ds), q: Keeps(ds, es)) -> Keeps(cs, es):
  match p q:
    case Inl{a} _:
      Inl{a}
    case Inr{_} Inr{b}:
      Inr{b}
    case Inr{+a} Inl{+b}:
      K.ft(Keeps(cs, es), Equal.trans(Bool, True{}, Holds(ds), False{}, Equal.sym(Bool, Holds(ds), True{}, a), b))

# an engine that does not hold them later did not hold them before
def keeps.not(+cs: Asks(), +ds: Asks(), p: Keeps(cs, ds), +h: {Holds(ds) == False{} : Bool}) -> {Holds(cs) == False{} : Bool}:
  match p:
    case Inl{a}:
      a
    case Inr{+b}:
      K.ft({Holds(cs) == False{} : Bool}, Equal.trans(Bool, True{}, Holds(ds), False{}, Equal.sym(Bool, Holds(ds), True{}, b), h))

# The state between functions
# ---------------------------

# the program has 8 registers, and max is the most pages that the engine may give
def Fixed(-fx: Ex.Wasm.Fixed, -gs: Sa.Wds(), -max: Nat) -> Data:
  K.P2({max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, {Sa.Len(gs) == 8n : Nat})

# the registers are the globals, and the words of the memory are there
def Glob(-fx: Ex.Wasm.Fixed, +n: Nu.Nums, +gl: Pc.Values(), +mem: Mm.Wasm.Bytes, s: Nt.State) -> Data:
  match s:
    case Nt.State{+m, +gs, +pages, +max, _}:
      K.P2(Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n), K.P2(Sa.Mems(m, 0n, mem, n), K.P2(Sa.InMem(m, 0n, pages),
        K.P2({Nat.is_le(pages, max) == True{} : Bool}, Fixed(fx, gs, max)))))

# the store of the module, with the globals gl and the memory mem
def Store(o: Ms.Out, gl: Pc.Values(), mem: Mm.Wasm.Bytes, s: Nt.State) -> Ex.Wasm.Store:
  match s:
    case Nt.State{_, _, pages, _, oks}:
      Ms.St(o, gl, pages, mem, oks)

# Results
# -------

# the engine refuses a call
def Refuse(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, +cs: Asks()) -> Data:
  K.P2({Holds(cs) == False{} : Bool}, Sigma<&2, &2, Ex.Wasm.Store, s => Sigma<&2, &2, Asks(), ds => R.Goes(fx, c, R.Cfg.off{R.End.refused{}, s, ds}, a, 0n)>>)

def Trap(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat) -> Data:
  Sigma<&2, &2, Ex.Wasm.Store, s => Sigma<&2, &2, Asks(), ds => R.Goes(fx, c, R.Cfg.off{R.End.trap{}, s, ds}, a, 0n)>>

# the caller gets the word w, in the state s
def Gives(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, +n: Nu.Nums, -callers: Frames(), +cs: Asks(), +w: Nt.Wd, +s: Nt.State) -> Data:
  Sigma<&2, &2, Sx.Wasm.Value, v => Sigma<&2, &2, Pc.Values(), gl => Sigma<&2, &2, Mm.Wasm.Bytes, mem => Sigma<&2, &2, Asks(), ds =>
    K.P2(Sa.Val(n, w, v), K.P2(Glob(fx, n, gl, mem, s), K.P2(Keeps(cs, ds), R.Goes(fx, c, R.Cfg.returned([v], callers, Store(o, gl, mem, s), ds), a, 0n))))>>>>

def Does(r: Nt.Res, +k: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, +n: Nu.Nums, -callers: Frames(), +cs: Asks()) -> Data:
  match r:
    case Nt.Res.ret{+w, +s}:
      Either<&2, &2, Refuse(fx, c, a, cs), Gives(fx, c, a, o, n, callers, cs, w, s)>
    case Nt.Res.trap{}:
      Either<&2, &2, Refuse(fx, c, a, cs), Trap(fx, c, a)>
    case Nt.Res.wrong{}:
      Unit
    case Nt.Res.more{}:
      Either<&2, &2, Refuse(fx, c, a, cs), R.Long(k, fx, c)>

# Some steps before
# -----------------

def refuse.step(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -d: R.Cfg, +a: Nat, +b: Nat, +cs: Asks(), g: R.Goes(fx, c, d, a, b), h: Refuse(fx, d, b, cs)) -> Refuse(fx, c, a, cs):
  (x, h1) = h
  (+s, h2) = h1
  (+ds, h3) = h2
  (x, (s, (ds, R.trans(fx, c, d, R.Cfg.off{R.End.refused{}, s, ds}, a, b, 0n, g, h3))))

def trap.step(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -d: R.Cfg, +a: Nat, +b: Nat, g: R.Goes(fx, c, d, a, b), h: Trap(fx, d, b)) -> Trap(fx, c, a):
  (+s, h2) = h
  (+ds, h3) = h2
  (s, (ds, R.trans(fx, c, d, R.Cfg.off{R.End.trap{}, s, ds}, a, b, 0n, g, h3)))

def gives.step(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -d: R.Cfg, +a: Nat, +b: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Frames(), +cs: Asks(), +w: Nt.Wd, +s: Nt.State, g: R.Goes(fx, c, d, a, b), h: Gives(fx, d, b, o, n, callers, cs, w, s)) -> Gives(fx, c, a, o, n, callers, cs, w, s):
  (+v, h1) = h
  (+gl, h2) = h1
  (+mem, h3) = h2
  (+ds, h4) = h3
  (x, h5) = h4
  (y, h6) = h5
  (z, h7) = h6
  (v, (gl, (mem, (ds, (x, (y, (z, R.trans(fx, c, d, R.Cfg.returned([v], callers, Store(o, gl, mem, s), ds), a, b, 0n, g, h7))))))))

def ret.step(+fx: Ex.Wasm.Fixed, +c: R.Cfg, +d: R.Cfg, +a: Nat, +b: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Frames(), +cs: Asks(), +w: Nt.Wd, +s: Nt.State, g: R.Goes(fx, c, d, a, b), h: Either<&2, &2, Refuse(fx, d, b, cs), Gives(fx, d, b, o, n, callers, cs, w, s)>) ->
  Either<&2, &2, Refuse(fx, c, a, cs), Gives(fx, c, a, o, n, callers, cs, w, s)>:
  match h:
    case Inl{x}:
      Inl{refuse.step(fx, c, d, a, b, cs, g, x)}
    case Inr{x}:
      Inr{gives.step(fx, c, d, a, b, o, n, callers, cs, w, s, g, x)}

def traps.step(+fx: Ex.Wasm.Fixed, +c: R.Cfg, +d: R.Cfg, +a: Nat, +b: Nat, +cs: Asks(), g: R.Goes(fx, c, d, a, b), h: Either<&2, &2, Refuse(fx, d, b, cs), Trap(fx, d, b)>) -> Either<&2, &2, Refuse(fx, c, a, cs), Trap(fx, c, a)>:
  match h:
    case Inl{x}:
      Inl{refuse.step(fx, c, d, a, b, cs, g, x)}
    case Inr{x}:
      Inr{trap.step(fx, c, d, a, b, g, x)}

def more.step(+k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +d: R.Cfg, +a: Nat, +b: Nat, +cs: Asks(), g: R.Goes(fx, c, d, a, b), h: Either<&2, &2, Refuse(fx, d, b, cs), R.Long(k, fx, d)>) -> Either<&2, &2, Refuse(fx, c, a, cs), R.Long(k, fx, c)>:
  match h:
    case Inl{x}:
      Inl{refuse.step(fx, c, d, a, b, cs, g, x)}
    case Inr{x}:
      Inr{R.long(k, fx, c, d, a, b, g, x)}

def step(r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +d: R.Cfg, +a: Nat, +b: Nat, +o: Ms.Out, +n: Nu.Nums, +callers: Frames(), +cs: Asks(), g: R.Goes(fx, c, d, a, b), h: Does(r, k, fx, d, b, o, n, callers, cs)) -> Does(r, k, fx, c, a, o, n, callers, cs):
  match r:
    case Nt.Res.ret{+w, +s}:
      ret.step(fx, c, d, a, b, o, n, callers, cs, w, s, g, h)
    case Nt.Res.trap{}:
      traps.step(fx, c, d, a, b, cs, g, h)
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      more.step(k, fx, c, d, a, b, cs, g, h)

# The engine's answers left
# -------------------------

# an engine that refuses a call does what any result says
def any(r: Nt.Res, -k: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, -n: Nu.Nums, -callers: Frames(), -cs: Asks(), h: Refuse(fx, c, a, cs)) -> Does(r, k, fx, c, a, o, n, callers, cs):
  match r:
    case Nt.Res.ret{_, _}:
      Inl{h}
    case Nt.Res.trap{}:
      Inl{h}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Inl{h}

def refuse.before(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, +cs: Asks(), +ds: Asks(), p: Keeps(cs, ds), h: Refuse(fx, c, a, ds)) -> Refuse(fx, c, a, cs):
  (x, y) = h
  (keeps.not(cs, ds, p, x), y)

def gives.before(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, -n: Nu.Nums, -callers: Frames(), +cs: Asks(), +ds: Asks(), -w: Nt.Wd, -s: Nt.State, p: Keeps(cs, ds), h: Gives(fx, c, a, o, n, callers, ds, w, s)) -> Gives(fx, c, a, o, n, callers, cs, w, s):
  (+v, h1) = h
  (+gl, h2) = h1
  (+mem, h3) = h2
  (+es, h4) = h3
  (x, h5) = h4
  (y, h6) = h5
  (q, z) = h6
  (v, (gl, (mem, (es, (x, (y, (keeps.then(cs, ds, es, p, q), z)))))))

# ds are the answers of cs that are left
def before(r: Nt.Res, -k: Nat, -fx: Ex.Wasm.Fixed, -c: R.Cfg, -a: Nat, -o: Ms.Out, -n: Nu.Nums, -callers: Frames(), +cs: Asks(), +ds: Asks(), p: Keeps(cs, ds), h: Does(r, k, fx, c, a, o, n, callers, ds)) -> Does(r, k, fx, c, a, o, n, callers, cs):
  match r:
    case Nt.Res.ret{+w, +s}:
      match h:
        case Inl{x}:
          Inl{refuse.before(fx, c, a, cs, ds, p, x)}
        case Inr{x}:
          Inr{gives.before(fx, c, a, o, n, callers, cs, ds, w, s, p, x)}
    case Nt.Res.trap{}:
      match h:
        case Inl{x}:
          Inl{refuse.before(fx, c, a, cs, ds, p, x)}
        case Inr{x}:
          Inr{x}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      match h:
        case Inl{x}:
          Inl{refuse.before(fx, c, a, cs, ds, p, x)}
        case Inr{x}:
          Inr{x}
