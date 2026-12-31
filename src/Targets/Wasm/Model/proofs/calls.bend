# A call that the guard watches keeps the bytes that are not safe to write
# =======================================================================
#
# LEMMA walk.keeps: each step of a watched call keeps them (step.keeps of step.bend), so the whole call does, and all the calls inside it.
# LEMMA function.keeps: the same of Wasm.function of the pair, which runs a function that the module exports.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../Pair/Model/host.bend as H
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../impl.bend as W
import ../host.bend as Wh
import ./keep.bend as Kp
import ./still.bend as St
import ./stores.bend as So
import ./writes.bend as Wr
import ./step.bend as Se

def Fs() -> Data:
  List<&2, Ex.Wasm.Frame>

def Cs() -> Data:
  List<&2, Nat>

def Continue() -> Type:
  Fs() -> Ex.Wasm.Store -> Cs() -> W.Wasm.Call

# The shared memory of the store that a call ends with. It says nothing about the other ends, a trap for example: they stop the machine, and nobody
# reads its memory after them, since each value was copied out before. A link that lends its memory would need more here.
def Call.to(+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, c: W.Wasm.Call) -> Type:
  match c:
    case W.Wasm.Call.done{_, s2, _, _}:
      So.To(live, ix, s, s2)
    case _:
      Unit

def call.trans(c: W.Wasm.Call, -live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +s1: Ex.Wasm.Store, f: So.To(live, ix, s, s1), g: Call.to(live, ix, s1, c)) -> Call.to(live, ix, s, c):
  match c:
    case W.Wasm.Call.done{_, +s2, _, _}:
      Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s1, ix), Ex.Wasm.Store.mem(s2, ix), f, g)
    case W.Wasm.Call.trap{_, _}:
      Unit{}
    case W.Wasm.Call.exception{_, _}:
      Unit{}
    case W.Wasm.Call.out_of_stack{_, _}:
      Unit{}
    case W.Wasm.Call.not_done{}:
      Unit{}

# the address width of the memory stays
def wide.keeps(-live: H.Live, +w: Bool, m: So.MM(), m2: So.MM(), h: Kp.Keeps(live, m, m2), +wd: Wr.Wide(w, m)) -> Wr.Wide(w, m2):
  match m m2:
    case None{} None{}:
      Unit{}
    case Some{Mm.Wasm.Mem{+w1, _, _, _}} Some{Mm.Wasm.Mem{+w2, _, _, _}}:
      ((e, _), _) = h
      Equal.trans(Bool, w, w1, w2, wd, e)
    case None{} Some{+x}:
      Empty.absurd(Wr.Wide(w, Some{x}), h)
    case Some{_} None{}:
      Unit{}

# what the rest of the call does from any store that kept the bytes
def Goes(+live: H.Live, +ix: U32, +w: Bool, +s: Ex.Wasm.Store, -more: Continue()) -> Type:
  @+fs: Fs() -> @+s2: Ex.Wasm.Store -> @+cs: Cs() -> So.To(live, ix, s, s2) -> @+z: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)) -> @+wd: Wr.Wide(w, Ex.Wasm.Store.mem(s2, ix)) -> Call.to(live, ix, s, more(fs, s2, cs))

def pushed(ok: Bool, -live: H.Live, -ix: U32, -w: Bool, -s: Ex.Wasm.Store, +fs: Fs(), +s2: Ex.Wasm.Store, +cs: Cs(), -more: Continue(), k: Goes(live, ix, w, s, more), h: So.To(live, ix, s, s2), +z: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s2, ix))) ->
  Call.to(live, ix, s, W.Wasm.call.pushed(ok, fs, s2, cs, more)):
  match ok:
    case True{}:
      k(fs)(s2)(cs)(h)(z)(wd)
    case False{}:
      Unit{}

def stepped(t: Ex.Wasm.Step, callers: Fs(), -live: H.Live, -ix: U32, -w: Bool, -s: Ex.Wasm.Store, +cs: Cs(), -n: Nat, -more: Continue(), k: Goes(live, ix, w, s, more), h: So.To(live, ix, s, St.Step.store(t)),
  +z: Kp.Sized(Ex.Wasm.Store.mem(St.Step.store(t), ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(St.Step.store(t), ix))) -> Call.to(live, ix, s, W.Wasm.call.stepped(t, callers, cs, n, more)):
  match t callers:
    case Ex.Wasm.Step.next{+f, +s2} +fs:
      k(Con{f, fs})(s2)(cs)(h)(z)(wd)
    case Ex.Wasm.Step.call{+callee, +caller, +s2} +fs:
      pushed(W.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs)), live, ix, w, s, Con{callee, Con{caller, fs}}, s2, List.drop(&2, Nat, cs, 1n), more, k, h, z, wd)
    case Ex.Wasm.Step.tail{+callee, +s2} +fs:
      k(Con{callee, fs})(s2)(cs)(h)(z)(wd)
    case Ex.Wasm.Step.done{+rs, +s2} Nil{}:
      h
    case Ex.Wasm.Step.done{+rs, +s2} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      k(Con{Ex.Wasm.Frame{code, labels, results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest})(s2)(cs)(h)(z)(wd)
    case Ex.Wasm.Step.trap{_} _:
      Unit{}
    case Ex.Wasm.Step.throw{_, _} Nil{}:
      Unit{}
    case Ex.Wasm.Step.throw{+a, +s2} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      k(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results, Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest})(s2)(cs)(h)(z)(wd)

def guarded(ok: Bool, +fx: Ex.Wasm.Fixed, +f: Ex.Wasm.Frame, +callers: Fs(), +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +cs: Cs(), -n: Nat, -more: Continue(), k: Goes(live, ix, w, s, more), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +e: {Wh.Wasm.access(Wh.Wasm.Window{ix, w, lo, hi, live}, f) == ok : Bool}) -> Call.to(live, ix, s, Wh.Wasm.guarded(ok, s, Ex.Wasm.step(fx, f, s), t => W.Wasm.call.stepped(t, callers, cs, n, more))):
  match ok:
    case True{}:
      +t = Ex.Wasm.step(fx, f, s)
      +m = Ex.Wasm.Store.mem(s, ix)
      +m2 = Ex.Wasm.Store.mem(St.Step.store(t), ix)
      stepped(t, callers, live, ix, w, s, cs, n, more, k, Se.step.keeps(fx, f, s, live, ix, w, lo, hi, z, wd, e), Kp.keeps.sized(live, m, m2, Se.step.keeps(fx, f, s, live, ix, w, lo, hi, z, wd, e)), wide.keeps(live, w, m, m2, Se.step.keeps(fx, f, s, live, ix, w, lo, hi, z, wd, e), wd))
    case False{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

# LEMMA
def walk.keeps(fuel: Nat, frames: Fs(), +n: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Cs(), +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix))) ->
  Call.to(live, ix, s, W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, lo, hi, live}, fuel, n, fx, frames, s, cs)):
  match fuel frames:
    case 0n _:
      Unit{}
    case 1n+_ Nil{}:
      Unit{}
    case 1n++k Con{+f, +callers}:
      guarded(Wh.Wasm.access(Wh.Wasm.Window{ix, w, lo, hi, live}, f), fx, f, callers, live, ix, w, lo, hi, s, cs, 1n+n,
        fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, lo, hi, live}, k, 1n+n, fx, fs, s2, c),
        +fs => +s2 => +c => h => +z2 => +wd2 => call.trans(W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, lo, hi, live}, k, 1n+n, fx, fs, s2, c), live, ix, s, s2, h,
          walk.keeps(k, fs, 1n+n, fx, s2, c, live, ix, w, lo, hi, z2, wd2)),
        z, wd, {==})

def with.keeps(func: Sx.Wasm.Func, +fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +args: Wr.Vs(), +s: Ex.Wasm.Store, +cs: Cs(), +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix))) ->
  Call.to(live, ix, s, W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, lo, hi, live}, fuel, fx, q, func, args, s, cs)):
  match func:
    case Sx.Wasm.Func{_, +ls, +body}:
      pushed(W.Wasm.grants.call(cs, 1n), live, ix, w, s, [Ex.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s, List.drop(&2, Nat, cs, 1n),
        fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, lo, hi, live}, fuel, 0n, fx, fs, s2, c),
        +fs => +s2 => +c => h => +z2 => +wd2 => call.trans(W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, lo, hi, live}, fuel, 0n, fx, fs, s2, c), live, ix, s, s2, h,
          walk.keeps(fuel, fs, 0n, fx, s2, c, live, ix, w, lo, hi, z2, wd2)),
        Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z), z, wd)

# An exported function
# --------------------

# a function that gave values ran on the same module, and its last store kept the bytes
def Ran.to(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, r: Maybe<&2, W.Wasm.Invoked>) -> Type:
  match r:
    case Some{W.Wasm.Invoked.values{_, W.Wasm.Instance{fx2, s2, _}, _}}:
      {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)
    case _:
      Unit

def ran(c: W.Wasm.Call, -live: H.Live, -ix: U32, +fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, h: Call.to(live, ix, s, c)) -> Ran.to(live, ix, fx, s, Wh.Wasm.ran(W.Wasm.invoked(c, fx))):
  match c:
    case W.Wasm.Call.done{_, _, _, 0n}:
      Unit{}
    case W.Wasm.Call.done{_, _, _, 1n+_}:
      ({==}, h)
    case W.Wasm.Call.trap{_, _}:
      Unit{}
    case W.Wasm.Call.exception{_, _}:
      Unit{}
    case W.Wasm.Call.out_of_stack{_, _}:
      Unit{}
    case W.Wasm.Call.not_done{}:
      Unit{}

# LEMMA
def function.keeps(func: Maybe<&2, Sx.Wasm.Func>, +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: Wr.Vs(), +s: Ex.Wasm.Store, +cs: Cs(), +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix))) ->
  Ran.to(live, ix, fx, s, Wh.Wasm.function(Wh.Wasm.Window{ix, w, lo, hi, live}, func, fuel, fx, args, s, cs)):
  match func:
    case Some{+f}:
      ran(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, lo, hi, live}, fuel, fx, 1n, f, args, s, cs), live, ix, fx, s, with.keeps(f, fuel, fx, 1n, args, s, cs, live, ix, w, lo, hi, z, wd))
    case None{}:
      Unit{}
