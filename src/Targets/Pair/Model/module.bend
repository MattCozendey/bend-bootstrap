# The coordinator that ships: a WASM module, and its session in the model of WASM one turn at a time
# ==================================================================================================
#
# It runs alone on a machine of its own, as each other module does (Wasm.run_session), and shares no memory with the roles.

import Base
import ../../Wasm/Model/impl.bend as W
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ./host.bend as H

# before its first input: the fuel, the bytes of the module and its engine. Between two inputs: what is left of the fuel, and
# the instance
type Module is Data:
  Module.new{f: Nat, w: T.Bytes(), e: W.Wasm.Engine}
  Module.live{f: Nat, x: W.Wasm.Instance}
  Module.over{}

def Module.said(t: W.Wasm.Turn) -> H.Pulse<Module>:
  match t:
    case W.Wasm.Turn.effect{q, x, left}: H.Pulse.reply{Module.live{left, x}, q}
    case other: H.Pulse.end{Module.over{}, W.Wasm.run_session.turn(Nil{}, other)}

def Module.enter(ok: Bool, f: Nat, x: W.Wasm.Instance, a: T.Bytes()) -> H.Pulse<Module>:
  match ok:
    case True{}: Module.said(W.Wasm.turn(f, x, a))
    case False{}: H.Pulse.end{Module.over{}, Oc.Outcome.unsupported{}}

def Module.made(f: Nat, m: W.Wasm.Made, a: T.Bytes()) -> H.Pulse<Module>:
  match m:
    case W.Wasm.Made.instance{+x, used}: Module.enter(W.Wasm.run.is_host(x), Nat.sub(f, used), x, a)
    case other: H.Pulse.end{Module.over{}, W.Wasm.run_session.made(f, other, a, Nil{})}

def Module.next(m: Module, a: T.Bytes()) -> H.Pulse<Module>:
  match m:
    case Module.new{+f, w, e}: Module.made(f, W.Wasm.instantiate(f, w, e), a)
    case Module.live{f, x}: Module.said(W.Wasm.turn(f, x, a))
    case Module.over{}: H.Pulse.end{Module.over{}, Oc.Outcome.unsupported{}}
