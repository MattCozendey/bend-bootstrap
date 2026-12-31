import Base
import ./Model/host.bend as H
import ../shared/target.bend as T
import ../shared/outcome.bend as O
import ../Wasm/Model/host.bend as W
import ../Spirv/Model/host.bend as S
import ./Model/bind.bend as B
import ./storage.bend as M

type X is Data:
  X.wasm{fuel: Nat, w: W.Wasm.Resident}
  X.spirv{fuel: Nat, s: S.Spirv.Resident}

def read(x: X, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case X.wasm{_, w}: W.Wasm.read(w, a, n)
    case X.spirv{_, s}: S.Spirv.read(s, a, n)

def wrap(~A: Data, p: Maybe<&2, H.Pulse<A>>, f: A -> X) -> Maybe<&2, H.Pulse<X>>:
  match p:
    case None{}: None{}
    case Some{H.Pulse.reply{x, bs}}: Some{H.Pulse.reply{f(x), bs}}
    case Some{H.Pulse.end{x, o}}: Some{H.Pulse.end{f(x), o}}

def step(live: H.Live, mapped: Bool, x: X, bs: T.Bytes()) -> Maybe<&2, H.Pulse<X>>:
  match x:
    case X.wasm{+f, w}:
      wrap(~W.Wasm.Resident, W.Wasm.drive(live, mapped, f, w, bs), y => X.wasm{f, y})
    case X.spirv{+f, s}:
      window = Bool.pick(S.Spirv.Window, mapped, S.Spirv.Window.request{}, S.Spirv.Window.local{})
      wrap(~S.Spirv.Resident, S.Spirv.drive(live, window, f, s, bs), y => X.spirv{f, y})

def drive(e: B.E(~X), k: Nat, live: H.Live, mapped: Bool, x: X, bs: T.Bytes()) -> Maybe<&2, H.Pulse<X>>:
  step(live, mapped, x, bs)

def restore(x: X, i: T.Bytes(), rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>) -> O.Outcome:
  match x:
    case X.wasm{f, W.Wasm.Resident.new{w, d}}: W.Wasm.restore(f, w, i, rs, d, saved)
    case X.spirv{f, S.Spirv.Resident.new{w, d}}: S.Spirv.restore(f, w, i, rs, d, saved)
    case _: O.Outcome.unsupported{}

def run(~State: Data, ~next: State -> H.Answer -> H.Action<State>, fuel: Nat, e: B.E(~X), action: H.Action<State>) -> O.Outcome:
  B.run(~X, ~read, ~drive, ~restore, ~State, ~next, fuel, e, action)
