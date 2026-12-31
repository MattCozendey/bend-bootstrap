# The pair of nest.bend with two machines of the host
# ===================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/raw_loop.bend as Rl
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../body.bend as Bo
import ../../../Compiler/Flow/spec.bend as Fs
import ../steps.bend as St
import ./own_law.bend as Ow

def P() -> Data:
  N.Both<I.X, I.X>

def drive(p: P(), row: List<&2, Ro.Say<T.Bytes()>>) -> Maybe<&2, H.Pulse<P()>>:
  N.Both.drive(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Live.none(), False{}, 0n, p, Ro.Says.bytes(row))

def roles(a: I.X, b: I.X) -> Tr.Tree<Maybe<&2, I.X>>:
  Tn.Tree.nat.add(~I.X, Tn.Tree.nat.add(~I.X, Tr.Tree.none{}, 0n, a), 1n, b)

# How a role of a target is a machine of the host: f is the fuel of each of its steps
def Into(~A: Data, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~into: Nat -> A -> I.X) -> Type:
  (@+f: Nat -> @+x: A -> @+a: Nat -> @+n: Nat -> {I.read(into(f)(x), a, n) == read(x)(a)(n) : Maybe<&2, T.Bytes()>}) &
  (@+l: H.Live -> @+m: Bool -> @+f: Nat -> @+x: A -> @+bs: T.Bytes() -> {I.step(l, m, into(f)(x), bs) == I.wrap(A, drive(l)(m)(f)(x)(bs), into(f)) : Maybe<&2, H.Pulse<I.X>>})

# A use of the laws with two WASM machines, since a template that nothing uses is not checked
# ------------------------------------------------------------------------------------------

def use.none(q: Fs.Prog) -> Bo.Names:
  Bo.Names{Nil{}, Nil{}}

def use.size(d: W.Wasm.Engine) -> Unit:
  Unit{}

def use.into() -> Into(~Wh.Wasm.Resident, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(f => w => I.X.wasm{f, w})):
  (+f => +x => +a => +n => {==}, +l => +m => +f => +x => +bs => {==})

def use.is_role() -> Type:
  N.Pair.is_role(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~use.size, ~use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~use.none)
