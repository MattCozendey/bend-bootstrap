# The premises of raw_loop.bend for the machines of the pair and for the links that ship
# ======================================================================================
#
# LEMMA is_free: a guard that forbids nothing changes no step of X, which is a resident WASM machine or a resident SPIR-V machine.
# LEMMA copies: each route of the links that ship copies, since their reach is never in both ways. This is a property of the choice of the
# links, not of the machines: a link with the reach between or always is not of this kind. real_ships.bend says that steps.bend starts
# with these links.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../Wasm/Model/host.bend as W
import ../../Wasm/Model/proofs/free.bend as Wf
import ../../Spirv/Model/host.bend as S
import ../../Spirv/Model/proofs/free.bend as Sf
import ../Model/host.bend as H
import ../Model/raw_loop.bend as Rl
import ../control.bend as Ct
import ../instances.bend as I


def step.same(x: I.X, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +i: T.Bytes(), safe: @+a: Nat -> @+n: Nat -> {H.Live.safe(H.Live{k, t, ps}, a, n) == True{} : Bool}) -> {I.step(H.Live{k, t, ps}, False{}, x, i) == I.step(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, False{}, x, i) : Maybe<&2, H.Pulse<I.X>>}:
  match x:
    case I.X.wasm{+f, +w}:
      Equal.cong(Maybe<&2, H.Pulse<W.Wasm.Resident>>, Maybe<&2, H.Pulse<I.X>>, z => I.wrap(~W.Wasm.Resident, z, y => I.X.wasm{f, y}), W.Wasm.drive(H.Live{k, t, ps}, False{}, f, w, i), W.Wasm.drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, False{}, f, w, i), Wf.drive.is_free(k, t, ps, False{}, f, w, i, safe))
    case I.X.spirv{+f, +s}:
      Equal.cong(Maybe<&2, H.Pulse<S.Spirv.Resident>>, Maybe<&2, H.Pulse<I.X>>, z => I.wrap(~S.Spirv.Resident, z, y => I.X.spirv{f, y}), S.Spirv.drive(H.Live{k, t, ps}, S.Spirv.Window.local{}, f, s, i), S.Spirv.drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, S.Spirv.Window.local{}, f, s, i), Sf.drive.is_free(k, t, ps, S.Spirv.Window.local{}, f, s, i, safe))

# LEMMA
def is_free() -> Rl.Drive.is_free(I.X, I.step):
  +k => +t => +ps => +x => +i => safe => step.same(x, k, t, ps, i, safe)

# the links of the coordinator that ships
def links() -> Ct.Links():
  Ct.Links.pair(R.Links{R.Reach.never{}, R.Reach.never{}})

# LEMMA
def copies() -> Rl.Links.are_copies(links()):
  # the row of 0 has the route to 1, and the row of 1 the route to 0
  (((Unit{}, ((({==}, Unit{}), (Unit{}, Unit{})), Unit{})), Unit{}), ((((({==}, Unit{}), (Unit{}, Unit{})), Unit{}), (Unit{}, Unit{})), Unit{}))
