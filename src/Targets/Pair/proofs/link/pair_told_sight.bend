# STUB, NOT A PROOF: a message of a role is taken in, and main still sees the right things. link3 writes it (Told of pair_parts.bend and told of pair_sight.bend in one def)
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./roles.bend as Rk
import ./pair_parts.bend as Pp
import ./pair_sight.bend as Sh

def Told(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Type:
  @+e: Pp.Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> @+m: Ro.Tell -> @+y: X -> @-N: (Ro.Talk -> Type) -> Rk.is.role(w) -> Pp.Good(e, t, l, h, a, b) -> {I.s.runs(l, w) == True{} : Bool} ->
    Pp.Free(Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w))) -> {Ro.Due.is_kept(Pp.due(e, w), Nat.add(Ro.size(Ro.Tell.bytes(m)), Ro.Tell.size(m))) == True{} : Bool} -> Ro.Tell.is_right(~X, ~read, m, Pp.Env.r(e), Pp.leads(e, w), Pp.Env.ns(e), y, Pp.pick(w, a, b), N) -> Sh.Sight(l) ->
    Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == Ne.Entries.lend(Pp.entries(m), Ro.Talk.lent(Pp.pick(w, a, b))) : List<&2, Ro.Spot>} & Pp.Good(e, t, Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.Now.h(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Pp.put.one(w, a, v), Pp.put.two(w, b, v)) & Sh.Sight(Pp.Now.l(Pp.now(~X, ~read, m, y, L.Link.taken(l, w), h, w)))>

def told(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Told(~X, ~read):
  Unit{}
