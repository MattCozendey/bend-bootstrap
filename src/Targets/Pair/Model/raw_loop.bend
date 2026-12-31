# The real host of a pair does what the loop of host.bend says
# ============================================================
#
# Raw.session is the host that only does raw work (raw.bend). Bi.run is the loop of host.bend with the storage of bind.bend.
# next is the coordinator, over the requests of host.bend. low is the program that runs on the machine of the coordinator: it holds
# next, does the tables of storage.bend with handles in place of bytes, and sends raw operations.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ./host.bend as H
import ./raw.bend as Raw
import ./bind.bend as Bi
import ../control.bend as C
import ../storage.bend as M

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# PREMISE 1, owed by the machine: a guard that forbids nothing changes no step
def Drive.is_free(-X: Data, -drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>) -> Type:
  @+k: Nat -> @+t: H.Regions() -> @+ps: H.Ports() -> @+x: X -> @+i: T.Bytes() ->
    (@+a: Nat -> @+n: Nat -> {H.Live.safe(H.Live{k, t, ps}, a, n) == True{} : Bool}) ->
    {drive(H.Live{k, t, ps})(False{})(x)(i) == drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})(False{})(x)(i) : Maybe<&2, H.Pulse<X>>}

# PREMISE 2, owed by the targets, since they give the reach never: each route that the links give copies
def Links.are_copies(ls: C.Links()) -> Data:
  Ta.All(Tr.Tree<Maybe<&2, R.Reach>>, C.Routes.of(ls, Tr.Tree.none{}), a => row => Ta.All(R.Reach, row, b => r => {r == R.Reach.never{} : R.Reach}))

def Seen.fate(vs: List<&2, Raw.Raw.Seen>) -> List<&2, Bool>:
  match vs:
    case Nil{}: Nil{}
    case Con{Raw.Raw.Seen{yes, _}, rest}: Con{yes, Seen.fate(rest)}

def is_done(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.not_done{}: False{}
    case _: True{}

def by_raw(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~S: Data,
  ~begin: H.Action<C> -> C.Links() -> S, ~low: S -> T.Bytes() -> H.Pulse<S>,
  g: Nat, roles: Tr.Tree<Maybe<&2, X>>, x: X, i: T.Bytes(), rs: List<&2, T.Bytes()>, ls: C.Links(), action: H.Action<C>, vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Raw.Raw.session(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~low, g, begin(action)(ls), Raw.Raw.Plan{roles, x, i, rs}, vs)

def by_loop(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>,
  f: Nat, roles: Tr.Tree<Maybe<&2, X>>, x: X, i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: C.Links(), action: H.Action<C>, vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Bi.run(~X, ~read, ~(e => k => l => m => y => bs => drive(l)(m)(y)(bs)), ~restore,
    ~C, ~next, f, M.prepare(~X, ~T.Bytes(), roles, ls, Seen.fate(vs), x, i, rs), action)

# THE STATEMENT, for each kind of machine and each coordinator.
# First half: when the loop ends within f requests, the host ends in the same way, and it needs at most two rounds for a request.
# They are enough: an empty message goes out only after 1,000 requests that sent nothing, and the operations that still wait at the end take one round.
# Second half: whatever the host does, at each number of rounds, the loop does it at some number of requests.
def Session.is_loop(~X: Data, ~read: X -> Nat -> Nat -> MB(), ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~free: Drive.is_free(X, drive), ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~S: Data,
  ~begin: H.Action<C> -> C.Links() -> S, ~low: S -> T.Bytes() -> H.Pulse<S>) -> Type:
  @+roles: Tr.Tree<Maybe<&2, X>> -> @+x: X -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+ls: C.Links() -> @+action: H.Action<C> -> @+vs: List<&2, Raw.Raw.Seen> ->
  @+copies: Links.are_copies(ls) ->
    (@+f: Nat -> @+g: Nat -> {Nat.is_le(Nat.add(f, f), g) == True{} : Bool} ->
      {is_done(by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, f, roles, x, i, rs, ls, action, vs)) == True{} : Bool} ->
      {by_raw(~X, ~read, ~drive, ~restore, ~C, ~S, ~begin, ~low, g, roles, x, i, rs, ls, action, vs)
        == by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, f, roles, x, i, rs, ls, action, vs) : Oc.Outcome}) &
    (@+g: Nat -> Sigma<Nat, f => {by_raw(~X, ~read, ~drive, ~restore, ~C, ~S, ~begin, ~low, g, roles, x, i, rs, ls, action, vs)
        == by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, f, roles, x, i, rs, ls, action, vs) : Oc.Outcome}>)
