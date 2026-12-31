# The two laws of raw_loop.bend for the machines of the pair
# ==========================================================
#
# FACTS any.is_loop, any.falls: for each coordinator, on the machines X. One premise stays: the links copy.
# FACTS is_loop, falls: with the links that ship. No premise about a machine or a link stays. What stays is on the side of the user:
# the fuel f of the loop is enough for it to end, the raw host has twice that fuel, and the end o of the module is one of the limits.

import Base
import ../../../Shared/tree.bend as Tr
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/follows.bend as F
import ../Model/raw_loop.bend as Rl
import ../instances.bend as I
import ../low.bend as Lo
import ../Model/raw_fall.bend as Rf
import ./low_host.bend as Ho
import ./low_limit.bend as Li
import ./own_links.bend as Re


# the run of the loop, within f requests
def by_loop(~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +act: H.Action<C>, +vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Rl.by_loop(~I.X, ~I.read, ~I.step, ~I.restore, ~C, ~next, f, roles, x, i, rs, Re.links(), act, vs)

# the run of the raw host with the operations of low.bend, within g rounds
def by_raw(~C: Data, ~next: C -> H.Answer -> H.Action<C>, +g: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +act: H.Action<C>, +vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Rl.by_raw(~I.X, ~I.read, ~I.step, ~I.restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), g, roles, x, i, rs, Re.links(), act, vs)

# the same, where the module of the coordinator ends with o after n inputs
def by_cut(~C: Data, ~next: C -> H.Answer -> H.Action<C>, +g: Nat, +n: Nat, +o: Oc.Outcome, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +act: H.Action<C>, +vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Raw.Raw.session(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), g, F.Cut{n, o, Lo.Low.start(~C, act, Re.links())}, Raw.Raw.Plan{roles, x, i, rs}, vs)

def any.is_loop(~C: Data, ~next: C -> H.Answer -> H.Action<C>) ->
  Rl.Session.is_loop(~I.X, ~I.read, ~I.step, ~Re.is_free(), ~I.restore, ~C, ~next, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next)):
  Ho.low.is_loop(~I.X, ~I.read, ~I.step, ~Re.is_free(), ~I.restore, ~C, ~next)

def any.falls(~C: Data, ~next: C -> H.Answer -> H.Action<C>) ->
  Rf.Fall.is_loop(~I.X, ~I.read, ~I.step, ~Re.is_free(), ~I.restore, ~C, ~next, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next)):
  Li.low.falls(~I.X, ~I.read, ~I.step, ~Re.is_free(), ~I.restore, ~C, ~next)

# FACT
def is_loop(~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +act: H.Action<C>, +vs: List<&2, Raw.Raw.Seen>) ->
  ((@+f: Nat -> @+g: Nat -> {Nat.is_le(Nat.add(f, f), g) == True{} : Bool} -> {Rl.is_done(by_loop(~C, ~next, f, roles, x, i, rs, act, vs)) == True{} : Bool} -> {by_raw(~C, ~next, g, roles, x, i, rs, act, vs) == by_loop(~C, ~next, f, roles, x, i, rs, act, vs) : Oc.Outcome}) &
    (@+g: Nat -> Sigma<Nat, f => {by_raw(~C, ~next, g, roles, x, i, rs, act, vs) == by_loop(~C, ~next, f, roles, x, i, rs, act, vs) : Oc.Outcome}>)):
  any.is_loop(~C, ~next)(roles)(x)(i)(rs)(Re.links())(act)(vs)(Re.copies())

# FACT
def falls(~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +act: H.Action<C>, +vs: List<&2, Raw.Raw.Seen>, +n: Nat, +o: Oc.Outcome, +limit: {Rf.is_limit(o) == True{} : Bool}, +g: Nat) ->
  Sigma<Nat, f => Either<{by_cut(~C, ~next, g, n, o, roles, x, i, rs, act, vs) == by_loop(~C, ~next, f, roles, x, i, rs, act, vs) : Oc.Outcome},
    {by_cut(~C, ~next, g, n, o, roles, x, i, rs, act, vs) == Rf.fall(~I.X, ~I.restore, x, i, rs, Rf.sent(~I.X, Rf.reached(~I.X, ~I.read, ~I.step, ~I.restore, ~C, ~next, f, roles, x, i, rs, Re.links(), act, vs))) : Oc.Outcome}>>:
  any.falls(~C, ~next)(roles)(x)(i)(rs)(Re.links())(act)(vs)(Re.copies())(n)(o)(limit)(g)

# A use with a small coordinator, since a template that nothing uses is not checked
# ---------------------------------------------------------------------------------

def small.next(c: Nat, a: H.Answer) -> H.Action<Nat>:
  match c:
    case 0n: H.Action.done{a}
    case 1n+p: H.Action.send{p, H.Request.initial{}}

def small.is_loop(+roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +act: H.Action<Nat>, +vs: List<&2, Raw.Raw.Seen>) ->
  ((@+f: Nat -> @+g: Nat -> {Nat.is_le(Nat.add(f, f), g) == True{} : Bool} -> {Rl.is_done(by_loop(~Nat, ~small.next, f, roles, x, i, rs, act, vs)) == True{} : Bool} -> {by_raw(~Nat, ~small.next, g, roles, x, i, rs, act, vs) == by_loop(~Nat, ~small.next, f, roles, x, i, rs, act, vs) : Oc.Outcome}) &
    (@+g: Nat -> Sigma<Nat, f => {by_raw(~Nat, ~small.next, g, roles, x, i, rs, act, vs) == by_loop(~Nat, ~small.next, f, roles, x, i, rs, act, vs) : Oc.Outcome}>)):
  is_loop(~Nat, ~small.next, roles, x, i, rs, act, vs)

def small.falls(+roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +act: H.Action<Nat>, +vs: List<&2, Raw.Raw.Seen>, +n: Nat, +o: Oc.Outcome, +limit: {Rf.is_limit(o) == True{} : Bool}, +g: Nat) ->
  Sigma<Nat, f => Either<{by_cut(~Nat, ~small.next, g, n, o, roles, x, i, rs, act, vs) == by_loop(~Nat, ~small.next, f, roles, x, i, rs, act, vs) : Oc.Outcome},
    {by_cut(~Nat, ~small.next, g, n, o, roles, x, i, rs, act, vs) == Rf.fall(~I.X, ~I.restore, x, i, rs, Rf.sent(~I.X, Rf.reached(~I.X, ~I.read, ~I.step, ~I.restore, ~Nat, ~small.next, f, roles, x, i, rs, Re.links(), act, vs))) : Oc.Outcome}>>:
  falls(~Nat, ~small.next, roles, x, i, rs, act, vs, n, o, limit, g)
