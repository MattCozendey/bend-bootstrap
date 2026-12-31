# What the law of a pair needs of the loop of its coordinator
# ===========================================================
#
# Three facts on the loop (own_law.bend) for the programs a and b of the roles, and one on the ordinary program. right_top.bend makes the law of
# ../right.bend from them. Nothing here is proven. right: how the loop ends. asks: what the user has seen by each request of the loop, at its end or
# not. ends: one number of requests and one fuel for all drivers of a size. more: a session that ended does so with more fuel, too.

import Base
import ../../../Session/impl.bend as Sn
import ../../../Shared/tree.bend as Tr
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../Model/raw_fall.bend as Rfa
import ../Model/raw_loop.bend as Rl
import ../instances.bend as I
import ../steps.bend as St
import ../top.bend as To
import ../right.bend as R
import ./own_law.bend as Ow
import ./own_links.bend as Re
import ./right_facts.bend as Rf

def Ordinary(+f: Nat, w: T.Bytes(), e: W.Wasm.Engine) -> I.X:
  I.X.wasm{f, Wh.Wasm.Resident.new{w, e}}

def Engine.of(~H: Data, d: R.Driver<H>) -> W.Wasm.Engine:
  match d:
    case R.Driver{e, _, _, _, _}: e

def Roles(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, a: T.Bytes(), b: T.Bytes(), d: R.Driver<H>) -> Tr.Tree<Maybe<&2, I.X>>:
  match d:
    case R.Driver{_, m, h, _, _}: R.roles(I.X.wasm{f, Wh.Wasm.resident(a, m)}, machine(f)(b)(h))

# the end of the loop within g requests. f: the fuel of each step, and of the ordinary program w
def Loop(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, w: T.Bytes(), a: T.Bytes(), b: T.Bytes(), +f: Nat, g: Nat, i: T.Bytes(), rs: Rf.Bs(), +d: R.Driver<H>) -> Oc.Outcome:
  Ow.loop(g, Roles(~H, ~machine, f, a, b, d), Ordinary(f, w, Engine.of(~H, d)), i, rs, R.Driver.seen(~H, d))

# the requests that it has sent by then
def Sent(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, w: T.Bytes(), a: T.Bytes(), b: T.Bytes(), +f: Nat, g: Nat, i: T.Bytes(), rs: Rf.Bs(), +d: R.Driver<H>) -> Rf.Bs():
  Rfa.sent(~I.X, Rfa.reached(~I.X, ~I.read, ~I.step, ~I.restore, ~To.Top, ~To.Top.next, g, Roles(~H, ~machine, f, a, b, d), Ordinary(f, w, Engine.of(~H, d)), i, rs, Re.links(), To.Top.start(St.cap(), St.slots()), R.Driver.seen(~H, d)))

# o is a trace of the book
def Trace(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +o: Oc.Outcome) -> Type:
  Sigma<Sn.Session.Trace, tr => {o == T.Outcome.of(tr) : Oc.Outcome} & Rf.Gives(p, i, rs, tr)>

# o is what the ordinary program gives after requests of the book. Each of them had its response
def Replay(+p: T.Bytes(), +w: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +o: Oc.Outcome) -> Type:
  Sigma<Rf.Bs(), qs => {o == Wh.Wasm.restore(f, w, i, rs, e, qs) : Oc.Outcome} & Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(rs))) & Rf.Asked(p, i, rs, qs)>

def Loop.right(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+i: T.Bytes() -> @+rs: Rf.Bs() -> @+d: R.Driver<H> ->
    Either<{Loop(~H, ~machine, w, a, b, f, g, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome},
      Either<Trace(p, i, rs, Loop(~H, ~machine, w, a, b, f, g, i, rs, d)), Replay(p, w, f, i, rs, Engine.of(~H, d), Loop(~H, ~machine, w, a, b, f, g, i, rs, d))>>

# only the last request can be without a response
def Loop.asks(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+i: T.Bytes() -> @+rs: Rf.Bs() -> @+d: R.Driver<H> ->
    Rf.Yes(Nat.is_le(Rf.Len(Sent(~H, ~machine, w, a, b, f, g, i, rs, d)), 1n+Rf.Len(rs))) & Rf.Asked(p, i, rs, Sent(~H, ~machine, w, a, b, f, g, i, rs, d))

# g: enough requests for all drivers of the size s, whatever fuel from least on the steps have. When the pair gave up, the ordinary program
# can still have too little fuel
def Loop.ends(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Rf.Bs() -> @+tr: Sn.Session.Trace -> Rf.Gives(p, i, rs, tr) -> @+s: R.Size<Z> ->
    Sigma<Nat, g => Sigma<Nat, least => @+f: Nat -> Rf.Yes(Nat.is_le(least, f)) -> @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} ->
      Either<Rf.Yes(Rl.is_done(Loop(~H, ~machine, w, a, b, f, g, i, rs, d))), Replay(p, w, f, i, rs, Engine.of(~H, d), Loop(~H, ~machine, w, a, b, f, g, i, rs, d))>>>

def Wasm.more(+w: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+i: T.Bytes() -> @+rs: Rf.Bs() -> @+e: W.Wasm.Engine -> Rf.Yes(Nat.is_le(f, g)) -> Rf.Yes(Rl.is_done(W.Wasm.run_session(f, w, i, rs, e))) ->
    {W.Wasm.run_session(g, w, i, rs, e) == W.Wasm.run_session(f, w, i, rs, e) : Oc.Outcome}

# all of them
def Facts(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  Loop.right(~H, ~machine, w, a, b, p) & Loop.asks(~H, ~machine, w, a, b, p) & Loop.ends(~H, ~Z, ~size, ~machine, w, a, b, p) & Wasm.more(w)
