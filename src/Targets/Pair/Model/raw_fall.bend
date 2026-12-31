# The fall of the real host is a fall of the loop
# ==============================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ./host.bend as H
import ./raw.bend as Raw
import ./bind.bend as Bi
import ./follows.bend as F
import ./raw_loop.bend as L
import ../control.bend as C
import ../storage.bend as M

# the ends that a module of a coordinator can have where low goes on
def is_limit(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.out_of_memory{}: True{}
    case Oc.Outcome.out_of_stack{}: True{}
    case Oc.Outcome.refused{}: True{}
    case _: False{}

# the storage of the loop after f requests, or at its end when that comes before
def state(~X: Data, r: H.Response<H.Host<Bi.E(~X), X>>) -> Bi.E(~X):
  match r:
    case H.Response{H.Host{e, _, _}, _}: e

def reached(~X: Data, ~read: X -> Nat -> Nat -> L.MB(), ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>,
  f: Nat, roles: Tr.Tree<Maybe<&2, X>>, x: X, i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: C.Links(), action: H.Action<C>, vs: List<&2, Raw.Raw.Seen>) -> Bi.E(~X):
  state(~X, H.Loop(~C, ~next, ~Bi.E(~X), ~X, ~M.registry(~X, ~T.Bytes()), ~(s => c => M.change(~X, ~T.Bytes(), s, c)),
    ~M.route(~X, ~T.Bytes()), ~read, ~(s => y => size => Bi.local(~X, s, y, size)), ~M.start(~X, ~T.Bytes()), ~(e => k => l => m => y => bs => drive(l)(m)(y)(bs)),
    ~(s => k => ps => pulse => Bi.publish(~X, ~read, s, k, ps, pulse)), ~Bi.ask(~X), ~(s => q => Bi.external(~X, ~restore, s, q)),
    f, H.Host{M.prepare(~X, ~T.Bytes(), roles, ls, L.Seen.fate(vs), x, i, rs), Tr.Tree.none{}, Tr.Tree.none{}}, action))

# the requests that the loop has sent to the user by then, in order
def sent(~X: Data, e: Bi.E(~X)) -> List<&2, T.Bytes()>:
  match e:
    case M.Env{_, _, _, _, qs}: List.reverse(&2, T.Bytes(), qs)

# as Raw.fall: the end that the ordinary program gives after these requests
def fall(~X: Data, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, x: X, i: T.Bytes(), +rs: List<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>) -> Oc.Outcome:
  Bool.pick(Oc.Outcome, Nat.is_lt(List.length(&2, T.Bytes(), rs), List.length(&2, T.Bytes(), qs)), Oc.Outcome.yield{qs}, restore(x)(i)(rs)(qs))

# THE STATEMENT. low stops before its input n + 1 with the limit o. For each number of rounds g of the raw host there is a number f of
# requests of the loop, so that the raw host gives what the loop gives at f, or the fall of the loop at f
def Fall.is_loop(~X: Data, ~read: X -> Nat -> Nat -> L.MB(), ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~free: L.Drive.is_free(X, drive), ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~S: Data,
  ~begin: H.Action<C> -> C.Links() -> S, ~low: S -> T.Bytes() -> H.Pulse<S>) -> Type:
  @+roles: Tr.Tree<Maybe<&2, X>> -> @+x: X -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+ls: C.Links() -> @+action: H.Action<C> -> @+vs: List<&2, Raw.Raw.Seen> ->
  @+copies: L.Links.are_copies(ls) ->
  @+n: Nat -> @+o: Oc.Outcome -> @+limit: {is_limit(o) == True{} : Bool} -> @+g: Nat ->
    Sigma<Nat, f => Either<{Raw.Raw.session(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<S>, ~(k => a => F.Cut.next(~S, ~low, k, a)),
        g, F.Cut{n, o, begin(action)(ls)}, Raw.Raw.Plan{roles, x, i, rs}, vs) == L.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, f, roles, x, i, rs, ls, action, vs) : Oc.Outcome},
      {Raw.Raw.session(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<S>, ~(k => a => F.Cut.next(~S, ~low, k, a)),
        g, F.Cut{n, o, begin(action)(ls)}, Raw.Raw.Plan{roles, x, i, rs}, vs) == fall(~X, ~restore, x, i, rs, sent(~X, reached(~X, ~read, ~drive, ~restore, ~C, ~next, f, roles, x, i, rs, ls, action, vs))) : Oc.Outcome}>>
