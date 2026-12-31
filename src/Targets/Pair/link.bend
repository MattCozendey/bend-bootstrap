import Base
import ../../Shared/bittree.bend as Bt
import ../shared/reach.bend as R
import ./Model/host.bend as H
import ./impl.bend as P
import ./commands.bend as D
import ./cache.bend as K
import ./jobs.bend as J
import ./service.bend as S

# The reply carries the sealed tree. Its pool pin stays here until the
# caller releases the ticket, even if the helper has since stopped.
type Held is Data:
  Held{roots: Bt.BitTree<P.CacheTag>, seen: K.Caches}

def Held.new() -> Held:
  Held{Bt.BitTree.none{}, K.Caches.none{}}

def Held.get(h: Held, k: P.Key()) -> Maybe<&2, P.CacheTag>:
  match h:
    case Held{t, _}:
      P.Index.get(~P.CacheTag, t, k)

def Held.add(h: Held, k: P.Key(), hint: P.CacheTag) -> Held:
  match h:
    case Held{t, cs}:
      Held{P.Index.set(~P.CacheTag, t, k, hint), cs}

def Held.del(h: Held, k: P.Key()) -> Held:
  match h:
    case Held{t, cs}:
      Held{P.Index.del(~P.CacheTag, t, k), cs}

# A value can establish the registration removed by the very next eviction.
def Caches.notices(cs: K.Caches, d: Nat, depth: Nat, xs: List<&2, P.Eviction>) -> D.Cmd:
  match cs d:
    case K.Caches.more{seen, _} 0n:
      J.Mail.filter(xs, seen, Nil{}, depth)
    case K.Caches.more{_, tail} 1n+k:
      Caches.notices(tail, k, depth, xs)
    case _ _:
      D.Cmd.idle{}

def Held.input(reply: D.Cmd, +seen: K.Caches) -> K.Input:
  match reply:
    case D.Cmd.both{a, b}:
      K.Input.more(Held.input(a, seen), after => Held.input(b, after))
    case D.Cmd.reserved{take, body}:
      K.Input.reserved(take, Held.input(body, seen))
    case D.Cmd.drain{body}:
      K.Input.cleanup(True{}, Held.input(body, seen))
    case D.Cmd.flush{body}:
      K.Input.cleanup(False{}, Held.input(body, seen))
    case D.Cmd.evict{+d, xs}:
      K.Input.of(Caches.notices(seen, d, d, xs), seen)
    case other:
      K.Input.of(other, seen)

type Link is Data:
  Link{service: S.Service, graph: P.Graph(), open: Bt.BitTree<Unit>, held: Held, reply: D.Cmd}

type Routed is Data:
  Routed{link: Link, hook: D.Hook, change: H.Change}

type Sent is Data:
  Sent{link: Link, cmd: D.Cmd, change: H.Change}

def Link.new(s: S.Service) -> Link:
  Link{s, P.Graph.new(), Bt.BitTree.none{}, Held.new(), D.Cmd.idle{}}

def Link.here(link: Link, k: P.Key()) -> Bool:
  match link:
    case Link{_, _, opened, _, _}:
      Maybe.is_some(&2, Unit, P.Index.get(~Unit, opened, k))

def Link.bound(s: S.Service, g: P.Graph(), opened: Bt.BitTree<Unit>, roots: Bt.BitTree<P.CacheTag>, input: K.Input, change: H.Change) -> Sent:
  match input:
    case K.Input{seen, cmd}:
      Sent{Link{s, g, opened, Held{roots, seen}, D.Cmd.idle{}}, cmd, change}

def Link.send(link: Link, input: D.Cmd, c: H.Change) -> Sent:
  match link:
    case Link{s, g, opened, Held{roots, seen}, reply}:
      Link.bound(s, g, opened, roots, Held.input(D.Cmd.plus(reply, input), seen), c)

def Link.notices(done: S.Dispatch, g: P.Graph(), opened: Bt.BitTree<Unit>, held: Held, reply: D.Cmd) -> Sent:
  match done:
    case S.Dispatch{s, notes, c, _}:
      Link.send(Link{s, g, opened, held, D.Cmd.notices(reply)}, notes, c)

def Link.settled(link: Link, c: H.Change) -> Sent:
  match link:
    case Link{s, g, opened, held, reply}:
      Link.notices(S.Service.notice(s, c), g, opened, held, reply)

def Link.clear(link: Link, c: H.Change) -> Sent:
  match link:
    case Link{s, g, _, Held{roots, seen}, reply}:
      Link.notices(S.Service.notice(S.Service.returned(s, pool => P.Pool.end(roots, pool)), c),
        g, Bt.BitTree.none{}, Held{Bt.BitTree.none{}, seen}, reply)

def Link.report(done: S.Dispatch, g: P.Graph(), opened: Bt.BitTree<Unit>, held: Held, reply: D.Cmd, h: D.Hook) -> Routed:
  match done:
    case S.Dispatch{S.Service.wrong{}, _, c, _}:
      Routed{Link.new(S.Service.wrong{}), D.Hook.bad(), c}
    case S.Dispatch{S.Service.short{}, _, c, _}:
      Routed{Link.new(S.Service.short{}), D.Hook.end{H.Answer.not_done{}}, c}
    case S.Dispatch{s, notes, c, _}:
      Routed{Link{s, g, opened, held, D.Cmd.plus(reply, notes)}, h, c}

def Link.next(link: Link, h: D.Hook, c: H.Change) -> Routed:
  match link:
    case Link{s, g, opened, held, reply}:
      Link.report(S.Service.notice(s, c), g, opened, held, reply, h)

def Link.start(s: S.Service, opened: Bt.BitTree<Unit>, held: Held, reply: D.Cmd, parent: Maybe<&2, P.Key()>, +t: P.Key(), +arg: P.Root, us: P.Updates(), c: H.Change) -> Routed:
  Link.next(Link{S.Service.queue(s, t, arg), P.Root.graph(arg), P.Index.set(~Unit, opened, t, Unit{}), held, D.Cmd.append(reply, D.Cmd.left{t})},
    D.Hook.fork{True{}, parent, t, P.Root.at(arg), us}, c)

def Link.offer(reach: R.Links, link: Link, parent: Maybe<&2, P.Key()>, t: P.Key(), at: P.Key(), us: P.Updates(),
    c: H.Change, duplicate: Bool, take: Bool) -> Routed:
  match link duplicate take:
    case same True{} _:
      Routed{same, D.Hook.bad(), c}
    case Link{s, g, opened, held, reply} False{} True{}:
      Link.start(s, opened, held, reply, parent, t, P.Root.give(H.Side.main{}, reach, at, g), us, c)
    case same False{} False{}:
      Link.next(same, D.Hook.fork{False{}, parent, t, at, us}, c)

def Link.fork(reach: R.Links, +s: S.Service, +opened: Bt.BitTree<Unit>, +held: Held, reply: D.Cmd, take: Bool, parent: Maybe<&2, P.Key()>,
    +t: P.Key(), at: P.Key(), us: P.Updates(), applied: P.Applied) -> Routed:
  match applied:
    case P.Applied{g, c}:
      Link.offer(reach, Link{s, g, opened, held, reply}, parent, t, at, us, c,
        Maybe.is_some(&2, Unit, P.Index.get(~Unit, opened, t)) || Maybe.is_some(&2, P.CacheTag, Held.get(held, t)), take && S.Service.present(s))

def Link.updated(s: S.Service, opened: Bt.BitTree<Unit>, held: Held, reply: D.Cmd, h: D.Hook, applied: P.Applied) -> Routed:
  match applied:
    case P.Applied{g, c}:
      Link.next(Link{s, g, opened, held, reply}, h, c)

# First retire any older slot exposed by the wait, then queue this result.
def Link.answer(done: S.Dispatch, g: P.Graph(), opened: Bt.BitTree<Unit>, held: Held, reply: D.Cmd, +t: P.Key(), job: Maybe<&2, J.Job>) -> Routed:
  match done job:
    case S.Dispatch{s, prior, c, _} Some{J.Job.ready{_, out, +hint}}:
      Link.next(Link{S.Service.close(s, t, False{}), g, P.Index.del(~Unit, opened, t), Held.add(held, t, hint),
        D.Cmd.append(D.Cmd.plus(reply, prior), D.Cmd.value{t, D.Handle.sealed(out, 1n, hint)})}, D.Hook.more{}, c)
    case S.Dispatch{s, prior, c, _} _:
      Link.next(Link{S.Service.close(s, t, True{}), g, P.Index.del(~Unit, opened, t), held,
        D.Cmd.append(D.Cmd.plus(reply, prior), D.Cmd.local{t})}, D.Hook.more{}, c)

def Link.join(link: Link, +t: P.Key(), c: H.Change, here: Bool) -> Routed:
  match link here:
    case Link{+s, g, opened, held, reply} True{}:
      Link.answer(S.Service.notice(s, c), g, opened, held, reply, t, S.Service.job(s, t))
    case same False{}:
      Link.next(same, D.Hook.join{t}, c)

def Link.release(link: Link, t: P.Key(), c: H.Change, pin: Maybe<&2, P.CacheTag>) -> Routed:
  match link pin:
    case Link{s, g, opened, held, reply} Some{tag}:
      Link.next(Link{S.Service.returned(s, pool => P.Pool.release(tag, pool)), g, opened, Held.del(held, t), reply}, D.Hook.more{}, c)
    case same None{}:
      Link.next(same, D.Hook.release{t}, c)

def Link.route(reach: R.Links, +link: Link, take: Bool, h: D.Hook, c: H.Change) -> Routed:
  match link h:
    case Link{s, g, opened, held, reply} D.Hook.fork{False{}, parent, t, at, +us}:
      Link.fork(reach, S.Service.forget(s, us), opened, held, reply, take, parent, t, at, us, P.Updates.batch(us, g, c))
    case Link{s, g, opened, held, reply} D.Hook.fork{True{}, parent, t, at, +us}:
      Link.updated(S.Service.forget(s, us), opened, held, reply, D.Hook.fork{True{}, parent, t, at, us}, P.Updates.batch(us, g, c))
    case Link{s, g, opened, held, reply} D.Hook.retire{False{}, +us}:
      Link.updated(S.Service.forget(s, us), opened, held, reply, D.Hook.retire{False{}, us}, P.Updates.batch(us, g, c))
    case same D.Hook.join{+t}:
      Link.join(same, t, c, Link.here(link, t))
    case Link{_, _, _, held, _} D.Hook.release{+t}:
      Link.release(link, t, c, Held.get(held, t))
    case same other:
      Link.next(same, other, c)
