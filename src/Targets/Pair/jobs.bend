import Base
import ../../Shared/bittree.bend as Bt
import ../../Shared/tree_nat.bend as Tn
import ./Model/host.bend as H
import ./impl.bend as P
import ./commands.bend as D
import ./cache.bend as K

type Job is Data:
  Job.open{arg: D.Seal}
  Job.ready{arg: D.Seal, out: D.Seal, hint: P.CacheTag}

def Job.arg(j: Job) -> D.Seal:
  match j:
    case Job.open{h}:
      h
    case Job.ready{h, _, _}:
      h

type Jobs is Data:
  Jobs{by_ticket: Bt.BitTree<Job>, slots: P.Pool, args: Bt.BitTree<P.CacheTag>, inputs: P.Pool, seen: K.Caches, runnable: Bt.BitTree<Unit>}

def Jobs.new() -> Jobs:
  Jobs{Bt.BitTree.none{}, P.Pool.new(), Bt.BitTree.none{}, P.Pool.new(), K.Caches.none{}, Bt.BitTree.none{}}

def Jobs.idle(js: Jobs) -> Bool:
  match js:
    case Jobs{_, _, _, _, _, ready}:
      Bt.BitTree.is_none(Unit, ready)

def Jobs.get(js: Jobs, k: P.Key()) -> Maybe<&2, Job>:
  match js:
    case Jobs{table, _, _, _, _, _}:
      P.Index.get(~Job, table, k)

def Jobs.tag(js: Jobs, k: P.Key()) -> P.CacheTag:
  match js:
    case Jobs{_, _, args, _, _, _}:
      Maybe.default(&2, P.CacheTag, P.Index.get(~P.CacheTag, args, k), P.CacheTag.none{})

def Jobs.retire(js: Jobs, us: P.Updates()) -> Jobs:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs{table, P.Pool.retire(us, slots), args, inputs, seen, runs}

def Jobs.forget(js: Jobs, us: P.Updates()) -> Jobs:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs{table, slots, args, P.Pool.retire(us, inputs), seen, runs}

def Jobs.keep(table: Bt.BitTree<Job>, slots: P.Pool, args: Bt.BitTree<P.CacheTag>, seen: K.Caches, runs: Bt.BitTree<Unit>,
  +k: P.Key(), h: P.Root, pin: P.Pinned) -> Jobs:
  match pin:
    case P.Pinned{inputs, tag}:
      Jobs{P.Index.set(~Job, table, k, Job.open{D.Seal.of(h)}), slots, P.Index.set(~P.CacheTag, args, k, tag), inputs, seen, P.Index.set(~Unit, runs, k, Unit{})}

def Jobs.offer(js: Jobs, k: P.Key(), +h: P.Root) -> Jobs:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs.keep(table, slots, args, seen, runs, k, h, P.Pool.pin(P.Graph.public(P.Root.graph(h), P.Root.at(h)), inputs))

def Jobs.pin(table: Bt.BitTree<Job>, args: Bt.BitTree<P.CacheTag>, inputs: P.Pool, seen: K.Caches, runs: Bt.BitTree<Unit>, +k: P.Key(), arg: D.Seal, out: P.Root, result: P.Pinned) -> Jobs:
  match result:
    case P.Pinned{slots, hint}:
      Jobs{P.Index.set(~Job, table, k, Job.ready{arg, D.Seal.of(out), hint}), slots, args, inputs, seen, P.Index.del(~Unit, runs, k)}

def Jobs.save(js: Jobs, k: P.Key(), arg: D.Seal, +out: P.Root) -> Jobs:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs.pin(table, args, inputs, seen, runs, k, arg, out, P.Pool.pin(P.Graph.public(P.Root.graph(out), P.Root.at(out)), slots))

def Job.free(job: Maybe<&2, Job>, slots: P.Pool) -> P.Pool:
  match job:
    case Some{Job.ready{_, _, hint}}:
      P.Pool.release(hint, slots)
    case _:
      slots

# A joined result moves its existing pin into the caller's held set.
def Job.closed(cancel: Bool, table: Bt.BitTree<Job>, k: P.Key(), slots: P.Pool) -> P.Pool:
  match cancel:
    case True{}:
      Job.free(P.Index.get(~Job, table, k), slots)
    case False{}:
      slots

def Jobs.returned(js: Jobs, release: P.Pool -> P.Pool) -> Jobs:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs{table, release(slots), args, inputs, seen, runs}

def Jobs.remove(+js: Jobs, +k: P.Key(), cancel: Bool) -> Jobs:
  match js:
    case Jobs{+table, slots, args, inputs, seen, runs}:
      Jobs{P.Index.del(~Job, table, k), Job.closed(cancel, table, k, slots), P.Index.del(~P.CacheTag, args, k),
        P.Pool.release(Jobs.tag(js, k), inputs), seen, P.Index.del(~Unit, runs, k)}

def Jobs.free(table: Bt.BitTree<Job>, slots: P.Pool) -> P.Pool:
  match table:
    case Bt.BitTree.none{}:
      slots
    case Bt.BitTree.leaf{j}:
      Job.free(Some{j}, slots)
    case Bt.BitTree.node{a, b}:
      Jobs.free(b, Jobs.free(a, slots))

def Jobs.shutdown(js: Jobs) -> Jobs:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs{table, P.Pool.unpublish(slots), args, P.Pool.unpublish(inputs), seen, Bt.BitTree.none{}}

def Jobs.drain(js: Jobs) -> Jobs:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs{Bt.BitTree.none{}, Jobs.free(table, slots), Bt.BitTree.none{}, P.Pool.end(args, inputs), seen, Bt.BitTree.none{}}

def Job.taken(table: Bt.BitTree<Job>, +base: Nat, +stride: Nat, prefix: D.Cmd) -> D.Cmd:
  match table:
    case Bt.BitTree.node{a, b}:
      +next = Nat.add(stride, stride)
      Job.taken(b, Nat.add(base, stride), next, Job.taken(a, base, next, prefix))
    case Bt.BitTree.leaf{Job.ready{_, _, _}}:
      D.Cmd.append(prefix, D.Cmd.taken{P.Key.of(base)})
    case _:
      prefix

def Jobs.taken(js: Jobs, c: D.Cmd) -> D.Cmd:
  match js:
    case Jobs{table, _, _, _, _, _}:
      Job.taken(table, 0n, 1n, D.Cmd.notices(c))

# Unsent versions have no receiver registration to invalidate.
def Mail.filter(xs: List<&2, P.Eviction>, +seen: K.Seen(), kept: List<&2, P.Eviction>, depth: Nat) -> D.Cmd:
  match xs kept:
    case Nil{} Nil{}:
      D.Cmd.idle{}
    case Nil{} Con{e, es}:
      D.Cmd.evict{depth, Con{e, es}}
    case Con{P.Eviction{+i, +k, +v, site}, rest} +tail:
      Mail.filter(rest, seen, Bool.pick(List<&2, P.Eviction>, K.Stamp.matches(k, v, Tn.Tree.nat.get(~K.Stamp, seen, i)),
        Con{P.Eviction{i, k, v, site}, tail}, tail), depth)

def Mail.notices(inputs: P.Pool, cs: K.Caches) -> D.Cmd:
  match inputs cs:
    case P.Pool{_, _, _, _, _, xs} K.Caches.more{seen, _}:
      Mail.filter(xs, seen, Nil{}, 0n)
    case _ _:
      D.Cmd.idle{}

def Jobs.pending(js: Jobs) -> Bool:
  match js:
    case Jobs{_, _, _, P.Pool{_, _, _, _, _, Con{_, _}}, _, _}:
      True{}
    case _:
      False{}

type Sent is Data:
  Sent{jobs: Jobs, cmd: D.Cmd, change: H.Change}

# Filter only the messages to the receiver. P.Pool.take retires all freed sites.
def Mail.before(notes: D.Cmd, c: D.Cmd) -> D.Cmd:
  match c:
    case D.Cmd.drain{tail}:
      D.Cmd.drain{D.Cmd.plus(notes, tail)}
    case other:
      D.Cmd.plus(notes, other)

def Jobs.bound(table: Bt.BitTree<Job>, slots: P.Pool, args: Bt.BitTree<P.CacheTag>, runs: Bt.BitTree<Unit>,
    input: K.Input, taken: P.Released) -> Sent:
  match input taken:
    case K.Input{seen, c} P.Released{inputs, _, change}:
      Sent{Jobs{table, slots, args, inputs, seen, runs}, c, change}

def Jobs.send(js: Jobs, c: D.Cmd, change: H.Change) -> Sent:
  match js:
    case Jobs{table, slots, args, +inputs, +seen, runs}:
      Jobs.bound(table, slots, args, runs, K.Input.of(Mail.before(Mail.notices(inputs, seen), c), seen), P.Pool.take(inputs, change))

def Jobs.flush(js: Jobs, change: H.Change) -> Sent:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs.bound(table, slots, args, runs, K.Input{seen, D.Cmd.idle{}}, P.Pool.take(inputs, change))

# The caller filters these against its own cache after any outstanding delivery.
def Jobs.results(table: Bt.BitTree<Job>, args: Bt.BitTree<P.CacheTag>, inputs: P.Pool,
    seen: K.Caches, runs: Bt.BitTree<Unit>, result: P.Released) -> Sent:
  match result:
    case P.Released{slots, Nil{}, change}:
      Sent{Jobs{table, slots, args, inputs, seen, runs}, D.Cmd.idle{}, change}
    case P.Released{slots, Con{x, xs}, change}:
      Sent{Jobs{table, slots, args, inputs, seen, runs}, D.Cmd.evict{1n, Con{x, xs}}, change}

def Jobs.notice(js: Jobs, change: H.Change) -> Sent:
  match js:
    case Jobs{table, slots, args, inputs, seen, runs}:
      Jobs.results(table, args, inputs, seen, runs, P.Pool.take(slots, change))

# The shared two-list queue cannot unlink a canceled ticket. Keep the live
# pending positions as a sparse doubly linked FIFO with that ticket as key.
type Queued is Data:
  Queued{before: Maybe<&2, P.Key()>, item: D.Handle, after: Maybe<&2, P.Key()>}

type Mail is Data:
  Mail{head: Maybe<&2, P.Key()>, last: Maybe<&2, P.Key()>, count: Nat, fifo: Bt.BitTree<Queued>, control: D.Cmd}

def Mail.new(cmd: D.Cmd) -> Mail:
  Mail{None{}, None{}, 0n, Bt.BitTree.none{}, cmd}

def Mail.control(c: Mail) -> D.Cmd:
  match c:
    case Mail{_, _, _, _, cmd}:
      cmd

def Mail.plus(c: Mail, cmd: D.Cmd) -> Mail:
  match c:
    case Mail{h, t, n, q, control}:
      Mail{h, t, n, q, D.Cmd.plus(control, cmd)}

def Mail.get(q: Bt.BitTree<Queued>, i: Maybe<&2, P.Key()>) -> Maybe<&2, Queued>:
  match i:
    case None{}:
      None{}
    case Some{k}:
      P.Index.get(~Queued, q, k)

def Mail.patch(q: Bt.BitTree<Queued>, i: Maybe<&2, P.Key()>, entry: Maybe<&2, Queued>, value: Maybe<&2, P.Key()>, before: Bool) -> Bt.BitTree<Queued>:
  match i entry before:
    case Some{k} Some{Queued{_, item, b}} True{}:
      P.Index.set(~Queued, q, k, Queued{value, item, b})
    case Some{k} Some{Queued{a, item, _}} False{}:
      P.Index.set(~Queued, q, k, Queued{a, item, value})
    case _ _ _:
      q

def Mail.link(+q: Bt.BitTree<Queued>, +i: Maybe<&2, P.Key()>, value: Maybe<&2, P.Key()>, before: Bool) -> Bt.BitTree<Queued>:
  Mail.patch(q, i, Mail.get(q, i), value, before)

def Mail.push(c: Mail, +k: P.Key(), item: D.Handle) -> Mail:
  match c:
    case Mail{head, +last, n, q, control}:
      Mail{Some{Maybe.default(&2, P.Key(), head, k)}, Some{k}, 1n+n,
        P.Index.set(~Queued, Mail.link(q, last, Some{k}, False{}), k, Queued{last, item, None{}}), control}

def Mail.unlink(+c: Mail, k: P.Key(), sent: D.Cmd, queued: Maybe<&2, Queued>) -> Mail:
  match c queued:
    case Mail{h, t, 1n+n, q, control} Some{Queued{+a, _, +b}}:
      Mail{Bool.pick(Maybe<&2, P.Key()>, Maybe.is_some(&2, P.Key(), a), h, b),
        Bool.pick(Maybe<&2, P.Key()>, Maybe.is_some(&2, P.Key(), b), t, a), n,
        Mail.link(Mail.link(P.Index.del(~Queued, q, k), a, b, False{}), b, a, True{}), control}
    case _ _:
      Mail.plus(c, sent)

def Mail.close(+c: Mail, +k: P.Key(), sent: D.Cmd) -> Mail:
  match c:
    case Mail{_, _, _, q, _}:
      Mail.unlink(c, k, sent, P.Index.get(~Queued, q, k))

def Mail.go(n: Nat, +q: Bt.BitTree<Queued>, i: Maybe<&2, P.Key()>, x: Maybe<&2, Queued>, prefix: D.Cmd) -> D.Cmd:
  match n i x:
    case 1n+m Some{k} Some{Queued{_, item, +next}}:
      Mail.go(m, q, next, Mail.get(q, next), D.Cmd.append(prefix, D.Cmd.submit{k, item}))
    case _ _ _:
      prefix

def Mail.command(c: Mail) -> D.Cmd:
  match c:
    case Mail{+head, _, n, +q, control}:
      Mail.go(n, q, head, Mail.get(q, head), control)

def Mail.active(c: Mail) -> Bool:
  match c:
    case Mail{_, _, 0n, _, D.Cmd.idle{}}:
      False{}
    case _:
      True{}
