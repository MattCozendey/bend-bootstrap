# The program on the machine of the coordinator
# =============================================
#
# The coordinator speaks of ranges and slots (Model/host.bend). low keeps the tables of storage.bend, where a private range is a handle
# of the host in place of its bytes, and turns each request into raw operations (Model/raw.bend). No value ever passes through it.
# An operation that has no answer waits and goes out with the next one that has an answer. A request that only changes tables sends
# nothing. raw_loop.bend says that a run with low is a run of the loop in Model/host.bend.

import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ../shared/reach.bend as R
import ./Model/host.bend as H
import ./Model/raw.bend as Raw
import ./Model/impl.bend as F
import ./control.bend as Ct
import ./packet.bend as Q

# the machine of a slot. gone: there was none, or it was closed
type Slot is Data:
  Slot.idle{}
  Slot.runs{}
  Slot.ended{}
  Slot.gone{}

# held: the handle of each private range, at its address. marks: the time of the last choice of each link. top: the next handle of
# the host. size: of the input of the session, whose handle is 0. ops: the numbers of the operations that wait, the last one first
type Tabs is Data:
  Tabs{table: Ct.Table, held: Tr.Tree<Maybe<&2, Nat>>, slots: Tr.Tree<Maybe<&2, Slot>>, marks: Tr.Tree<Maybe<&2, Nat>>,
    top: Nat, size: Nat, links: Ct.Links(), routes: Ct.Routes(), ops: List<&2, Nat>}

# which request the next input answers
type Wait is Data:
  Wait.start{slot: Nat}
  Wait.choice{link: Nat}
  Wait.ended{}
  Wait.collect{slot: Nat}
  Wait.ask{}
  Wait.restore{}

type Low<-C: Data> is Data:
  Low.begins{links: Ct.Links(), action: H.Action<C>}
  Low.acts{tabs: Tabs, action: H.Action<C>}
  Low.waits{tabs: Tabs, wait: Wait, state: C}
  Low.over{}

# what a request, or the answer to one, comes to: an answer for the coordinator, or a message to the host, or no meaning
type Did is Data:
  Did.say{tabs: Tabs, answer: H.Answer}
  Did.send{tabs: Tabs, wait: Wait}
  Did.bad{}

# The tables
# ----------

def Tabs.new(size: Nat, +links: Ct.Links()) -> Tabs:
  Tabs{Ct.Table.new(), Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, 1n, size, links, Ct.Routes.of(links, Tr.Tree.none{}), Nil{}}

def Tabs.live(t: Tabs) -> H.Regions():
  match t:
    case Tabs{table, _, _, _, _, _, _, _, _}: Ct.Table.live(table)

def Tabs.slot(t: Tabs, k: Nat) -> Maybe<&2, Slot>:
  match t:
    case Tabs{_, _, slots, _, _, _, _, _, _}: Tn.Tree.nat.get(~Slot, slots, k)

def Tabs.set(t: Tabs, k: Nat, s: Slot) -> Tabs:
  match t:
    case Tabs{table, held, slots, marks, top, size, links, routes, ops}:
      Tabs{table, held, Tn.Tree.nat.add(~Slot, slots, k, s), marks, top, size, links, routes, ops}

def Tabs.link(t: Tabs, k: Nat) -> Maybe<&2, Ct.Link>:
  match t:
    case Tabs{_, _, _, _, _, _, links, _, _}: Tn.Tree.nat.get(~Ct.Link, links, k)

def Tabs.mark(t: Tabs, k: Nat) -> Nat:
  match t:
    case Tabs{_, _, _, marks, _, _, _, _, _}: Maybe.default(&2, Nat, Tn.Tree.nat.get(~Nat, marks, k), 0n)

def Tabs.marked(t: Tabs, k: Nat, mark: Nat) -> Tabs:
  match t:
    case Tabs{table, held, slots, marks, top, size, links, routes, ops}:
      Tabs{table, held, slots, Tn.Tree.nat.add(~Nat, marks, k, mark), top, size, links, routes, ops}

# one more operation. ns: its numbers, the last one first
def Tabs.push(t: Tabs, ns: List<&2, Nat>) -> Tabs:
  match t:
    case Tabs{table, held, slots, marks, top, size, links, routes, ops}:
      Tabs{table, held, slots, marks, top, size, links, routes, List.append(&2, Nat, ns, ops)}

type Named is Data:
  Named{tabs: Tabs, range: H.Range}

def Named.of(i: Ct.Issued, held: Tr.Tree<Maybe<&2, Nat>>, slots: Tr.Tree<Maybe<&2, Slot>>, marks: Tr.Tree<Maybe<&2, Nat>>,
  top: Nat, size: Nat, links: Ct.Links(), routes: Ct.Routes(), ops: List<&2, Nat>) -> Named:
  match i:
    case Ct.Issued{table, r}: Named{Tabs{table, held, slots, marks, top, size, links, routes, ops}, r}

# a range of n bytes for the handle h, where top is the next handle after it
def Tabs.name(t: Tabs, h: Nat, top: Nat, n: Nat) -> Named:
  match t:
    case Tabs{+table, held, slots, marks, _, size, links, routes, ops}:
      Named.of(Ct.Table.issue(table, None{}, 0n, n), Tn.Tree.nat.add(~Nat, held, Ct.Table.dest(table), h), slots, marks, top, size, links, routes, ops)

# the same for the newest handle of the host
def Tabs.fresh(+t: Tabs, n: Nat) -> Named:
  match t:
    case Tabs{_, _, _, _, +top, _, _, _, _}: Tabs.name(t, top, 1n+top, n)

# a private range: its handle and its size
type Spot is Data:
  Spot{handle: Nat, size: Nat}

def Tabs.spot.at(t: Tabs, b: Maybe<&2, H.Backing>) -> Maybe<&2, Spot>:
  match t b:
    case Tabs{_, held, _, _, _, _, _, _, _} Some{H.Backing{None{}, _, a, n}}: Maybe.map(&2, Nat, Spot, h => Spot{h, n}, Tn.Tree.nat.get(~Nat, held, a))
    case _ _: None{}

def Tabs.spot(+t: Tabs, r: H.Range) -> Maybe<&2, Spot>:
  Tabs.spot.at(t, H.Range.lookup(r, Tabs.live(t)))

# The operations that wait
# ------------------------

# Word.from_nat(8n, n), which counts up to n
def Number.byte(n: Nat) -> Word(8n):
  Sd.Byte.from_u32(U32.from_nat(n))

# F.Field.put without a function as an argument, so that the compiler makes its own code for it (proofs/low_ops.bend: put.is)
def Number.go(steps: Nat, is_last: Bool, +n: Nat, tail: T.Bytes()) -> T.Bytes():
  match steps is_last:
    case 1n+k False{}:
      +m = Nat.div(n, 128n)
      Con{Number.byte(Nat.add(128n, Nat.mod(n, 128n))), Number.go(k, Nat.is_lt(m, 128n), m, tail)}
    case _ _: Con{Number.byte(n), tail}

def Number.put(+n: Nat, tail: T.Bytes()) -> T.Bytes():
  Number.go(n, Nat.is_lt(n, 128n), n, tail)

# the bytes of the numbers ns, the last one first, before tail
def Numbers.write(ns: List<&2, Nat>, tail: T.Bytes()) -> T.Bytes():
  match ns:
    case Nil{}: tail
    case Con{n, before}: Numbers.write(before, Number.put(n, tail))

def Low.sends(~C: Data, t: Tabs, more: Tabs -> Low<C>) -> H.Pulse<Low<C>>:
  match t:
    case Tabs{table, held, slots, marks, top, size, links, routes, ops}:
      H.Pulse.reply{more(Tabs{table, held, slots, marks, top, size, links, routes, Nil{}}), Numbers.write(ops, Nil{})}

# The input 0 is never freed: the host needs it for a replay
def Tabs.freed(h: Maybe<&2, Nat>, ops: List<&2, Nat>) -> List<&2, Nat>:
  match h:
    case Some{1n+k}: Con{1n+k, Con{6n, ops}}
    case _: ops

def Tabs.release(ls: List<&2, Nat>, +held: Tr.Tree<Maybe<&2, Nat>>, table: Ct.Table, slots: Tr.Tree<Maybe<&2, Slot>>, marks: Tr.Tree<Maybe<&2, Nat>>,
  top: Nat, size: Nat, links: Ct.Links(), routes: Ct.Routes(), ops: List<&2, Nat>) -> Tabs:
  match ls:
    case Nil{}: Tabs{table, held, slots, marks, top, size, links, routes, ops}
    case Con{+a, rest}:
      Tabs.release(rest, Ct.Tree.erase(~Nat, held, a), table, slots, marks, top, size, links, routes, Tabs.freed(Tn.Tree.nat.get(~Nat, held, a), ops))

def Tabs.changed(t: Tabs, c: Maybe<&2, Ct.Changed>) -> Maybe<&2, Tabs>:
  match t c:
    case Tabs{_, held, slots, marks, top, size, links, routes, ops} Some{Ct.Changed{table, ls}}:
      Some{Tabs.release(ls, held, table, slots, marks, top, size, links, routes, ops)}
    case _ None{}: None{}

def Tabs.change(t: Tabs, c: H.Change) -> Maybe<&2, Tabs>:
  match t:
    case Tabs{+table, held, slots, marks, top, size, links, routes, ops}:
      Tabs.changed(Tabs{table, held, slots, marks, top, size, links, routes, ops}, Ct.Table.change(table, c))

# The requests
# ------------

def Did.of(t: Maybe<&2, Tabs>, a: H.Answer) -> Did:
  match t:
    case Some{u}: Did.say{u, a}
    case None{}: Did.bad{}

def Did.named(x: Named, say: H.Range -> H.Answer) -> Did:
  match x:
    case Named{t, r}: Did.say{t, say(r)}

def Tabs.part(s: Spot, t: Tabs, more: Tabs -> Maybe<&2, Tabs>) -> Maybe<&2, Tabs>:
  match s:
    case Spot{h, n}: more(Tabs.push(t, [n, 0n, h, 2n]))

def Low.keeps(keep: List<&2, H.Range>, t: Tabs) -> Bool:
  match t:
    case Tabs{table, _, _, _, _, _, _, _, _}: Ct.Table.keep(keep, table)

# the input of a step, in its order. A range is copied, so a request to bind one has no meaning
def Tabs.input(i: H.Input, +t: Tabs) -> Maybe<&2, Tabs>:
  match i:
    case H.Input.end{}: Some{t}
    case H.Input.byte{b, tail}: Tabs.input(tail, Tabs.push(t, [Word.to_nat(8n, b), 1n]))
    case H.Input.copy{r, +tail}: Maybe.bind(&2, Spot, Tabs, Tabs.spot(t, r), s => Tabs.part(s, t, u => Tabs.input(tail, u)))
    case H.Input.bind{_, _}: None{}

def Low.ran(+k: Nat, drops: List<&2, H.Range>, t: Maybe<&2, Tabs>) -> Did:
  match t:
    case Some{u}: Did.of(Tabs.change(Tabs.set(Tabs.push(u, [k, 3n]), k, Slot.runs{}), H.Change{Nil{}, drops}), H.Answer.ok{})
    case None{}: Did.bad{}

def Low.runs(+k: Nat, s: Maybe<&2, Slot>, keep: List<&2, H.Range>, drops: List<&2, H.Range>, i: H.Input, +t: Tabs) -> Did:
  match s:
    case Some{Slot.idle{}}: Low.ran(k, drops, Bool.pick(Maybe<&2, Tabs>, Low.keeps(keep, t), Tabs.input(i, t), None{}))
    case _: Did.bad{}

def Low.starts(+k: Nat, s: Maybe<&2, Slot>, t: Tabs) -> Did:
  match s:
    case None{}: Did.send{Tabs.push(t, [k, 0n]), Wait.start{k}}
    case Some{_}: Did.bad{}

def Low.collects(+k: Nat, s: Maybe<&2, Slot>, t: Tabs) -> Did:
  match s:
    case Some{Slot.runs{}}: Did.send{Tabs.push(t, [k, 4n]), Wait.collect{k}}
    case _: Did.bad{}

def Low.stops(+k: Nat, s: Maybe<&2, Slot>, t: Tabs) -> Did:
  match s:
    case Some{Slot.idle{}}: Did.say{Tabs.set(Tabs.push(t, [k, 7n]), k, Slot.gone{}), H.Answer.ok{}}
    case Some{Slot.ended{}}: Did.say{Tabs.set(Tabs.push(t, [k, 7n]), k, Slot.gone{}), H.Answer.ok{}}
    case Some{Slot.gone{}}: Did.say{t, H.Answer.ok{}}
    case _: Did.bad{}

def Low.asks(s: Maybe<&2, Spot>, t: Tabs) -> Did:
  match s:
    case Some{Spot{h, n}}: Did.send{Tabs.push(t, [n, 0n, h, 8n]), Wait.ask{}}
    case None{}: Did.bad{}

def Low.decides(+k: Nat, l: Maybe<&2, Ct.Link>, w: H.Decision, +t: Tabs) -> Did:
  match l w:
    case Some{Ct.Link{_, b, _}} H.Decision.choice{}: Did.send{Tabs.push(t, [b, 10n]), Wait.choice{k}}
    case Some{Ct.Link{_, b, _}} H.Decision.order{}: Did.send{Tabs.push(t, [b, 11n]), Wait.ended{}}
    case Some{Ct.Link{a, b, _}} H.Decision.wait{}: Did.send{Tabs.push(t, [Tabs.mark(t, k), a, b, 12n]), Wait.ended{}}
    case None{} _: Did.bad{}

def Low.reach(l: Maybe<&2, Ct.Link>, t: Tabs) -> Did:
  match l:
    case Some{Ct.Link{_, _, reach}}: Did.say{t, H.Answer.links{reach}}
    case None{}: Did.bad{}

def Low.first(t: Tabs) -> Named:
  match t:
    case Tabs{table, held, slots, marks, +top, +size, links, routes, ops}:
      Tabs.name(Tabs{table, held, slots, marks, top, size, links, routes, ops}, 0n, top, size)

def Low.does(+t: Tabs, q: H.Request) -> Did:
  match q:
    case H.Request.initial{}: Did.named(Low.first(t), r => H.Answer.region{r})
    case H.Request.links{k}: Low.reach(Tabs.link(t, k), t)
    case H.Request.decision{+k, w}: Low.decides(k, Tabs.link(t, k), w, t)
    case H.Request.start{+k}: Low.starts(k, Tabs.slot(t, k), t)
    case H.Request.step{+k, H.Change{keep, drops}, i}: Low.runs(k, Tabs.slot(t, k), keep, drops, i, t)
    case H.Request.collect{+k}: Low.collects(k, Tabs.slot(t, k), t)
    case H.Request.change{c}: Did.of(Tabs.change(t, c), H.Answer.ok{})
    case H.Request.stop{+k}: Low.stops(k, Tabs.slot(t, k), t)
    case H.Request.ask{r}: Low.asks(Tabs.spot(t, r), t)
    case H.Request.restore{0n}: Did.send{Tabs.push(t, [9n]), Wait.restore{}}
    case H.Request.restore{_}: Did.bad{}

# The answers
# -----------

def Numbers.bytes(ns: List<&2, Nat>) -> T.Bytes():
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: Con{Number.byte(n), Numbers.bytes(rest)}

def Low.part(x: Named, +head: T.Bytes(), more: Tabs -> H.Part -> Did) -> Did:
  match x:
    case Named{t, r}: more(t)(H.Part{r, head})

# an entry of bytes alone. A match of the numbers with 0n would take them apart, and the compiler keeps a number only when it is whole
def Low.is_bare(a: Nat, n: Nat, head: T.Bytes()) -> Bool:
  Nat.is_eq(Nat.add(a, n), 0n) && Bool.not(List.is_empty(&2, Word(8n), head))

def Low.apart(is_bare: Bool, a: Nat, +n: Nat, k: Nat, t: Tabs) -> Named:
  match is_bare:
    case True{}: Named{t, H.Range{0n, 0n, 0n, 0n}}
    case False{}: Tabs.fresh(Tabs.push(t, [n, a, k, 5n]), n)

# the entries of a message of the slot k: the host makes a handle of each one with a size or without a head, in their order
def Low.parts(entries: List<&2, Q.Entry>, +k: Nat, head: T.Bytes(), +t: Tabs, rev: List<&2, H.Part>) -> Did:
  match entries:
    case Nil{}: Did.say{t, H.Answer.output{head, List.reverse(&2, H.Part, rev)}}
    case Con{Q.Entry{+a, +n, +h}, +tail}:
      Low.part(Low.apart(Low.is_bare(a, n, h), a, n, k, t), h, u => p => Low.parts(tail, k, head, u, Con{p, rev}))

def Low.packet(+k: Nat, p: Maybe<&2, Q.Packet>, t: Tabs) -> Did:
  match p:
    case Some{Q.Packet{head, parts}}: Low.parts(parts, k, head, Tabs.set(t, k, Slot.idle{}), Nil{})
    case None{}: Did.bad{}

# how a program stopped (Raw.stop), after a slice or a replay
def Low.stopped(ns: List<&2, Nat>, t: Tabs) -> Did:
  match ns:
    case Con{1n, Con{n, Nil{}}}: Did.named(Tabs.fresh(t, n), r => H.Answer.halt{r})
    case Con{2n, Nil{}}: Did.say{t, H.Answer.out_of_memory{}}
    case Con{3n, Nil{}}: Did.say{t, H.Answer.out_of_stack{}}
    case Con{4n, Nil{}}: Did.say{t, H.Answer.refused{}}
    case Con{5n, Nil{}}: Did.say{t, H.Answer.no_result{}}
    case Con{6n, Nil{}}: Did.say{t, H.Answer.trap{}}
    case Con{7n, Nil{}}: Did.say{t, H.Answer.not_done{}}
    case _: Did.bad{}

def Low.collected(+k: Nat, ns: List<&2, Nat>, t: Tabs) -> Did:
  match ns:
    case Con{0n, Con{_, bs}}: Low.packet(k, Q.Packet.read(Numbers.bytes(bs)), t)
    case Con{9n, Nil{}}: Did.say{Tabs.set(t, k, Slot.ended{}), H.Answer.lost{}}
    case other: Low.stopped(other, Tabs.set(t, k, Slot.ended{}))

def Low.yes(n: Nat) -> H.Answer:
  H.Answer.bit{Nat.is_eq(n, 1n)}

def Low.hears(w: Wait, ns: Maybe<&2, List<&2, Nat>>, t: Tabs) -> Did:
  match w ns:
    case Wait.start{k} Some{Con{1n, Nil{}}}: Did.say{Tabs.set(t, k, Slot.idle{}), H.Answer.ok{}}
    case Wait.start{k} Some{Con{0n, Nil{}}}: Did.say{Tabs.set(t, k, Slot.gone{}), H.Answer.lost{}}
    case Wait.choice{k} Some{Con{yes, Con{mark, Nil{}}}}: Did.say{Tabs.marked(t, k, mark), Low.yes(yes)}
    case Wait.ended{} Some{Con{yes, Nil{}}}: Did.say{t, Low.yes(yes)}
    case Wait.collect{k} Some{ns}: Low.collected(k, ns, t)
    case Wait.ask{} Some{Con{1n, Con{n, Nil{}}}}: Did.named(Tabs.fresh(t, n), r => H.Answer.region{r})
    case Wait.ask{} Some{Con{0n, Nil{}}}: Did.say{t, H.Answer.yield{}}
    case Wait.restore{} Some{Con{8n, Nil{}}}: Did.say{t, H.Answer.yield{}}
    case Wait.restore{} Some{ns}: Low.stopped(ns, t)
    case _ _: Did.bad{}

# The run
# -------

# the end with the numbers ns (Raw.end)
def Low.ends(~C: Data, ns: List<&2, Nat>) -> H.Pulse<Low<C>>:
  H.Pulse.end{Low.over{}, Oc.Outcome.halt{Nil{}, Raw.Raw.write(ns)}}

# no number of Raw.end: unsupported
def Low.wrong(~C: Data) -> H.Pulse<Low<C>>:
  Low.ends(~C, Nil{})

def Low.result(s: Maybe<&2, Spot>) -> List<&2, Nat>:
  match s:
    case Some{Spot{h, n}}: [1n, h, 0n, n]
    case None{}: Nil{}

def Low.end(t: Tabs, a: H.Answer) -> List<&2, Nat>:
  match a:
    case H.Answer.halt{r}: Low.result(Tabs.spot(t, r))
    case H.Answer.out_of_memory{}: [2n]
    case H.Answer.out_of_stack{}: [3n]
    case H.Answer.refused{}: [4n]
    case H.Answer.no_result{}: [5n]
    case H.Answer.trap{}: [6n]
    case H.Answer.not_done{}: [7n]
    case H.Answer.yield{}: [8n]
    case _: Nil{}

# the operations that wait go out first: the end holds only if each of them has a meaning
def Low.done(~C: Data, +t: Tabs, +a: H.Answer) -> H.Pulse<Low<C>>:
  match t:
    case Tabs{_, _, _, _, _, _, _, _, Nil{}}: Low.ends(~C, Low.end(t, a))
    case Tabs{_, _, _, _, _, _, _, _, Con{_, _}}: Low.sends(~C, t, u => Low.acts{u, H.Action.done{a}})

# As Answer.next: unsupported and not_done end the run
def Low.heard(~C: Data, t: Tabs, a: H.Answer, more: Tabs -> H.Answer -> H.Pulse<Low<C>>) -> H.Pulse<Low<C>>:
  match a:
    case H.Answer.unsupported{}: Low.wrong(~C)
    case H.Answer.not_done{}: Low.ends(~C, [7n])
    case other: more(t)(other)

def Low.did(~C: Data, d: Did, c: C, more: C -> Tabs -> H.Answer -> H.Pulse<Low<C>>) -> H.Pulse<Low<C>>:
  match d:
    case Did.say{t, a}: Low.heard(~C, t, a, more(c))
    case Did.send{t, w}: Low.sends(~C, t, u => Low.waits{u, w, c})
    case Did.bad{}: Low.wrong(~C)

# left: how many requests without a message one turn may still do. After the last one an empty message goes out, so each turn ends
def Low.go(~C: Data, ~next: C -> H.Answer -> H.Action<C>, left: Nat, t: Tabs, action: H.Action<C>) -> H.Pulse<Low<C>>:
  match left action:
    case _ H.Action.done{a}: Low.done(~C, t, a)
    case 0n H.Action.send{c, q}: Low.sends(~C, t, u => Low.acts{u, H.Action.send{c, q}})
    case 1n+n H.Action.send{c, q}: Low.did(~C, Low.does(t, q), c, d => u => a => Low.go(~C, ~next, n, u, next(d)(a)))

def Low.most() -> Nat:
  1000n

def Low.size(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ns: Maybe<&2, List<&2, Nat>>, links: Ct.Links(), action: H.Action<C>) -> H.Pulse<Low<C>>:
  match ns:
    case Some{Con{n, Nil{}}}: Low.go(~C, ~next, Low.most(), Tabs.new(n, links), action)
    case _: Low.wrong(~C)

def Low.start(~C: Data, action: H.Action<C>, links: Ct.Links()) -> Low<C>:
  Low.begins{links, action}

def Low.step(~C: Data, ~next: C -> H.Answer -> H.Action<C>, s: Low<C>, bs: T.Bytes()) -> H.Pulse<Low<C>>:
  match s:
    case Low.begins{links, action}: Low.size(~C, ~next, Raw.Raw.read(bs), links, action)
    case Low.acts{t, action}: Low.go(~C, ~next, Low.most(), t, action)
    case Low.waits{t, w, c}: Low.did(~C, Low.hears(w, Raw.Raw.read(bs), t), c, d => u => a => Low.go(~C, ~next, Low.most(), u, next(d)(a)))
    case Low.over{}: Low.wrong(~C)
