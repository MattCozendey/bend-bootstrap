# Attacks on the lemmas on the host of a pair (src/Targets/Pair/Model/host.bend), in a small world. The lemmas are in pair-host-laws.txt.
# Check: copy to src/host_lemmas.bend, then tools/bend-synth/chk.sh. The proofs are in src/Targets/Pair/Model/proofs/.

import Base
import ./Shared/tree.bend as Tr
import ./Shared/tree_nat.bend as Tn
import ./Shared/shared.bend as Sd
import ./Shared/proofs/kit.bend as K
import ./Targets/shared/target.bend as T
import ./Targets/shared/reach.bend as R
import ./Targets/shared/outcome.bend as Oc
import ./Targets/Pair/Model/host.bend as H
import ./Targets/Pair/Model/proofs/host.bend as S
import ./Targets/Pair/Model/proofs/facts.bend as F
import ./Targets/Pair/Model/proofs/alone.bend as Al

# A SMALL WORLD FOR THE ATTACKS
# -----------------------------

type World is Data:
  World{t: H.Regions(), mem: T.Bytes()}

def b(n: Nat) -> Word(8n):
  Sd.Word.from_nat(8n, n)

def World.table(e: World) -> H.Regions():
  match e:
    case World{t, _}:
      t

# the bytes from a to a + n, when the memory has them all
def slice(+m: T.Bytes(), +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(a, n), List.length(&2, Word(8n), m)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), m, a), n)}, None{})

def World.local(e: World, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match e:
    case World{_, m}:
      slice(m, a, n)

# keep gives the kept range the number 10 + that of the old one
def keeps(xs: List<&2, H.Range>, +t: H.Regions()) -> Maybe<&2, H.Regions()>:
  match xs:
    case Nil{}:
      Some{t}
    case Con{H.Range{+i, +v, +a, +n}, rest}:
      Maybe.bind(&2, H.Backing, H.Regions(), H.Range.lookup(H.Range{i, v, a, n}, t), s => keeps(rest, Tn.Tree.nat.add(~H.Backing, t, Nat.add(10n, i), s)))

def drops(xs: List<&2, H.Range>, +t: H.Regions()) -> H.Regions():
  match xs:
    case Nil{}:
      t
    case Con{H.Range{i, _, _, _}, rest}:
      drops(rest, Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, t, i, None{}))

def World.change(e: World, c: H.Change) -> Maybe<&2, World>:
  match e c:
    case World{t, +m} H.Change{ks, +ds}:
      Maybe.map(&2, H.Regions(), World, s => World{drops(ds, s), m}, keeps(ks, t))

# the machines 0, 1 and 4 read each other always, 2 is read between its slices, 3 is never read
def World.route(e: World, owner: Nat, slot: Nat) -> Maybe<&2, R.Reach>:
  match owner:
    case 2n:
      Some{R.Reach.between{}}
    case 3n:
      Some{R.Reach.never{}}
    case _:
      Some{R.Reach.always{}}

# a machine starts with four bytes of its number
def World.start(e: World, k: Nat) -> Maybe<&2, T.Bytes()>:
  Some{List.replicate(Word(8n), 4n, b(k))}

def poke(m: T.Bytes(), a: Nat) -> T.Bytes():
  match m a:
    case Nil{} _:
      Nil{}
    case Con{_, r} 0n:
      Con{b(99n), r}
    case Con{x, r} 1n+p:
      Con{x, poke(r, p)}

# the first byte of the input is the address that the slice writes. A write that is not safe is forbidden
def poked(ok: Bool, m: T.Bytes(), a: Nat, q: T.Bytes()) -> Maybe<&2, H.Pulse<T.Bytes()>>:
  match ok:
    case True{}:
      Some{H.Pulse.reply{poke(m, a), q}}
    case False{}:
      None{}

# 7 is a trap of the program
def driven(b: Bool, ok: Bool, x: T.Bytes(), a: Nat, q: T.Bytes()) -> Maybe<&2, H.Pulse<T.Bytes()>>:
  match b:
    case True{}:
      Some{H.Pulse.end{x, Oc.Outcome.trap{}}}
    case False{}:
      poked(ok, x, a, q)

# no input is a halt
def World.drive(e: World, k: Nat, l: H.Live, w: Bool, x: T.Bytes(), i: T.Bytes()) -> Maybe<&2, H.Pulse<T.Bytes()>>:
  match i:
    case Nil{}:
      Some{H.Pulse.end{x, Oc.Outcome.halt{Nil{}, Nil{}}}}
    case Con{+a, r}:
      driven(Nat.is_eq(Word.to_nat(8n, a), 7n), H.Live.safe(l, Word.to_nat(8n, a), 1n), x, Word.to_nat(8n, a), r)

# a reply gives the range k, with the bytes 1 and 2 of the machine k
def World.put(e: World, +k: Nat, p: H.Pulse<T.Bytes()>) -> H.Response<World>:
  match e p:
    case World{t, m} H.Pulse.reply{_, q}:
      H.Response{World{Tn.Tree.nat.add(~H.Backing, t, k, H.Backing{Some{k}, 1n, 1n, 2n}), m}, H.Answer.output{q, Nil{}}}
    case World{t, m} H.Pulse.end{_, Oc.Outcome.trap{}}:
      H.Response{World{t, m}, H.Answer.trap{}}
    case World{t, m} H.Pulse.end{_, _}:
      H.Response{World{t, m}, H.Answer.ok{}}

def World.publish(e: World, k: Nat, ps: H.Ports(), p: H.Pulse<T.Bytes()>) -> H.Response<World>:
  World.put(e, k, p)

def World.ask(e: World, bs: T.Bytes()) -> H.Response<World>:
  H.Response{e, H.Answer.output{bs, Nil{}}}

def World.other(e: World, q: H.Request) -> H.Response<World>:
  H.Response{e, H.Answer.ok{}}

def W() -> Data:
  H.Host<World, T.Bytes()>

def World.read(x: T.Bytes(), a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  slice(x, a, n)

def after(h: W(), qs: List<&2, H.Request>) -> W():
  S.Host.after(~World, ~T.Bytes(), ~World.table, ~World.change, ~World.route, ~World.read, ~World.local, ~World.start, ~World.drive, ~World.publish, ~World.ask, ~World.other, h, qs)

def answer(h: W(), q: H.Request) -> H.Answer:
  S.Response.answer(W(), H.Host.perform(~World, ~T.Bytes(), ~World.table, ~World.change, ~World.route, ~World.read, ~World.local, ~World.start, ~World.drive, ~World.publish, ~World.ask, ~World.other, h, q))

def at(h: W(), +o: Nat, +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  F.Host.at(~World, ~T.Bytes(), ~World.read, ~World.local, h, H.Backing{Some{o}, 0n, a, n})

def zero() -> W():
  S.Host.opened(World, T.Bytes(), World{Tr.Tree.none{}, Nil{}})

def go(+k: Nat, ks: List<&2, H.Range>, ds: List<&2, H.Range>, i: H.Input) -> H.Request:
  H.Request.step{k, H.Change{ks, ds}, i}

# a slice of the slot k that writes at a
def pokes(+k: Nat, a: Nat) -> H.Request:
  go(k, Nil{}, Nil{}, H.Input.byte{b(a), H.Input.end{}})

# the machine k is started and has published its range k
def ready(+k: Nat) -> List<&2, H.Request>:
  [H.Request.collect{k}, pokes(k, 0n), H.Request.start{k}]

def range(k: Nat) -> H.Range:
  H.Range{k, 1n, 0n, 2n}

# a slice of the slot k that writes at 3 and binds the range r
def binds(+k: Nat, r: H.Range) -> H.Request:
  go(k, Nil{}, Nil{}, H.Input.byte{b(3n), H.Input.bind{r, H.Input.end{}}})

def Seen(x: Maybe<&2, T.Bytes()>, xs: Maybe<&2, T.Bytes()>) -> Data:
  {x == xs : Maybe<&2, T.Bytes()>}

def Answers(h: W(), q: H.Request, a: H.Answer) -> Data:
  {answer(h, q) == a : H.Answer}

def all(xs: List<&2, List<&2, H.Request>>) -> List<&2, H.Request>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      List.append(&2, H.Request, x, all(rest))

# 0 and 1 are ready, and 0 runs with a view of the range of 1
def viewed() -> W():
  after(zero(), all([[binds(0n, range(1n))], [H.Request.start{0n}], ready(1n)]))

# AN OWNER THAT IS READ
# A stop is refused while a view names the owner, also under Always
def read_before() -> Seen(at(viewed(), 1n, 1n, 2n), Some{[b(1n), b(1n)]}):
  {==}

def read_no_stop() -> Answers(viewed(), H.Request.stop{1n}, H.Answer.unsupported{}):
  {==}

def read_after() -> Seen(at(after(viewed(), [H.Request.stop{1n}]), 1n, 1n, 2n), Some{[b(1n), b(1n)]}):
  {==}

# the owner ends on its own while it is read: its slice with no input is a halt
def ended() -> W():
  after(viewed(), [H.Request.collect{1n}, go(1n, Nil{}, Nil{}, H.Input.end{})])

def ended_reads() -> Seen(at(ended(), 1n, 1n, 2n), Some{[b(1n), b(1n)]}):
  {==}

def ended_no_stop() -> Answers(ended(), H.Request.stop{1n}, H.Answer.unsupported{}):
  {==}

def ended_no_launch() -> Answers(ended(), pokes(1n, 3n), H.Answer.unsupported{}):
  {==}

def ended_no_start() -> Answers(ended(), H.Request.start{1n}, H.Answer.unsupported{}):
  {==}

# the range of an ended owner can still be bound
def ended_binds() -> Answers(after(ended(), [H.Request.start{4n}]), binds(4n, range(1n)), H.Answer.ok{}):
  {==}

# after the last view, a stop frees it, and then its range reads nothing. This is the one way to None
def ended_stop() -> Answers(after(ended(), [H.Request.collect{0n}]), H.Request.stop{1n}, H.Answer.ok{}):
  {==}

def ended_gone() -> Seen(at(after(ended(), [H.Request.stop{1n}, H.Request.collect{0n}]), 1n, 1n, 2n), None{}):
  {==}

# the range of a stopped owner is still in the table, but no launch gets it
def gone_no_bind() -> Answers(after(ended(), [H.Request.start{4n}, H.Request.stop{1n}, H.Request.collect{0n}]), binds(4n, range(1n)), H.Answer.unsupported{}):
  {==}

# TWO VIEWS OF ONE OWNER UNDER ALWAYS, FROM TWO SLOTS
# one of them ends: the other one still keeps the bytes and the owner
def pair_views() -> W():
  after(viewed(), [H.Request.collect{0n}, H.Request.change{H.Change{Nil{}, [range(1n)]}}, binds(4n, range(1n)), H.Request.start{4n}])

def pair_no_write() -> Answers(pair_views(), pokes(1n, 1n), H.Answer.unsupported{}):
  {==}

def pair_no_stop() -> Answers(pair_views(), H.Request.stop{1n}, H.Answer.unsupported{}):
  {==}

def pair_reads() -> Seen(at(pair_views(), 1n, 1n, 2n), Some{[b(1n), b(1n)]}):
  {==}

# A VIEW OF A VIEW
# 4 reads 0, while 0 runs and reads 1
def nested() -> W():
  after(zero(), all([[binds(4n, range(0n)), binds(0n, range(1n))], [H.Request.start{4n}], ready(0n), ready(1n)]))

def nested_reads() -> Seen(at(nested(), 0n, 1n, 2n), Some{[b(0n), b(0n)]}):
  {==}

def nested_no_stop() -> Answers(nested(), H.Request.stop{1n}, H.Answer.unsupported{}):
  {==}

# 0 is done: 1 is free, and 0 is still kept by 4
def nested_inner_stop() -> Answers(after(nested(), [H.Request.collect{0n}]), H.Request.stop{1n}, H.Answer.ok{}):
  {==}

def nested_outer_no_stop() -> Answers(after(nested(), [H.Request.collect{0n}]), H.Request.stop{0n}, H.Answer.unsupported{}):
  {==}

def nested_no_write() -> Answers(after(nested(), [H.Request.collect{0n}]), pokes(0n, 1n), H.Answer.unsupported{}):
  {==}

# A RANGE THAT IS DROPPED AND ISSUED AGAIN AT THE SAME PLACE
def dropped() -> W():
  after(zero(), Con{H.Request.change{H.Change{Nil{}, [range(1n)]}}, ready(1n)})

# the same name finds the same place again, with other bytes
def again() -> W():
  after(dropped(), [H.Request.collect{1n}, pokes(1n, 2n)])

def look(h: W(), r: H.Range) -> Maybe<&2, H.Backing>:
  H.Range.lookup(r, World.table(S.Host.env(World, T.Bytes(), h)))

def again_place() -> {look(again(), range(1n)) == look(after(zero(), ready(1n)), range(1n)) : Maybe<&2, H.Backing>}:
  {==}

def again_bytes() -> Seen(at(again(), 1n, 1n, 2n), Some{[b(1n), b(99n)]}):
  {==}

# so 1a must ask for the range at each state between, and one of them has none
def again_gap() -> {look(dropped(), range(1n)) == None{} : Maybe<&2, H.Backing>}:
  {==}

# with no gap the bytes cannot change: the slice that writes them is forbidden
def again_no_gap() -> Answers(after(zero(), ready(1n)), pokes(1n, 2n), H.Answer.unsupported{}):
  {==}

# a launch that drops the range itself does not free it for its own slice
def again_own_drop() -> Answers(after(zero(), ready(1n)), go(1n, Nil{}, [range(1n)], H.Input.byte{b(2n), H.Input.end{}}), H.Answer.unsupported{}):
  {==}

# under Between the owner cannot stop while a view reads it
def between_no_stop() -> Answers(after(zero(), all([[binds(0n, range(2n))], [H.Request.start{0n}], ready(2n)])), H.Request.stop{2n}, H.Answer.unsupported{}):
  {==}

# and it cannot be launched
def between_no_launch() -> Answers(after(zero(), all([[binds(0n, range(2n))], [H.Request.start{0n}], ready(2n)])), pokes(2n, 3n), H.Answer.unsupported{}):
  {==}

# two views of one region: two readers, and one collect frees both
def two_views() -> {S.port(S.Host.ports(World, T.Bytes(), after(zero(), all([[go(0n, Nil{}, Nil{}, H.Input.byte{b(3n), H.Input.bind{range(2n), H.Input.bind{range(2n), H.Input.end{}}}})], [H.Request.start{0n}], ready(2n)]))), 2n) == Some{H.Port.idle{2n}} : S.MP()}:
  {==}

def two_views_free() -> {S.port(S.Host.ports(World, T.Bytes(), after(zero(), all([[H.Request.collect{0n}, go(0n, Nil{}, Nil{}, H.Input.byte{b(3n), H.Input.bind{range(2n), H.Input.bind{range(2n), H.Input.end{}}}})], [H.Request.start{0n}], ready(2n)]))), 2n) == Some{H.Port.idle{0n}} : S.MP()}:
  {==}

# three slots: 0 and 4 read 2 at the same time, and one collect frees one reader
def three_slots() -> {S.port(S.Host.ports(World, T.Bytes(), after(zero(), all([[H.Request.collect{0n}, binds(4n, range(2n)), binds(0n, range(2n))], [H.Request.start{4n}, H.Request.start{0n}], ready(2n)]))), 2n) == Some{H.Port.idle{1n}} : S.MP()}:
  {==}

# the owner runs again under Always: a write into the bytes that are read is forbidden, one beside them is not
def write_inside() -> Answers(viewed(), pokes(1n, 1n), H.Answer.unsupported{}):
  {==}

def write_beside() -> Answers(viewed(), pokes(1n, 3n), H.Answer.ok{}):
  {==}

# the range is dropped while the view reads it: the view keeps the bytes
def write_dropped() -> Answers(after(viewed(), [H.Request.change{H.Change{Nil{}, [range(1n)]}}]), pokes(1n, 2n), H.Answer.unsupported{}):
  {==}

# after the end of the view nothing keeps them
def write_after() -> Answers(after(viewed(), [H.Request.collect{0n}, H.Request.change{H.Change{Nil{}, [range(1n)]}}]), pokes(1n, 2n), H.Answer.ok{}):
  {==}

# a part is kept while the owner runs, then the whole is dropped, also the one of the next collect: only the part stays
def write_part() -> Answers(after(zero(), Con{H.Request.change{H.Change{Nil{}, [range(1n)]}}, Con{H.Request.collect{1n}, Con{H.Request.change{H.Change{[H.Range{1n, 1n, 1n, 1n}], [range(1n)]}}, Con{pokes(1n, 3n), ready(1n)}}}}), pokes(1n, 2n), H.Answer.unsupported{}):
  {==}

def write_no_part() -> Answers(after(zero(), Con{H.Request.change{H.Change{Nil{}, [range(1n)]}}, Con{H.Request.collect{1n}, Con{H.Request.change{H.Change{[H.Range{1n, 1n, 1n, 1n}], [range(1n)]}}, Con{pokes(1n, 3n), ready(1n)}}}}), pokes(1n, 1n), H.Answer.ok{}):
  {==}

# the same slot as owner and reader
def own_range() -> Answers(after(zero(), ready(1n)), binds(1n, range(1n)), H.Answer.unsupported{}):
  {==}

# an empty range keeps no byte, also at the end of the range, and its view is counted
def empty_range() -> Answers(after(zero(), all([[H.Request.start{0n}], ready(1n)])), binds(0n, H.Range{1n, 1n, 2n, 0n}), H.Answer.ok{}):
  {==}

def empty_keeps_nothing() -> Answers(after(zero(), all([[H.Request.change{H.Change{Nil{}, [range(1n)]}}, binds(0n, H.Range{1n, 1n, 2n, 0n})], [H.Request.start{0n}], ready(1n)])), pokes(1n, 2n), H.Answer.ok{}):
  {==}

# a range past the end of its region
def past_end() -> Answers(after(zero(), all([[H.Request.start{0n}], ready(1n)])), binds(0n, H.Range{1n, 1n, 1n, 2n}), H.Answer.unsupported{}):
  {==}

# a second collect, and a slot that is started again
def collect_twice() -> Answers(after(zero(), ready(1n)), H.Request.collect{1n}, H.Answer.unsupported{}):
  {==}

def start_again() -> Answers(after(zero(), Con{H.Request.stop{1n}, ready(1n)}), H.Request.start{1n}, H.Answer.unsupported{}):
  {==}

# an empty view names its owner, too: no stop while it is mapped
def empty_no_stop() -> Answers(after(zero(), all([[binds(0n, H.Range{1n, 1n, 2n, 0n})], [H.Request.start{0n}], ready(1n)])), H.Request.stop{1n}, H.Answer.unsupported{}):
  {==}

# an empty range at the end of the memory reads no bytes, and it is not None
def empty_reads() -> Seen(at(after(zero(), ready(1n)), 1n, 4n, 0n), Some{Nil{}}):
  {==}

# WHICH ENDS THE LOOP SEES
# This coordinator sends its list, whatever the answers are, and ends with the last answer
def script(qs: List<&2, H.Request>, a: H.Answer) -> H.Action<List<&2, H.Request>>:
  match qs:
    case Nil{}:
      H.Action.done{a}
    case Con{q, rest}:
      H.Action.send{rest, q}

def runs(qs: List<&2, H.Request>) -> H.Answer:
  S.Response.answer(W(), H.Loop(~List<&2, H.Request>, ~script, ~World, ~T.Bytes(), ~World.table, ~World.change, ~World.route, ~World.read, ~World.local, ~World.start, ~World.drive, ~World.publish, ~World.ask, ~World.other, 20n, zero(), script(qs, H.Answer.ok{})))

def Ends(qs: List<&2, H.Request>, a: H.Answer) -> Data:
  {runs(qs) == a : H.Answer}

# a helper traps and nobody collects it: the slice of the other slot gives its own answer
def trap_unseen() -> Ends([H.Request.start{4n}, H.Request.start{1n}, pokes(4n, 7n), pokes(1n, 0n), H.Request.collect{1n}], H.Answer.output{Nil{}, Nil{}}):
  {==}

# the same with a helper that gives a reply
def reply_unseen() -> Ends([H.Request.start{4n}, H.Request.start{1n}, pokes(4n, 0n), pokes(1n, 0n), H.Request.collect{1n}], H.Answer.output{Nil{}, Nil{}}):
  {==}

# a trap is the answer of its collect
def trap_seen() -> Ends([H.Request.start{4n}, pokes(4n, 7n), H.Request.collect{4n}], H.Answer.trap{}):
  {==}

# and the coordinator goes on after it
def trap_goes_on() -> Ends([H.Request.start{4n}, pokes(4n, 7n), H.Request.collect{4n}, H.Request.start{1n}], H.Answer.ok{}):
  {==}

# a slot that trapped cannot run again, but its memory can still be read
def trap_no_launch() -> Answers(after(zero(), [H.Request.collect{4n}, pokes(4n, 7n), H.Request.start{4n}]), pokes(4n, 0n), H.Answer.unsupported{}):
  {==}

def trap_reads() -> Seen(at(after(zero(), [H.Request.collect{4n}, pokes(4n, 7n), H.Request.start{4n}]), 4n, 1n, 2n), Some{[b(4n), b(4n)]}):
  {==}

# a forbidden step ends the run at its launch: the start after it is never sent
def forbidden_ends() -> Ends([H.Request.start{1n}, pokes(1n, 0n), H.Request.collect{1n}, pokes(1n, 1n), H.Request.start{4n}], H.Answer.unsupported{}):
  {==}

# the views of a slice that nobody collects still count: its owner cannot be stopped. So never collected is not the same as never launched
def uncollected_blocks_stop() -> Answers(after(viewed(), [H.Request.collect{1n}, pokes(1n, 3n)]), H.Request.stop{1n}, H.Answer.unsupported{}):
  {==}

# the premise of 4e: true for a run that leaves the helper alone, and false for one that collects it
def collects(qs: List<&2, H.Request>, k: Nat) -> Bool:
  Al.Loop.collects(~List<&2, H.Request>, ~script, ~World, ~T.Bytes(), ~World.table, ~World.change, ~World.route, ~World.read, ~World.local, ~World.start, ~World.drive, ~World.publish, ~World.ask, ~World.other, 20n, zero(), script(qs, H.Answer.ok{}), k)

def premise_holds() -> {collects([H.Request.start{4n}, H.Request.start{1n}, pokes(4n, 7n), pokes(1n, 0n), H.Request.collect{1n}], 4n) == False{} : Bool}:
  {==}

def premise_fails() -> {collects([H.Request.start{4n}, pokes(4n, 7n), H.Request.collect{4n}], 4n) == True{} : Bool}:
  {==}

# a collect that is never sent, since the run ended before it, does not count
def premise_after_end() -> {collects([H.Request.start{4n}, pokes(4n, 0n), pokes(4n, 0n), H.Request.collect{4n}], 4n) == False{} : Bool}:
  {==}

# 4e itself in this world: the helper 4 trapped, and with a halt in its place all else is the same
def helper() -> W():
  after(zero(), [H.Request.start{1n}, H.Request.start{4n}])

def rest() -> H.Action<List<&2, H.Request>>:
  script([pokes(1n, 0n), H.Request.collect{1n}], H.Answer.ok{})

def instance() -> Al.Unseen(~List<&2, H.Request>, ~script, ~World, ~T.Bytes(), ~World.table, ~World.change, ~World.route, ~World.read, ~World.local, ~World.start, ~World.drive, ~World.publish, ~World.ask, ~World.other, 20n, S.Host.step(~World, ~T.Bytes(), ~World.table, ~World.change, ~World.route, ~World.read, ~World.local, ~World.start, ~World.drive, ~World.publish, ~World.ask, ~World.other, helper(), H.Request.step{4n, H.Change{Nil{}, Nil{}}, H.Input.byte{b(7n), H.Input.end{}}}), rest(), 4n, H.Pulse.end{Nil{}, Oc.Outcome.halt{Nil{}, Nil{}}}):
  Al.launch.is_unseen(~List<&2, H.Request>, ~script, ~World, ~T.Bytes(), ~World.table, ~World.change, ~World.route, ~World.read, ~World.local, ~World.start, ~World.drive, ~World.publish, ~World.ask, ~World.other, 20n, helper(), rest(), 4n, Nil{}, Nil{}, H.Input.byte{b(7n), H.Input.end{}}, H.Pulse.end{Nil{}, Oc.Outcome.halt{Nil{}, Nil{}}}, {==}, {==})
