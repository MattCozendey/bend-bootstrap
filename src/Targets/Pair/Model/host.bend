import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../../Shared/shared.bend as Sd

# Trusted boundary of a physical link. Slots identify actual role instances.
# Their programs, engines, reach in both directions and input are fixed by
# the session. A nested coordinator uses the same operations on its leaves.
type Waits is Data:
  Waits{lost: Bool}

type Policy is Data:
  Policy{choices: List<&2, Bool>, waits: List<&2, List<&2, Waits>>, order: List<&2, Bool>, losses: List<&2, Bool>}

type Driver<-M: Data, -H: Data> is Data:
  Driver{main: M, trial: M, helper: Maybe<&2, H>, links: R.Links, policy: Policy}

type Side is Data:
  Side.main{}
  Side.helper{}

type Clock is Data:
  Clock{main: Bool, helper: Bool}

def Reach.from(l: R.Links, owner: Side) -> R.Reach:
  match l owner:
    case R.Links{out, _} Side.main{}: out
    case R.Links{_, back} Side.helper{}: back

# The coordinator receives only these descriptors. A region names a live
# immutable backing. Reusing the number changes the generation.
type Range is Data:
  Range{region: Nat, generation: Nat, offset: Nat, size: Nat}

# One batch per step. Only short control fields travel as immediate bytes.
# A copy transfers directly between the two memories. A bind is read-only.
type Input is Data:
  Input.end{}
  Input.byte{b: Word(8n), tail: Input}
  Input.copy{source: Range, tail: Input}
  Input.bind{source: Range, tail: Input}

# Consume the next item from just this stream. A new join selects the next
# wait list in constant time, discarding any unused waits on the old list.
# The coordinator keeps an unspent choice across intermediate steps.
type Decision is Data:
  Decision.choice{}
  Decision.join{}
  Decision.wait{}
  Decision.order{}
  Decision.loss{}

# Two requests per handover. Collect publishes all new ranges and their
# bounded headers together. Step carries the entire input and lifetime
# changes. A final release without another step uses a separate change.
type Change is Data:
  Change{keep: List<&2, Range>, drop: List<&2, Range>}

type Part is Data:
  Part{source: Range, head: T.Bytes()}

# start consumes the driver's assigned program and engine exactly once.
# step launches one slice. collect observes it after real completion or loss.
# No read or publication from that step is possible before collection.
# Keep before binding an input. Drop only after binding it. The views
# retain their own physical ranges until unmap. Empty changes are free.
# A copy needed after the producer restarts is made at collection while
# idle and then has an ownerless address in the host's private memory.
# ask hands a public range to the session. restore uses the untouched engine
# and the actual prefix of requests that reached the session, exactly once.
type Request is Data:
  Request.initial{}
  Request.links{link: Nat}
  Request.decision{link: Nat, which: Decision}
  Request.start{slot: Nat}
  Request.step{slot: Nat, change: Change, input: Input}
  Request.collect{slot: Nat}
  Request.change{change: Change}
  Request.stop{slot: Nat}
  Request.ask{source: Range}
  Request.restore{slot: Nat}

type Answer is Data:
  Answer.ok{}
  Answer.links{value: R.Links}
  Answer.bit{value: Maybe<&2, Bool>}
  Answer.output{head: T.Bytes(), parts: List<&2, Part>}
  Answer.region{source: Range}
  Answer.lost{}
  Answer.halt{out: Range}
  Answer.yield{}
  Answer.out_of_memory{}
  Answer.out_of_stack{}
  Answer.refused{}
  Answer.no_result{}
  Answer.unsupported{}
  Answer.trap{}
  Answer.not_done{}

# Each header is at most eight 64-bit control fields. A response with a
# longer header is invalid. Read the control vector once, never the values.
def Part.short(bs: T.Bytes()) -> Bool:
  Nat.is_le(List.length(&2, Word(8n), bs), 64n)

def Parts.short(xs: List<&2, Part>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Part{_, head}, tail}: Part.short(head) && Parts.short(tail)

def Answer.checked(+a: Answer) -> Answer:
  match a:
    case Answer.output{head, parts}:
      Bool.pick(Answer, Part.short(head) && Parts.short(parts), a, Answer.unsupported{})
    case _: a

# The host runs this loop with the compiled coordinator as next. One
# outstanding primitive may launch a step while another slot is running.
type Action<-C: Data> is Data:
  Action.send{state: C, request: Request}
  Action.done{out: Answer}

type Response<-H: Data> is Data:
  Response{host: H, answer: Answer}

def Answer.next(~H: Data, h: H, a: Answer, more: H -> Answer -> Response<H>) -> Response<H>:
  match a:
    case Answer.unsupported{}: Response{h, Answer.unsupported{}}
    case Answer.trap{}: Response{h, Answer.trap{}}
    case Answer.not_done{}: Response{h, Answer.not_done{}}
    case Answer.no_result{}: Response{h, Answer.no_result{}}
    case other: more(h)(other)

def Response.next(~H: Data, r: Response<H>, more: H -> Answer -> Response<H>) -> Response<H>:
  match r:
    case Response{h, a}: Answer.next(~H, h, Answer.checked(a), more)

# The same current registry is used to resolve every read and to protect
# the owner. No byte snapshot is associated with an address.
type Backing is Data:
  Backing{owner: Maybe<&2, Nat>, generation: Nat, address: Nat, size: Nat}

def Regions() -> Data:
  Tr.Tree<Maybe<&2, Backing>>

type Pin is Data:
  Pin{owner: Nat, a: Nat, n: Nat, between: Bool}

type Port is Data:
  Port.idle{readers: Nat}
  Port.running{pins: List<&2, Pin>}

def Ports() -> Data:
  Tr.Tree<Maybe<&2, Port>>

def Ports.open(+ps: Ports(), +slot: Nat) -> Maybe<&2, Ports()>:
  Bool.pick(Maybe<&2, Ports()>, Maybe.is_some(&2, Port, Tn.Tree.nat.get(~Port, ps, slot)),
    None{}, Some{Tn.Tree.nat.add(~Port, ps, slot, Port.idle{0n})})

def Port.busy(p: Maybe<&2, Port>) -> Bool:
  match p:
    case Some{Port.running{_}}: True{}
    case _: False{}

# Both flags are projections of one slot table, even with nested links.
def Ports.clock(+ps: Ports(), a: Nat, b: Nat) -> Clock:
  Clock{Port.busy(Tn.Tree.nat.get(~Port, ps, a)), Port.busy(Tn.Tree.nat.get(~Port, ps, b))}

type Live is Data:
  Live{slot: Nat, regions: Regions(), ports: Ports()}

def Backing.safe(b: Maybe<&2, Backing>, slot: Nat, start: Nat, end: Nat) -> Bool:
  match b:
    case Some{Backing{Some{owner}, _, +a, +n}}:
      Bool.not(Nat.is_eq(slot, owner)) || Nat.is_eq(n, 0n) || Nat.is_le(end, a) || Nat.is_le(Nat.add(a, n), start)
    case _: True{}

# Only the reference model visits all protected regions.
def Regions.safe(t: Regions(), +slot: Nat, +start: Nat, +end: Nat) -> Bool:
  match t:
    case Tr.Tree.none{}: True{}
    case Tr.Tree.node{b, l, r}:
      Backing.safe(b, slot, start, end) && Regions.safe(l, slot, start, end) && Regions.safe(r, slot, start, end)

def Pins.safe(xs: List<&2, Pin>, +slot: Nat, +start: Nat, +end: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Pin{owner, a, n, _}, rest}:
      Backing.safe(Some{Backing{Some{owner}, 0n, a, n}}, slot, start, end) && Pins.safe(rest, slot, start, end)

def Port.safe(p: Maybe<&2, Port>, slot: Nat, start: Nat, end: Nat) -> Bool:
  match p:
    case Some{Port.running{pins}}: Pins.safe(pins, slot, start, end)
    case _: True{}

def Ports.safe(ps: Ports(), +slot: Nat, +start: Nat, +end: Nat) -> Bool:
  match ps:
    case Tr.Tree.none{}: True{}
    case Tr.Tree.node{p, l, r}:
      Port.safe(p, slot, start, end) && Ports.safe(l, slot, start, end) && Ports.safe(r, slot, start, end)

def Live.safe(live: Live, +a: Nat, +n: Nat) -> Bool:
  match live:
    case Live{+slot, t, ps}:
      +end = Nat.add(a, n)
      Nat.is_eq(n, 0n) || (Regions.safe(t, slot, a, end) && Ports.safe(ps, slot, a, end))

def Range.cut(r: Range, source: Maybe<&2, Backing>) -> Maybe<&2, Backing>:
  match r source:
    case Range{_, +v, +a, +n} Some{Backing{owner, stamp, base, size}}:
      Bool.pick(Maybe<&2, Backing>, Nat.is_eq(v, stamp) && Nat.is_le(Nat.add(a, n), size),
        Some{Backing{owner, v, Nat.add(base, a), n}}, None{})
    case _ _: None{}

def Range.lookup(+r: Range, t: Regions()) -> Maybe<&2, Backing>:
  match r:
    case Range{i, _, _, _}: Range.cut(r, Tn.Tree.nat.get(~Backing, t, i))

# At collection the host saves this copy in private memory at dest.
# Use the assigned route and the stopped owner's current port and memory.
type Detached is Data:
  Detached{site: Backing, payload: T.Bytes()}

def Port.copy(p: Maybe<&2, Port>, dest: Backing, read: Unit -> Maybe<&2, T.Bytes()>) -> Maybe<&2, Detached>:
  match p:
    case Some{Port.idle{_}}: Maybe.map(&2, T.Bytes(), Detached, bs => Detached{dest, bs}, read(Unit{}))
    case _: None{}

def Backing.collect(source: Maybe<&2, Backing>, dest: Nat, ps: Ports(), reach: R.Reach,
  read: Maybe<&2, Nat> -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Maybe<&2, Detached>:
  match source reach:
    case Some{Backing{Some{+owner}, v, a, +n}} R.Reach.never{}:
      Port.copy(Tn.Tree.nat.get(~Port, ps, owner), Backing{None{}, v, dest, n}, _ => read(Some{owner})(a)(n))
    case _ _: None{}

# The reference machine sees the byte projection. A real bind aliases that
# immutable backing until unmap. Offsets and sizes are indexed. Unmapping
# discards the view and restores empty scratch without walking the backing.
type InputImage is Data:
  InputImage{mapped: Bool, bytes: T.Bytes(), ports: Ports(), pins: List<&2, Pin>}

def InputImage.add(bs: T.Bytes(), tail: Maybe<&2, InputImage>) -> Maybe<&2, InputImage>:
  match tail:
    case Some{InputImage{mapped, rest, ps, pins}}:
      Some{InputImage{mapped, List.append(&2, Word(8n), bs, rest), ps, pins}}
    case None{}: None{}

def InputImage.use(+a: Nat, +n: Nat, +owner: Nat, reach: Maybe<&2, R.Reach>, bind: Bool,
  +ps: Ports(), pins: List<&2, Pin>, mapped: Bool, rest: T.Bytes(), status: Maybe<&2, Port>,
  read: Maybe<&2, Nat> -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Maybe<&2, InputImage>:
  match reach bind status:
    case Some{R.Reach.between{}} True{} Some{Port.idle{count}}:
      Maybe.map(&2, T.Bytes(), InputImage, bs => InputImage{True{}, List.append(&2, Word(8n), bs, rest),
        Tn.Tree.nat.add(~Port, ps, owner, Port.idle{1n+count}), Con{Pin{owner, a, n, True{}}, pins}}, read(Some{owner})(a)(n))
    case Some{R.Reach.always{}} True{} Some{_}:
      Maybe.map(&2, T.Bytes(), InputImage, bs => InputImage{True{}, List.append(&2, Word(8n), bs, rest),
        ps, Con{Pin{owner, a, n, False{}}, pins}}, read(Some{owner})(a)(n))
    case Some{R.Reach.never{}} False{} Some{Port.idle{_}}:
      Maybe.map(&2, T.Bytes(), InputImage, bs => InputImage{mapped, List.append(&2, Word(8n), bs, rest), ps, pins}, read(Some{owner})(a)(n))
    case _ _ _: None{}

def InputImage.part(+slot: Nat, s: Maybe<&2, Backing>, bind: Bool, tail: Maybe<&2, InputImage>,
  read: Maybe<&2, Nat> -> Nat -> Nat -> Maybe<&2, T.Bytes()>, route: Nat -> Nat -> Maybe<&2, R.Reach>) -> Maybe<&2, InputImage>:
  match s bind tail:
    case Some{Backing{None{}, _, a, n}} False{} part:
      Maybe.bind(&2, T.Bytes(), InputImage, read(None{})(a)(n), bs => InputImage.add(bs, part))
    case Some{Backing{Some{+owner}, _, a, n}} mode Some{InputImage{mapped, rest, +ps, pins}}:
      InputImage.use(a, n, owner, Bool.pick(Maybe<&2, R.Reach>, Nat.is_eq(slot, owner), None{}, route(owner)(slot)),
        mode, ps, pins, mapped, rest, Tn.Tree.nat.get(~Port, ps, owner), read)
    case _ _ _: None{}

def Port.release(p: Port) -> Maybe<&2, Port>:
  match p:
    case Port.idle{1n+n}: Some{Port.idle{n}}
    case _: None{}

def Port.pins(p: Port) -> Maybe<&2, List<&2, Pin>>:
  match p:
    case Port.running{pins}: Some{pins}
    case _: None{}

# One decrement per between-view. A partial failure never publishes a table.
def Ports.release(pins: List<&2, Pin>, +ps: Ports()) -> Maybe<&2, Ports()>:
  match pins:
    case Nil{}: Some{ps}
    case Con{Pin{_, _, _, False{}}, tail}: Ports.release(tail, ps)
    case Con{Pin{+owner, _, _, True{}}, tail}:
      Maybe.bind(&2, Port, Ports(), Tn.Tree.nat.get(~Port, ps, owner),
        p => Maybe.bind(&2, Port, Ports(), Port.release(p),
          idle => Ports.release(tail, Tn.Tree.nat.add(~Port, ps, owner, idle))))

def Ports.stop(+ps: Ports(), +slot: Nat) -> Maybe<&2, Ports()>:
  Maybe.bind(&2, Port, Ports(), Tn.Tree.nat.get(~Port, ps, slot),
    p => Maybe.bind(&2, List<&2, Pin>, Ports(), Port.pins(p),
      pins => Ports.release(pins, Tn.Tree.nat.add(~Port, ps, slot, Port.idle{0n}))))

# A stopped role returns raw memory or a terminal outcome. The host exports
# the raw bytes and final output as fresh region references only.
type Pulse<-X: Data> is Data:
  Pulse.reply{x: X, bytes: T.Bytes()}
  Pulse.end{x: X, o: Oc.Outcome}

def InputImage.clear(bs: T.Bytes()) -> T.Bytes():
  match bs:
    case Nil{}: Nil{}
    case Con{_, rest}: Con{Sd.Word.from_nat(8n, 0n), InputImage.clear(rest)}

def List.rest(~A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: Nil{}
    case Con{_, rest}: rest

def Request.same(a: T.Bytes(), b: T.Bytes()) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x, xs} Con{y, ys}: Sd.Byte.is_eq(x, y) && Request.same(xs, ys)
    case _ _: False{}

def Request.allowed(saved: List<&2, T.Bytes()>, req: T.Bytes()) -> Bool:
  match saved:
    case Nil{}: True{}
    case Con{q, _}: Request.same(q, req)

def Request.final(saved: List<&2, T.Bytes()>, o: Oc.Outcome) -> Oc.Outcome:
  match saved o:
    case Con{_, _} Oc.Outcome.halt{_, _}: Oc.Outcome.unsupported{}
    case Con{_, _} Oc.Outcome.yield{_}: Oc.Outcome.unsupported{}
    case _ other: other

# Commit ports atomically on launch. Complete unmap before publication.
type Launch<-X: Data> is Data:
  Launch{ports: Ports(), pending: Pulse<X>}

def Port.launch(~X: Data, slot: Nat, p: Maybe<&2, Port>, input: Maybe<&2, InputImage>,
  step: Bool -> T.Bytes() -> Pulse<X>) -> Maybe<&2, Launch<X>>:
  match p input:
    case Some{Port.idle{0n}} Some{InputImage{mapped, bs, ps, pins}}:
      Some{Launch{Tn.Tree.nat.add(~Port, ps, slot, Port.running{pins}), step(mapped)(bs)}}
    case _ _: None{}

def Port.public(p: Maybe<&2, Port>, read: Unit -> Maybe<&2, T.Bytes()>) -> Maybe<&2, T.Bytes()>:
  match p:
    case Some{Port.idle{_}}: read(Unit{})
    case _: None{}

# The immutable program table and actual driver belong to env. An ended
# slot keeps the state from before its last slice until it is stopped.
type Actor<-X: Data> is Data:
  Actor{x: X, pending: Maybe<&2, Pulse<X>>}
  Actor.ended{x: X}

type Host<-E: Data, -X: Data> is Data:
  Host{env: E, ports: Ports(), actors: Tr.Tree<Maybe<&2, Actor<X>>>}

def Host.bad(~E: Data, ~X: Data, h: Host<E, X>) -> Response<Host<E, X>>:
  Response{h, Answer.unsupported{}}

def Host.reply(~E: Data, ~X: Data, ps: Ports(), xs: Tr.Tree<Maybe<&2, Actor<X>>>, r: Response<E>) -> Response<Host<E, X>>:
  match r:
    case Response{env, a}: Response{Host{env, ps, xs}, a}

def Actor.read(~X: Data, actor: Actor<X>, read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match actor:
    case Actor{x, _}: read(x)(a)(n)
    case Actor.ended{x}: read(x)(a)(n)

def Host.public(owner: Maybe<&2, Nat>, ps: Ports(), read: Maybe<&2, Nat> -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match owner:
    case None{}: read(None{})(a)(n)
    case Some{+k}:
      Port.public(Tn.Tree.nat.get(~Port, ps, k), _ => read(Some{k})(a)(n))

def Host.start(~E: Data, ~X: Data, h: Host<E, X>, e: E, xs: Tr.Tree<Maybe<&2, Actor<X>>>, k: Nat,
  ps: Maybe<&2, Ports()>, resident: Maybe<&2, X>) -> Response<Host<E, X>>:
  match ps resident:
    case Some{ports} Some{x}:
      Response{Host{e, ports, Tn.Tree.nat.add(~Actor<X>, xs, k, Actor{x, None{}})}, Answer.ok{}}
    case Some{ports} None{}: Response{Host{e, ports, xs}, Answer.lost{}}
    case None{} _: Host.bad(~E, ~X, h)

def Pins.has(xs: List<&2, Pin>, +slot: Nat) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{Pin{owner, _, _, _}, rest}: Nat.is_eq(owner, slot) || Pins.has(rest, slot)

def Port.has(p: Maybe<&2, Port>, slot: Nat) -> Bool:
  match p:
    case Some{Port.running{pins}}: Pins.has(pins, slot)
    case _: False{}

# A pin of a running port names the slot, an always-view included.
def Ports.has(ps: Ports(), +slot: Nat) -> Bool:
  match ps:
    case Tr.Tree.none{}: False{}
    case Tr.Tree.node{p, l, r}: Port.has(p, slot) || Ports.has(l, slot) || Ports.has(r, slot)

# Only this frees the memory of a slot.
def Host.stop(~E: Data, ~X: Data, +h: Host<E, X>, +ps: Ports(), xs: Tr.Tree<Maybe<&2, Actor<X>>>, +k: Nat,
  p: Maybe<&2, Port>, e: E) -> Response<Host<E, X>>:
  match p:
    case Some{Port.idle{0n}}:
      Bool.pick(Response<Host<E, X>>, Ports.has(ps, k), Host.bad(~E, ~X, h),
        Response{Host{e, ps, Tn.Tree.nat.set(~Maybe<&2, Actor<X>>, ~None{}, xs, k, None{})}, Answer.ok{}})
    case _: Host.bad(~E, ~X, h)

def Host.read(~X: Data, xs: Tr.Tree<Maybe<&2, Actor<X>>>, read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  local: Nat -> Nat -> Maybe<&2, T.Bytes()>, owner: Maybe<&2, Nat>, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match owner:
    case None{}: local(a)(n)
    case Some{i}: Maybe.bind(&2, Actor<X>, T.Bytes(), Tn.Tree.nat.get(~Actor<X>, xs, i),
      actor => Actor.read(~X, actor, read, a, n))

def Host.expose(~E: Data, ~X: Data, h: Host<E, X>, +ps: Ports(), xs: Tr.Tree<Maybe<&2, Actor<X>>>, site: Maybe<&2, Backing>,
  read: Maybe<&2, Nat> -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ask: T.Bytes() -> Response<E>) -> Response<Host<E, X>>:
  match site:
    case None{}: Host.bad(~E, ~X, h)
    case Some{Backing{owner, _, a, n}}:
      Maybe.default(&2, Response<Host<E, X>>, Maybe.map(&2, T.Bytes(), Response<Host<E, X>>,
        bs => Host.reply(~E, ~X, ps, xs, ask(bs)), Host.public(owner, ps, read, a, n)), Host.bad(~E, ~X, h))

def Host.record(~E: Data, ~X: Data, h: Host<E, X>, xs: Tr.Tree<Maybe<&2, Actor<X>>>, k: Nat, x: X,
  result: Maybe<&2, Launch<X>>, after: Maybe<&2, E>) -> Response<Host<E, X>>:
  match result after:
    case Some{Launch{_, Pulse.end{_, Oc.Outcome.trap{}}}} _: Response{h, Answer.trap{}}
    case Some{Launch{_, Pulse.end{_, Oc.Outcome.unsupported{}}}} _: Host.bad(~E, ~X, h)
    case Some{Launch{_, Pulse.end{_, Oc.Outcome.not_done{}}}} _: Response{h, Answer.not_done{}}
    case Some{Launch{_, Pulse.end{_, Oc.Outcome.no_result{}}}} _: Response{h, Answer.no_result{}}
    case Some{Launch{ps, pending}} Some{env}:
      Response{Host{env, ps, Tn.Tree.nat.add(~Actor<X>, xs, k, Actor{x, Some{pending}})}, Answer.ok{}}
    case _ _: Host.bad(~E, ~X, h)

def InputImage.of(~E: Data, ~X: Data, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +e: E, +xs: Tr.Tree<Maybe<&2, Actor<X>>>,
  i: Input, +slot: Nat, ps: Ports(), +t: Regions()) -> Maybe<&2, InputImage>:
  match i:
    case Input.end{}: Some{InputImage{False{}, Nil{}, ps, Nil{}}}
    case Input.byte{b, tail}: InputImage.add([b], InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, slot, ps, t))
    case Input.bind{r, tail}:
      InputImage.part(slot, Range.lookup(r, t), True{}, InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, slot, ps, t),
        owner => a => n => Host.read(~X, xs, read, local(e), owner, a, n), route(e))
    case Input.copy{r, tail}:
      InputImage.part(slot, Range.lookup(r, t), False{}, InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, slot, ps, t),
        owner => a => n => Host.read(~X, xs, read, local(e), owner, a, n), route(e))

# drive: A step that writes where Live.safe is false must not run and must end the slice with trap or unsupported.
def Host.launch(~E: Data, ~X: Data, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, h: Host<E, X>, +ps: Ports(), +xs: Tr.Tree<Maybe<&2, Actor<X>>>, +k: Nat,
  current: Maybe<&2, Actor<X>>, e: Maybe<&2, E>, i: Input, drops: List<&2, Range>,
  registry: E -> Regions(), change: E -> Change -> Maybe<&2, E>, drive: E -> Nat -> Live -> Bool -> X -> T.Bytes() -> Pulse<X>) -> Response<Host<E, X>>:
  match current e:
    case Some{Actor{+x, None{}}} Some{+env}:
      +t = registry(env)
      Host.record(~E, ~X, h, xs, k, x, Port.launch(~X, k, Tn.Tree.nat.get(~Port, ps, k),
        InputImage.of(~E, ~X, ~route, ~read, ~local, env, xs, i, k, ps, t), mapped => drive(env)(k)(Live{k, t, ps})(mapped)(x)),
        change(env)(Change{Nil{}, drops}))
    case _ _: Host.bad(~E, ~X, h)

def Host.collect(~E: Data, ~X: Data, h: Host<E, X>, xs: Tr.Tree<Maybe<&2, Actor<X>>>, +k: Nat, current: Maybe<&2, Actor<X>>,
  ps: Maybe<&2, Ports()>, publish: Ports() -> Pulse<X> -> Response<E>) -> Response<Host<E, X>>:
  match current ps:
    case Some{Actor{_, Some{Pulse.reply{+x, q}}}} Some{+ports}:
      Host.reply(~E, ~X, ports, Tn.Tree.nat.add(~Actor<X>, xs, k, Actor{x, None{}}), publish(ports)(Pulse.reply{x, q}))
    case Some{Actor{before, Some{Pulse.end{x, o}}}} Some{+ports}:
      Host.reply(~E, ~X, ports, Tn.Tree.nat.add(~Actor<X>, xs, k, Actor.ended{before}), publish(ports)(Pulse.end{x, o}))
    case _ _: Host.bad(~E, ~X, h)

def Host.perform(~E: Data, ~X: Data, ~registry: E -> Regions(), ~change: E -> Change -> Maybe<&2, E>,
  ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>,
  ~drive: E -> Nat -> Live -> Bool -> X -> T.Bytes() -> Pulse<X>, ~publish: E -> Nat -> Ports() -> Pulse<X> -> Response<E>,
  ~ask: E -> T.Bytes() -> Response<E>, ~external: E -> Request -> Response<E>,
  +h: Host<E, X>, q: Request) -> Response<Host<E, X>>:
  match h:
    case Host{+e, +ps, +xs}:
      match q:
        case Request.start{+k}:
          Host.start(~E, ~X, h, e, xs, k, Ports.open(ps, k), start(e)(k))
        case Request.step{+k, Change{keep, drops}, i}:
          Host.launch(~E, ~X, ~route, ~read, ~local, h, ps, xs, k, Tn.Tree.nat.get(~Actor<X>, xs, k), change(e)(Change{keep, Nil{}}),
            i, drops, registry, change, drive)
        case Request.collect{+k}:
          Host.collect(~E, ~X, h, xs, k, Tn.Tree.nat.get(~Actor<X>, xs, k), Ports.stop(ps, k), publish(e)(k))
        case Request.ask{r}:
          Host.expose(~E, ~X, h, ps, xs, Range.lookup(r, registry(e)),
            owner => a => n => Host.read(~X, xs, read, local(e), owner, a, n), ask(e))
        case Request.change{c}:
          Maybe.default(&2, Response<Host<E, X>>, Maybe.map(&2, E, Response<Host<E, X>>,
            env => Response{Host{env, ps, xs}, Answer.ok{}}, change(e)(c)), Host.bad(~E, ~X, h))
        case Request.stop{+k}:
          Host.stop(~E, ~X, h, ps, xs, k, Tn.Tree.nat.get(~Port, ps, k), e)
        case other:
          Host.reply(~E, ~X, ps, xs, external(e)(other))

def Loop(~C: Data, ~next: C -> Answer -> Action<C>,
  ~E: Data, ~X: Data, ~registry: E -> Regions(), ~change: E -> Change -> Maybe<&2, E>,
  ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>,
  ~drive: E -> Nat -> Live -> Bool -> X -> T.Bytes() -> Pulse<X>, ~publish: E -> Nat -> Ports() -> Pulse<X> -> Response<E>,
  ~ask: E -> T.Bytes() -> Response<E>, ~external: E -> Request -> Response<E>,
  fuel: Nat, h: Host<E, X>, action: Action<C>) -> Response<Host<E, X>>:
  match fuel action:
    case _ Action.done{out}: Response{h, Answer.checked(out)}
    case 0n _: Response{h, Answer.not_done{}}
    case 1n+rest Action.send{c, q}:
      Response.next(~Host<E, X>, Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q),
        host => reply => Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start,
          ~drive, ~publish, ~ask, ~external, rest, host, next(c)(reply)))
