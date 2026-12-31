# Small runs of the loop and of the raw host. A machine sends its input back as its packet
import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/shared.bend as Sd
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ./host.bend as H
import ./raw.bend as Raw
import ./bind.bend as Bi
import ../control.bend as C
import ../low.bend as Lo
import ./raw_loop.bend as L
import ../storage.bend as M

def b(n: Nat) -> Word(8n):
  Sd.Word.from_nat(8n, n)

def bytes(ns: List<&2, Nat>) -> T.Bytes():
  match ns:
    case Nil{}: Nil{}
    case Con{n, r}: Con{b(n), bytes(r)}

# 200: a halt that carries a request. 201: a write at 0. Else a reply with the input, and memory 7 7 7 7
def stepped(ok: Bool, x: T.Bytes()) -> Maybe<&2, H.Pulse<T.Bytes()>>:
  match ok:
    case True{}: Some{H.Pulse.reply{x, bytes([0n])}}
    case False{}: None{}

def kind(halts: Bool, writes: Bool, +l: H.Live, x: T.Bytes(), i: T.Bytes()) -> Maybe<&2, H.Pulse<T.Bytes()>>:
  match halts writes:
    case True{} _: Some{H.Pulse.end{x, Oc.Outcome.halt{[bytes([9n])], bytes([5n])}}}
    case False{} True{}: stepped(H.Live.safe(l, 0n, 1n), x)
    case False{} False{}: Some{H.Pulse.reply{x, i}}

def drive(l: H.Live, m: Bool, x: T.Bytes(), i: T.Bytes()) -> Maybe<&2, H.Pulse<T.Bytes()>>:
  match i:
    case Nil{}: kind(False{}, False{}, l, x, Nil{})
    case Con{+a, r}: kind(Nat.is_eq(Word.to_nat(8n, a), 200n), Nat.is_eq(Word.to_nat(8n, a), 201n), l, x, Con{a, r})

def slice(+x: T.Bytes(), +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(a, n), List.length(&2, Word(8n), x)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), x, a), n)}, None{})

def read(x: T.Bytes(), a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  slice(x, a, n)

# the ordinary run sends two requests
def restore(x: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  Oc.Outcome.halt{[bytes([1n]), bytes([2n])], bytes([3n])}

def roles() -> Tr.Tree<Maybe<&2, T.Bytes()>>:
  M.roles(~T.Bytes(), bytes([7n, 7n, 7n, 7n]), None{})

def replies() -> List<&2, T.Bytes()>:
  [bytes([10n]), bytes([11n]), bytes([12n])]

def input() -> T.Bytes():
  bytes([4n])

def ENV() -> Data:
  M.Env<T.Bytes(), T.Bytes()>

def env(fate: List<&2, Bool>) -> ENV():
  M.pair(~T.Bytes(), ~T.Bytes(), bytes([7n, 7n, 7n, 7n]), None{}, R.Links{R.Reach.never{}, R.Reach.never{}}, fate, bytes([7n]), input(), replies())

# the coordinator of the loop: its list, then the range of the last answer
def script(qs: List<&2, H.Request>, a: H.Answer) -> H.Action<List<&2, H.Request>>:
  match qs a:
    case Nil{} H.Answer.region{r}: H.Action.done{H.Answer.halt{r}}
    case Nil{} other: H.Action.done{other}
    case Con{q, rest} _: H.Action.send{rest, q}

def loop.with(fate: List<&2, Bool>, qs: List<&2, H.Request>) -> Oc.Outcome:
  Bi.run(~T.Bytes(), ~read, ~(e => k => l => m => y => bs => drive(l, m, y, bs)), ~restore,
    ~List<&2, H.Request>, ~script, 20n, env(fate), script(qs, H.Answer.ok{}))

def loop(qs: List<&2, H.Request>) -> Oc.Outcome:
  loop.with(Nil{}, qs)

# the coordinator of the raw host: its list of numbers for each round, and the last one is the end
def raw.next(ns: List<&2, List<&2, Nat>>, i: T.Bytes()) -> H.Pulse<List<&2, List<&2, Nat>>>:
  match ns:
    case Nil{}: H.Pulse.end{Nil{}, Oc.Outcome.trap{}}
    case Con{q, Nil{}}: H.Pulse.end{Nil{}, Oc.Outcome.halt{Nil{}, Raw.Raw.write(q)}}
    case Con{q, Con{r, rest}}: H.Pulse.reply{Con{r, rest}, Raw.Raw.write(q)}

def raw(seen: List<&2, Raw.Raw.Seen>, ns: List<&2, List<&2, Nat>>) -> Oc.Outcome:
  Raw.Raw.session(~T.Bytes(), ~(l => y => bs => drive(l, False{}, y, bs)), ~read, ~restore, ~List<&2, List<&2, Nat>>, ~raw.next, 20n, ns,
    Raw.Raw.Plan{roles(), bytes([7n]), input(), replies()}, seen)

def go(i: H.Input) -> H.Request:
  H.Request.step{0n, H.Change{Nil{}, Nil{}}, i}

def one(n: Nat, more: H.Input) -> H.Input:
  H.Input.byte{b(n), more}

# 1. A slice that halts and carries a request: open 0, byte 200, run 0, wait 0, and the end is handle 1
def halts() -> List<&2, H.Request>:
  [H.Request.start{0n}, go(one(200n, H.Input.end{})), H.Request.collect{0n}]

def halt_raw() -> {raw(Nil{}, [[0n, 0n, 1n, 200n, 3n, 0n, 4n, 0n], [1n, 1n, 0n, 1n]]) == Oc.Outcome.halt{Nil{}, bytes([5n])} : Oc.Outcome}:
  {==}

def halt_loop() -> {loop(halts()) == Oc.Outcome.halt{Nil{}, bytes([5n])} : Oc.Outcome}:
  {==}

# 2. A request after a replay that ended well: the range 0 is the input. The third response is the next one
def asks() -> List<&2, H.Request>:
  [H.Request.initial{}, H.Request.restore{0n}, H.Request.ask{H.Range{0n, 1n, 0n, 1n}}]

def ask_raw() -> {raw(Nil{}, [[9n, 8n, 0n, 0n, 1n], [1n, 2n, 0n, 1n]]) == Oc.Outcome.halt{[bytes([1n]), bytes([2n]), bytes([4n])], bytes([12n])} : Oc.Outcome}:
  {==}

def ask_loop() -> {loop(asks()) == Oc.Outcome.halt{[bytes([1n]), bytes([2n]), bytes([4n])], bytes([12n])} : Oc.Outcome}:
  {==}

# 3. Slot 0 publishes its bytes 0 and 1 for itself, and its next step writes into them, before they are dropped. Then it asks with them.
# The packet: no head, then receiver 0, address 0, size 2 and a head of no bytes
def owns() -> List<&2, H.Request>:
  [H.Request.start{0n}, go(one(0n, one(0n, one(0n, one(2n, one(0n, H.Input.end{})))))), H.Request.collect{0n}, go(one(201n, H.Input.end{})), H.Request.ask{H.Range{0n, 1n, 0n, 2n}}]

def own_raw() -> {raw(Nil{}, [[0n, 0n, 1n, 0n, 3n, 0n, 4n, 0n], [5n, 0n, 0n, 2n], [1n, 201n, 3n, 0n], [8n, 1n, 0n, 2n], [1n, 2n, 0n, 1n]]) == Oc.Outcome.halt{[bytes([7n, 7n])], bytes([10n])} : Oc.Outcome}:
  {==}

def own_loop() -> {loop(owns()) == Oc.Outcome.halt{[bytes([7n, 7n])], bytes([10n])} : Oc.Outcome}:
  {==}
# 4. A machine that is lost at its collect, and then a launch of it. The raw host has no meaning for that launch
def losts() -> List<&2, H.Request>:
  [H.Request.start{0n}, go(one(0n, H.Input.end{})), H.Request.collect{0n}]

def lost_raw() -> {raw([Raw.Raw.Seen{True{}, 0n}], [[0n, 0n, 1n, 0n, 3n, 0n, 4n, 0n], [1n, 201n, 3n, 0n], [4n]]) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  {==}

def lost_loop() -> {loop.with([True{}], List.append(&2, H.Request, losts(), [go(one(201n, H.Input.end{})), H.Request.initial{}])) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  {==}


# 5. The header of a part with 70 bytes, and the head of a message with 70 bytes
def InputOf(ns: List<&2, Nat>) -> H.Input:
  match ns:
    case Nil{}: H.Input.end{}
    case Con{n, r}: one(n, InputOf(r))

def seventy() -> List<&2, Nat>:
  List.replicate(Nat, 70n, 1n)

# collects the packet ns and goes on to the input
def packed(ns: List<&2, Nat>) -> Oc.Outcome:
  loop([H.Request.start{0n}, go(InputOf(ns)), H.Request.collect{0n}, H.Request.initial{}])

def long_part() -> {packed(Con{0n, Con{0n, Con{0n, Con{1n, Con{70n, seventy()}}}}}) == Oc.Outcome.halt{Nil{}, bytes([4n])} : Oc.Outcome}:
  {==}

def long_head() -> {packed(Con{70n, seventy()}) == Oc.Outcome.halt{Nil{}, bytes([4n])} : Oc.Outcome}:
  {==}

# a length that is one too high, or one too low: the byte that is left is no entry
def wrong_part() -> {packed(Con{0n, Con{0n, Con{0n, Con{1n, Con{71n, seventy()}}}}}) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  {==}

def low_part() -> {packed(Con{0n, Con{0n, Con{0n, Con{1n, Con{69n, seventy()}}}}}) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  {==}

def wrong_head() -> {packed(Con{71n, seventy()}) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  {==}

# 6. Main is slot 0 and is lost at its collect. The coordinator replays, and the end is that of the ordinary program
def main_lost_raw() -> {raw([Raw.Raw.Seen{True{}, 0n}], [[0n, 0n, 1n, 0n, 3n, 0n, 4n, 0n], [9n], [1n, 1n, 0n, 1n]]) == Oc.Outcome.halt{[bytes([1n]), bytes([2n])], bytes([3n])} : Oc.Outcome}:
  {==}

# the coordinator asks for the replay only when the collect says that the machine is lost
def careful(n: Nat, a: H.Answer) -> H.Action<Nat>:
  match n a:
    case 0n _: H.Action.send{1n, go(one(0n, H.Input.end{}))}
    case 1n _: H.Action.send{2n, H.Request.collect{0n}}
    case 2n H.Answer.lost{}: H.Action.send{3n, H.Request.restore{0n}}
    case 2n H.Answer.output{_, _}: H.Action.done{H.Answer.trap{}}
    case 3n other: H.Action.done{other}
    case _ _: H.Action.done{H.Answer.no_result{}}

def main_run(fate: List<&2, Bool>) -> Oc.Outcome:
  Bi.run(~T.Bytes(), ~read, ~(e => k => l => m => y => bs => drive(l, m, y, bs)), ~restore, ~Nat, ~careful, 20n, env(fate), H.Action.send{0n, H.Request.start{0n}})

def main_lost_loop() -> {main_run([True{}]) == Oc.Outcome.halt{[bytes([1n]), bytes([2n])], bytes([3n])} : Oc.Outcome}:
  {==}

def main_kept_loop() -> {main_run([False{}]) == Oc.Outcome.trap{} : Oc.Outcome}:
  {==}

# 7. A slice that halts, on a machine that is lost at the same time: lost wins in both, and the entry of the row is used up
def end_lost_raw() -> {raw([Raw.Raw.Seen{True{}, 0n}], [[0n, 0n, 1n, 200n, 3n, 0n, 4n, 0n], [1n, 1n, 0n, 1n]]) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  {==}

def end_lost_loop() -> {loop.with([True{}], halts()) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  {==}

def end_kept_loop() -> {loop.with([False{}], halts()) == Oc.Outcome.halt{Nil{}, bytes([5n])} : Oc.Outcome}:
  {==}

# the next decision is the second entry: a link 0 is there, and its answer is yes
def then_decides(n: Nat, a: H.Answer) -> H.Action<Nat>:
  match n a:
    case 0n _: H.Action.send{1n, go(one(200n, H.Input.end{}))}
    case 1n _: H.Action.send{2n, H.Request.collect{0n}}
    case 2n H.Answer.lost{}: H.Action.send{3n, H.Request.decision{0n, H.Decision.choice{}}}
    case 3n H.Answer.bit{True{}}: H.Action.done{H.Answer.trap{}}
    case _ _: H.Action.done{H.Answer.no_result{}}

def end_lost_takes_one() -> {Bi.run(~T.Bytes(), ~read, ~(e => k => l => m => y => bs => drive(l, m, y, bs)), ~restore, ~Nat, ~then_decides, 20n, env([True{}, True{}]), H.Action.send{0n, H.Request.start{0n}}) == Oc.Outcome.trap{} : Oc.Outcome}:
  {==}

# LOW AGAINST THE LOOP: the same coordinator on both sides
def links() -> C.Links():
  C.Links.pair(R.Links{R.Reach.never{}, R.Reach.never{}})

def two() -> Tr.Tree<Maybe<&2, T.Bytes()>>:
  M.roles(~T.Bytes(), bytes([7n, 6n, 5n, 4n]), Some{bytes([8n, 8n, 9n, 9n])})

def ST() -> Data:
  List<&2, H.Request>

def on_low(g: Nat, vs: List<&2, Raw.Raw.Seen>, qs: ST()) -> Oc.Outcome:
  L.by_raw(~T.Bytes(), ~read, ~(l => m => x => i => drive(l, m, x, i)), ~restore, ~ST(), ~Lo.Low<ST()>, ~(a => ls => Lo.Low.start(~ST(), a, ls)), ~(s => bs => Lo.Low.step(~ST(), ~script, s, bs)),
    g, two(), bytes([7n]), input(), replies(), links(), script(qs, H.Answer.ok{}), vs)

def on_loop(f: Nat, vs: List<&2, Raw.Raw.Seen>, qs: ST()) -> Oc.Outcome:
  L.by_loop(~T.Bytes(), ~read, ~(l => m => x => i => drive(l, m, x, i)), ~restore, ~ST(), ~script, f, two(), bytes([7n]), input(), replies(), links(), script(qs, H.Answer.ok{}), vs)

def Same(vs: List<&2, Raw.Raw.Seen>, qs: ST(), o: Oc.Outcome) -> Type:
  {on_low(30n, vs, qs) == o : Oc.Outcome} & {on_loop(15n, vs, qs) == o : Oc.Outcome}

def yes() -> Raw.Raw.Seen:
  Raw.Raw.Seen{True{}, 5n}

def no() -> Raw.Raw.Seen:
  Raw.Raw.Seen{False{}, 5n}

def step(+k: Nat, ks: List<&2, H.Range>, ds: List<&2, H.Range>, i: H.Input) -> H.Request:
  H.Request.step{k, H.Change{ks, ds}, i}

# the packet with one range: the bytes 1 and 2 of the sender, for the slot d
def packet(d: Nat) -> H.Input:
  one(0n, one(d, one(1n, one(2n, one(0n, H.Input.end{})))))

def r1() -> H.Range:
  H.Range{0n, 1n, 0n, 2n}

# main publishes for itself, asks with it, and the response is the end
def l_ask() -> Same(Nil{}, [H.Request.start{0n}, step(0n, Nil{}, Nil{}, packet(0n)), H.Request.collect{0n}, H.Request.ask{r1()}], Oc.Outcome.halt{[bytes([6n, 5n])], bytes([10n])}):
  ({==}, {==})

# main publishes for the helper, which gets a copy, and the range is dropped with that launch. The helper sends its input back: no packet
def l_copy() -> Same(Nil{}, [H.Request.start{0n}, H.Request.start{1n}, step(0n, Nil{}, Nil{}, packet(1n)), H.Request.collect{0n},
  step(1n, [r1()], [r1()], one(0n, one(1n, one(0n, one(0n, one(2n, H.Input.copy{r1(), H.Input.end{}})))))), H.Request.collect{1n}, H.Request.initial{}], Oc.Outcome.halt{Nil{}, bytes([4n])}):
  ({==}, {==})

# a dropped range has no meaning any more
def l_drop() -> Same(Nil{}, [H.Request.start{0n}, step(0n, Nil{}, Nil{}, packet(0n)), H.Request.collect{0n}, H.Request.change{H.Change{Nil{}, [r1()]}}, H.Request.ask{r1()}], Oc.Outcome.unsupported{}):
  ({==}, {==})

# the input twice, dropped once: the second name still finds it
def l_input() -> Same(Nil{}, [H.Request.initial{}, H.Request.initial{}, H.Request.change{H.Change{Nil{}, [H.Range{0n, 1n, 0n, 1n}]}}, H.Request.ask{H.Range{1n, 2n, 0n, 1n}}], Oc.Outcome.halt{[bytes([4n])], bytes([10n])}):
  ({==}, {==})

# a copy outside of the memory: the raw host says it only at the next message
def l_far() -> Same(Nil{}, [H.Request.start{0n}, step(0n, Nil{}, Nil{}, one(0n, one(0n, one(3n, one(2n, one(0n, H.Input.end{})))))), H.Request.collect{0n}], Oc.Outcome.unsupported{}):
  ({==}, {==})

# decisions, in the order of the row
def l_choice() -> Same([no(), yes(), yes()], [H.Request.decision{0n, H.Decision.choice{}}, H.Request.decision{0n, H.Decision.wait{}}, H.Request.decision{0n, H.Decision.order{}}, H.Request.initial{}], Oc.Outcome.halt{Nil{}, bytes([4n])}):
  ({==}, {==})

def l_no_link() -> Same([yes()], [H.Request.decision{3n, H.Decision.choice{}}, H.Request.initial{}], Oc.Outcome.unsupported{}):
  ({==}, {==})

# lost, stopped, stopped again, and started again
def l_lost() -> Same([yes()], [H.Request.start{0n}, step(0n, Nil{}, Nil{}, packet(0n)), H.Request.collect{0n}, H.Request.stop{0n}, H.Request.stop{0n}, H.Request.restore{0n}], Oc.Outcome.halt{[bytes([1n]), bytes([2n])], bytes([3n])}):
  ({==}, {==})

def l_again() -> Same(Nil{}, [H.Request.start{0n}, H.Request.stop{0n}, H.Request.start{0n}], Oc.Outcome.unsupported{}):
  ({==}, {==})

def l_none() -> Same(Nil{}, [H.Request.start{5n}, H.Request.stop{5n}, H.Request.initial{}], Oc.Outcome.halt{Nil{}, bytes([4n])}):
  ({==}, {==})

def l_none_runs() -> Same(Nil{}, [H.Request.start{5n}, step(5n, Nil{}, Nil{}, packet(0n)), H.Request.initial{}], Oc.Outcome.unsupported{}):
  ({==}, {==})

# a launch without its collect, and a stop while it runs
def l_runs() -> Same(Nil{}, [H.Request.start{1n}, step(1n, Nil{}, Nil{}, packet(0n)), H.Request.initial{}], Oc.Outcome.halt{Nil{}, bytes([4n])}):
  ({==}, {==})

def l_stop_runs() -> Same(Nil{}, [H.Request.start{1n}, step(1n, Nil{}, Nil{}, packet(0n)), H.Request.stop{1n}, H.Request.initial{}], Oc.Outcome.unsupported{}):
  ({==}, {==})

# no response is left: the run ends as yield, with the request
def l_yield() -> Same(Nil{}, [H.Request.initial{}, H.Request.restore{0n}, H.Request.ask{H.Range{0n, 1n, 0n, 1n}}, H.Request.ask{H.Range{0n, 1n, 0n, 1n}}], Oc.Outcome.yield{[bytes([1n]), bytes([2n]), bytes([4n]), bytes([4n])]}):
  ({==}, {==})

# a bind has no meaning when each link copies
def l_bind() -> Same(Nil{}, [H.Request.start{0n}, H.Request.initial{}, step(0n, Nil{}, Nil{}, H.Input.bind{H.Range{0n, 1n, 0n, 1n}, H.Input.end{}})], Oc.Outcome.unsupported{}):
  ({==}, {==})

# too little fuel on both sides
def l_short() -> {on_low(1n, Nil{}, [H.Request.start{0n}, H.Request.start{1n}, H.Request.initial{}]) == Oc.Outcome.not_done{} : Oc.Outcome}:
  {==}
