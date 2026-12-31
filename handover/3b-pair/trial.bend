import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ../shared/reach.bend as R
import ../../Shared/shared.bend as Sd
import ../../Shared/tree.bend as Tr
import ./Model/host.bend as H
import ./role.bend as Ro
import ./read.bend as Rd
import ./link.bend as L
import ./nest.bend as Ne

# a role that says what its script says, and keeps the rows that it got
def Row() -> Data:
  Maybe<&2, List<&2, Ro.Say<T.Bytes()>>>

type Toy is Data:
  Toy{script: List<&2, Ro.Tell>, rows: List<&2, Row()>}

def by(n: Nat) -> T.Bytes():
  [Sd.Word.from_nat(8n, n)]

def Toy.read(x: Toy, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  Some{by(a)}

def Toy.drive(live: H.Live, mapped: Bool, f: Nat, x: Toy, bs: T.Bytes()) -> Maybe<&2, H.Pulse<Toy>>:
  match x:
    case Toy{Con{w, rest}, rows}: Some{H.Pulse.reply{Toy{rest, Con{Rd.Says.all(bs), rows}}, Ro.Tell.bytes(w)}}
    case Toy{Nil{}, rows}: Some{H.Pulse.end{Toy{Nil{}, Con{Rd.Says.all(bs), rows}}, Oc.Outcome.halt{Nil{}, by(99n)}}}

def Two() -> Data:
  Ne.Both<Toy, Toy>

type Seen is Data:
  Seen.tell{w: Maybe<&2, Ro.Tell>}
  Seen.end{o: Oc.Outcome}
  Seen.rows{a: List<&2, Row()>, b: List<&2, Row()>}
  Seen.free{spare: L.Us(), top: U32}
  Seen.bad{}

def Toy.rows(x: Toy) -> List<&2, Row()>:
  match x:
    case Toy{_, rows}: List.reverse(&2, Row(), rows)

def rows(x: Two()) -> Seen:
  match x:
    case Ne.Both{a, b, _, _, _, _, _}: Seen.rows{Toy.rows(a), Toy.rows(b)}

def Pulse.then(p: Maybe<&2, H.Pulse<Two()>>, next: Two() -> List<&2, Seen>) -> List<&2, Seen>:
  match p:
    case None{}: [Seen.bad{}]
    case Some{H.Pulse.end{x, o}}: [Seen.end{o}, rows(x)]
    case Some{H.Pulse.reply{x, bs}}: Con{Seen.tell{Rd.Tell.read(bs)}, next(x)}

def drive.in(live: H.Live, mapped: Bool, f: Nat, x: Two(), bs: T.Bytes()) -> Maybe<&2, H.Pulse<Two()>>:
  Ne.Both.drive(~Toy, ~Toy, ~Toy.read, ~Toy.read, ~Toy.drive, ~Toy.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, live, mapped, f, x, bs)

def go(rs: List<&2, List<&2, Ro.Say<T.Bytes()>>>, x: Two()) -> List<&2, Seen>:
  match rs:
    case Nil{}: [rows(x)]
    case Con{ss, rest}: Pulse.then(drive.in(Ne.Live.none(), False{}, 9n, x, Ro.Says.bytes(ss)), y => go(rest, y))

def two(main: Bool, a: List<&2, Ro.Tell>, b: List<&2, Ro.Tell>, cs: List<&2, Ne.Choice>, cap: Nat) -> Two():
  Ne.Both.new(~Toy, ~Toy, Toy{a, Nil{}}, Toy{b, Nil{}}, main, cs, cap, 4096)

def ch(w: L.Who, places: List<&2, L.Who>) -> Ne.Choice:
  Ne.Choice{w, Ne.Live.none(), False{}, places, Nil{}, False{}}

def lost(w: L.Who) -> Ne.Choice:
  Ne.Choice{w, Ne.Live.none(), False{}, Nil{}, Nil{}, True{}}

def blk(a: Nat, k: U32) -> Ro.Entry:
  Ro.Entry.block{Ro.Spot{a, 1n}, k, Nil{}}

def one() -> L.Who:
  L.Who.one{}

def both() -> L.Who:
  L.Who.two{}

def out() -> L.Who:
  L.Who.out{}

def quiet() -> Ro.Tell:
  Ro.Tell{Nil{}, Nil{}, Ro.Last.go{}}

def h(+cell: U32, a: Nat) -> Ro.Handle<T.Bytes()>:
  Ro.Handle{cell, [Ro.Slice{cell, Nil{}, by(a)}]}

def begin() -> Ro.Say<T.Bytes()>:
  Ro.Say.begin{by(1n)}

def halt() -> Seen:
  Seen.end{Oc.Outcome.halt{Nil{}, by(99n)}}

def says(w: Ro.Tell) -> Seen:
  Seen.tell{Some{w}}

# the offer of main in one message, and the wait for it
def offer() -> Ro.Tell:
  Ro.Tell{[blk(11n, 1)], [Ro.Note.fork{None{}, 7, 1}], Ro.Last.wait{[7]}}

# main offers a call and goes on, the helper runs it, main waits, asks and halts
def inner() -> {go([[begin()], Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, [Ro.Say.response{by(2n)}], Nil{}],
    two(True{}, [Ro.Tell{[blk(11n, 1)], [Ro.Note.fork{None{}, 7, 1}], Ro.Last.go{}}, Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{[7]}}, Ro.Tell{Nil{}, Nil{}, Ro.Last.ask{Ro.Spot{33n, 1n}}}],
      [quiet(), Ro.Tell{[blk(22n, 5)], [Ro.Note.ready{0, 5}], Ro.Last.go{}}], [ch(one(), Nil{}), ch(one(), [both()]), ch(one(), Nil{}), ch(both(), Nil{}), ch(both(), Nil{})], 999n)) ==
  [says(quiet()), says(quiet()), says(quiet()), says(quiet()), says(quiet()), says(Ro.Tell{Nil{}, Nil{}, Ro.Last.ask{Ro.Spot{2n, 1n}}}), says(quiet()), halt(),
    Seen.rows{[Some{[begin()]}, Some{Nil{}}, Some{[Ro.Say.value{7, h(0, 22n)}]}, Some{[Ro.Say.response{by(2n)}]}], [Some{[Ro.Say.submit{0, h(0, 11n)}]}, Some{Nil{}}]}] : List<&2, Seen>}:
  {==}

# main offers a call to the outside and waits for it: one message
def outer() -> {go([[begin()], Nil{}, [Ro.Say.value{0, h(4, 44n)}], Nil{}], two(True{}, [offer()], Nil{}, [ch(one(), Nil{}), ch(one(), [out()])], 999n)) ==
  [says(quiet()), says(Ro.Tell{[Ro.Entry.block{Ro.Spot{0n, 1n}, 0, Nil{}}], [Ro.Note.fork{None{}, 0, 0}], Ro.Last.wait{[0]}}), says(quiet()), halt(),
    Seen.rows{[Some{[begin()]}, Some{[Ro.Say.value{7, h(0, 44n)}]}], Nil{}}] : List<&2, Seen>}:
  {==}

# a helper pair: the first runs the call 50 of the outside, offers a part to the second and waits for it. Then the outside cancels 50. At the end both numbers are free
def spare(x: Two()) -> Seen:
  match x:
    case Ne.Both{_, _, L.Link{_, _, _, L.Supply{top, spare}, _, _, _, _, _, _, _, _, _, _}, _, _, _, _}: Seen.free{spare, top}

def go.free(rs: List<&2, List<&2, Ro.Say<T.Bytes()>>>, x: Two()) -> List<&2, Seen>:
  match rs x:
    case Nil{} +y: [rows(y), spare(y)]
    case Con{ss, rest} y: Pulse.then(drive.in(Ne.Live.none(), False{}, 9n, y, Ro.Says.bytes(ss)), z => go.free(rest, z))

def cancel() -> {go.free([[Ro.Say.submit{50, h(4, 44n)}], Nil{}, [Ro.Say.cancel{50}], Nil{}, Nil{}],
    two(False{}, [Ro.Tell{[blk(11n, 1)], [Ro.Note.fork{Some{0}, 7, 1}], Ro.Last.wait{[7]}}, quiet()], [quiet(), quiet()], [ch(one(), [one()]), ch(one(), [both()]), ch(both(), Nil{})], 999n)) ==
  [says(quiet()), says(quiet()), says(quiet()), says(quiet()), says(quiet()),
    Seen.rows{[Some{[Ro.Say.submit{0, h(0, 44n)}]}, Some{[Ro.Say.local{7}, Ro.Say.cancel{0}]}], [Some{[Ro.Say.submit{1, h(0, 11n)}]}, Some{[Ro.Say.cancel{1}]}]},
    Seen.free{[0, 1], 2}] : List<&2, Seen>}:
  {==}

# the helper is lost while main waits for it
def loss() -> {go([[begin()], Nil{}, Nil{}, Nil{}], two(True{}, [offer()], Nil{}, [ch(one(), Nil{}), ch(one(), [both()]), lost(both())], 999n)) ==
  [says(quiet()), says(quiet()), says(quiet()), halt(), Seen.rows{[Some{[begin()]}, Some{[Ro.Say.local{7}]}], Nil{}}] : List<&2, Seen>}:
  {==}

# the block of the offer is longer than the limit
def long() -> {go([[begin()], Nil{}, Nil{}, Nil{}], two(True{}, [offer()], Nil{}, [ch(one(), Nil{}), ch(one(), [out()])], 3n)) ==
  [says(quiet()), says(quiet()), says(quiet()), halt(), Seen.rows{[Some{[begin()]}, Some{[Ro.Say.local{7}]}], Nil{}}] : List<&2, Seen>}:
  {==}

# a limit of two blocks for each row. Main offers four calls and waits for the last two. All four values come at once, and the two that it waits for go first
def first() -> {go([[begin()], Nil{}, Nil{}, [Ro.Say.value{0, h(10, 50n)}, Ro.Say.value{1, h(11, 51n)}, Ro.Say.value{2, h(12, 52n)}, Ro.Say.value{3, h(13, 53n)}], Nil{}, Nil{}],
    two(True{}, [Ro.Tell{[blk(11n, 1), blk(12n, 2), blk(13n, 3), blk(14n, 4)], [Ro.Note.fork{None{}, 7, 1}, Ro.Note.fork{None{}, 8, 2}, Ro.Note.fork{None{}, 9, 3}, Ro.Note.fork{None{}, 10, 4}], Ro.Last.wait{[9, 10]}}, quiet()],
      Nil{}, [ch(one(), Nil{}), ch(one(), [out(), out(), out(), out()])], 110n)) ==
  [says(quiet()), says(Ro.Tell{[Ro.Entry.block{Ro.Spot{0n, 1n}, 0, Nil{}}, Ro.Entry.block{Ro.Spot{1n, 1n}, 1, Nil{}}], [Ro.Note.fork{None{}, 0, 0}, Ro.Note.fork{None{}, 1, 1}], Ro.Last.go{}}),
    says(Ro.Tell{[Ro.Entry.block{Ro.Spot{2n, 1n}, 2, Nil{}}, Ro.Entry.block{Ro.Spot{3n, 1n}, 3, Nil{}}], [Ro.Note.fork{None{}, 2, 2}, Ro.Note.fork{None{}, 3, 3}], Ro.Last.wait{[3, 2]}}), says(quiet()), says(quiet()), halt(),
    Seen.rows{[Some{[begin()]}, Some{[Ro.Say.value{10, h(0, 53n)}, Ro.Say.value{9, h(1, 52n)}]}, Some{[Ro.Say.value{7, h(2, 50n)}, Ro.Say.value{8, h(3, 51n)}]}], Nil{}}] : List<&2, Seen>}:
  {==}

# main drops an offer and gives its ticket to a new one at once. The value for the old one comes later, and main does not get it
def again() -> {go([[begin()], Nil{}, Nil{}, Nil{}, Nil{}, Nil{}], two(True{}, [Ro.Tell{[blk(11n, 1)], [Ro.Note.fork{None{}, 7, 1}], Ro.Last.go{}},
      Ro.Tell{[blk(12n, 2)], [Ro.Note.drop{7}, Ro.Note.fork{None{}, 7, 2}], Ro.Last.wait{[7]}}], [Ro.Tell{[blk(22n, 5)], [Ro.Note.ready{0, 5}], Ro.Last.go{}}, Ro.Tell{[blk(33n, 6)], [Ro.Note.ready{1, 6}], Ro.Last.go{}}],
      [ch(one(), Nil{}), ch(one(), [both()]), ch(one(), [both()]), ch(both(), Nil{}), ch(both(), Nil{})], 999n)) ==
  [says(quiet()), says(quiet()), says(quiet()), says(quiet()), says(quiet()), halt(),
    Seen.rows{[Some{[begin()]}, Some{Nil{}}, Some{[Ro.Say.value{7, h(0, 33n)}]}], [Some{[Ro.Say.submit{0, h(0, 11n)}]}, Some{[Ro.Say.submit{1, h(1, 12n)}]}]}] : List<&2, Seen>}:
  {==}

# main has two offers and takes whichever value comes first
def any() -> {go([[begin()], Nil{}, Nil{}, Nil{}, Nil{}, Nil{}], two(True{}, [Ro.Tell{[blk(11n, 1), blk(12n, 2)], [Ro.Note.fork{None{}, 7, 1}, Ro.Note.fork{None{}, 8, 2}], Ro.Last.wait{Nil{}}},
      Ro.Tell{Nil{}, Nil{}, Ro.Last.wait{Nil{}}}], [Ro.Tell{[blk(22n, 5)], [Ro.Note.ready{1, 5}], Ro.Last.go{}}, Ro.Tell{[blk(33n, 6)], [Ro.Note.ready{0, 6}], Ro.Last.go{}}],
      [ch(one(), Nil{}), ch(one(), [both(), both()]), ch(both(), Nil{}), ch(one(), Nil{}), ch(both(), Nil{})], 999n)) ==
  [says(quiet()), says(quiet()), says(quiet()), says(quiet()), says(quiet()), halt(),
    Seen.rows{[Some{[begin()]}, Some{[Ro.Say.value{8, h(0, 22n)}]}, Some{[Ro.Say.value{7, h(1, 33n)}]}], [Some{[Ro.Say.submit{0, h(0, 11n)}, Ro.Say.submit{1, h(1, 12n)}]}, Some{Nil{}}]}] : List<&2, Seen>}:
  {==}

# a helper waits for the outside, and gets a new call meanwhile
def new_call() -> {go([[Ro.Say.submit{50, h(4, 44n)}], Nil{}, [Ro.Say.submit{51, h(5, 45n)}], Nil{}],
    two(False{}, [Ro.Tell{[blk(11n, 1)], [Ro.Note.fork{Some{0}, 7, 1}], Ro.Last.wait{[7]}}, Ro.Tell{[blk(22n, 9)], [Ro.Note.ready{2, 9}], Ro.Last.wait{[7]}}], Nil{}, [ch(one(), [one()]), ch(one(), [out()]), ch(one(), [one()]), ch(one(), Nil{})], 999n)) ==
  [says(quiet()), says(Ro.Tell{[Ro.Entry.block{Ro.Spot{1n, 1n}, 1, Nil{}}], [Ro.Note.fork{Some{50}, 1, 1}], Ro.Last.wait{Nil{}}}), says(quiet()), says(Ro.Tell{[Ro.Entry.block{Ro.Spot{3n, 1n}, 3, Nil{}}], [Ro.Note.ready{51, 3}], Ro.Last.wait{Nil{}}}),
    Seen.rows{[Some{[Ro.Say.submit{0, h(0, 44n)}]}, Some{[Ro.Say.submit{2, h(1, 45n)}]}], Nil{}}] : List<&2, Seen>}:
  {==}

# A pair inside of a pair
# -----------------------

def Nested() -> Data:
  Ne.Both<Two(), Toy>

def nested.rows(o: List<&2, Seen>, x: Nested()) -> List<&2, Seen>:
  match x:
    case Ne.Both{ab, c, _, _, _, _, _}: List.append(&2, Seen, o, [rows(ab), Seen.rows{Toy.rows(c), Nil{}}])

def nested.then(p: Maybe<&2, H.Pulse<Nested()>>, next: Nested() -> List<&2, Seen>) -> List<&2, Seen>:
  match p:
    case None{}: [Seen.bad{}]
    case Some{H.Pulse.end{x, o}}: nested.rows([Seen.end{o}], x)
    case Some{H.Pulse.reply{x, bs}}: next(x)

def nested.go(n: Nat, ss: List<&2, Ro.Say<T.Bytes()>>, x: Nested()) -> List<&2, Seen>:
  match n:
    case 0n: nested.rows(Nil{}, x)
    case 1n+m: nested.then(Ne.Both.drive(~Two(), ~Toy, ~Ne.Both.read(~Toy, ~Toy), ~Toy.read, ~drive.in, ~Toy.drive, ~R.Reach.always{}, ~R.Reach.never{}, ~R.Reach.always{}, ~R.Reach.never{},
      Ne.Live.none(), False{}, 9n, x, Ro.Says.bytes(ss)), y => nested.go(m, Nil{}, y))

def times(n: Nat, +c: Ne.Choice) -> List<&2, Ne.Choice>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{c, times(m, c)}

# main of the inner pair offers a call. The inner link gives it to the outside, and the outer link to the third role
def nested() -> {nested.go(20n, [begin()], Ne.Both.new(~Two(), ~Toy, two(True{}, [offer()], Nil{}, times(20n, ch(one(), [out()])), 999n),
    Toy{[Ro.Tell{[blk(22n, 5)], [Ro.Note.ready{0, 5}], Ro.Last.go{}}], Nil{}}, True{}, times(20n, ch(both(), [both()])), 999n, 4096)) ==
  [halt(), Seen.rows{[Some{[begin()]}, Some{[Ro.Say.value{7, h(0, 22n)}]}], Nil{}}, Seen.rows{[Some{[Ro.Say.submit{0, h(0, 11n)}]}], Nil{}}] : List<&2, Seen>}:
  {==}

# 1,000 values in one step
# ------------------------

def forks(n: Nat, +i: U32) -> List<&2, Ro.Note>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Ro.Note.fork{None{}, i, i}, forks(m, U32.inc(i))}

def readies(n: Nat, +i: U32) -> List<&2, Ro.Note>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Ro.Note.ready{i, i}, readies(m, U32.inc(i))}

def blks(n: Nat, +i: U32) -> List<&2, Ro.Entry>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{blk(1n, i), blks(m, U32.inc(i))}

def places(n: Nat, +w: L.Who) -> List<&2, L.Who>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{w, places(m, w)}

# how many commands a row has, and the tickets of the first three values
type Sum is Data:
  Sum{n: Nat, ts: L.Us()}

def values(n: Nat, r: List<&2, Ro.Say<T.Bytes()>>) -> L.Us():
  match n r:
    case 1n+m Con{Ro.Say.value{t, _}, rest}: Con{t, values(m, rest)}
    case _ _: Nil{}

def Row.sum(r: Row()) -> Sum:
  match r:
    case Some{+ss}: Sum{List.length(&2, Ro.Say<T.Bytes()>, ss), values(3n, ss)}
    case None{}: Sum{0n, Nil{}}

def Rows.sum(rs: List<&2, Row()>) -> List<&2, Sum>:
  match rs:
    case Nil{}: Nil{}
    case Con{r, rest}: Con{Row.sum(r), Rows.sum(rest)}

type Total is Data:
  Total{steps: Nat, a: List<&2, Sum>, b: List<&2, Sum>, spare: Nat, top: U32}
  Total.bad{}

def Two.total(x: Two(), steps: Nat) -> Total:
  match x:
    case Ne.Both{a, b, L.Link{_, _, _, L.Supply{top, spare}, _, _, _, _, _, _, _, _, _, _}, _, _, _, _}: Total{steps, Rows.sum(Toy.rows(a)), Rows.sum(Toy.rows(b)), List.length(&2, U32, spare), top}

def total.then(p: Maybe<&2, H.Pulse<Two()>>, steps: Nat, next: Two() -> Total) -> Total:
  match p:
    case Some{H.Pulse.reply{x, _}}: next(x)
    case Some{H.Pulse.end{x, _}}: Two.total(x, steps)
    case None{}: Total.bad{}

def total(n: Nat, +steps: Nat, ss: List<&2, Ro.Say<T.Bytes()>>, x: Two()) -> Total:
  match n:
    case 0n: Total.bad{}
    case 1n+m: total.then(drive.in(Ne.Live.none(), False{}, 9n, x, Ro.Says.bytes(ss)), 1n+steps, y => total(m, 1n+steps, Nil{}, y))

# main offers 10 calls in one message and waits for three of them. The helper gets them all in one row, and gives all values in one step.
# Main goes on in the same step of the pair, with the three first
def many() -> {total(9n, 0n, [begin()], two(True{}, [Ro.Tell{blks(10n, 0), forks(10n, 0), Ro.Last.wait{[3, 5, 9]}}], [Ro.Tell{blks(10n, 0), readies(10n, 0), Ro.Last.go{}}],
    [ch(one(), Nil{}), ch(one(), places(10n, both())), ch(both(), Nil{})], 999999n)) ==
  Total{4n, [Sum{1n, Nil{}}, Sum{10n, [9, 5, 3]}], [Sum{10n, Nil{}}], 10n, 10} : Total}:
  {==}

# Rounds without an end
# ---------------------

# Main: offers two calls and waits for the first one. When it comes, it drops the second one and does the same again, with the same tickets and the same key.
# The helper: gives a value for the first new call of a row, with the same key each time. The second one stays with it until the cancel
type Loop is Data:
  Loop{is_main: Bool, is_first: Bool}

def Loop.read(x: Loop, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  Some{by(a)}

def Row.call(ss: List<&2, Ro.Say<T.Bytes()>>) -> List<&2, Ro.Note>:
  match ss:
    case Con{Ro.Say.submit{t, _}, _}: [Ro.Note.ready{t, 5}]
    case Con{_, rest}: Row.call(rest)
    case Nil{}: Nil{}

def offers() -> List<&2, Ro.Note>:
  [Ro.Note.fork{None{}, 7, 1}, Ro.Note.fork{None{}, 8, 1}]

def Loop.say(x: Loop, row: Row()) -> Ro.Tell:
  match x row:
    case Loop{True{}, True{}} _: Ro.Tell{[blk(11n, 1)], offers(), Ro.Last.wait{[7]}}
    case Loop{True{}, False{}} _: Ro.Tell{[blk(11n, 1)], Con{Ro.Note.drop{8}, offers()}, Ro.Last.wait{[7]}}
    case Loop{False{}, _} Some{ss}: Ro.Tell{[blk(22n, 5)], Row.call(ss), Ro.Last.go{}}
    case Loop{False{}, _} None{}: quiet()

def Loop.next(x: Loop) -> Loop:
  match x:
    case Loop{m, _}: Loop{m, False{}}

def Loop.step(+x: Loop, bs: T.Bytes()) -> Maybe<&2, H.Pulse<Loop>>:
  Some{H.Pulse.reply{Loop.next(x), Ro.Tell.bytes(Loop.say(x, Rd.Says.all(bs)))}}

def Loop.drive(live: H.Live, mapped: Bool, f: Nat, x: Loop, bs: T.Bytes()) -> Maybe<&2, H.Pulse<Loop>>:
  Loop.step(x, bs)

type State is Data:
  State{l: L.Link, h: Ne.Heap<T.Bytes()>}
  State.bad{}

def Loops() -> Data:
  Ne.Both<Loop, Loop>

def loops.state(x: Loops()) -> State:
  match x:
    case Ne.Both{_, _, l, h, _, _, _}: State{l, h}

def rounds.choices(n: Nat) -> List<&2, Ne.Choice>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{ch(one(), [both(), both()]), Con{ch(both(), Nil{}), Con{ch(both(), Nil{}), rounds.choices(m)}}}

def rounds.then(p: Maybe<&2, H.Pulse<Loops()>>, next: Loops() -> State) -> State:
  match p:
    case Some{H.Pulse.reply{x, _}}: next(x)
    case _: State.bad{}

def loops.drive(x: Loops(), ss: List<&2, Ro.Say<T.Bytes()>>) -> Maybe<&2, H.Pulse<Loops()>>:
  Ne.Both.drive(~Loop, ~Loop, ~Loop.read, ~Loop.read, ~Loop.drive, ~Loop.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, Ne.Live.none(), False{}, 9n, x, Ro.Says.bytes(ss))

def rounds.go(n: Nat, x: Loops()) -> State:
  match n:
    case 0n: loops.state(x)
    case 1n+m: rounds.then(loops.drive(x, Nil{}), a => rounds.then(loops.drive(a, Nil{}), b => rounds.then(loops.drive(b, Nil{}), c => rounds.go(m, c))))

# the link and the bodies after n rounds
def rounds(+n: Nat) -> State:
  rounds.then(loops.drive(Ne.Both.new(~Loop, ~Loop, Loop{True{}, True{}}, Loop{False{}, True{}}, True{}, Con{ch(one(), Nil{}), rounds.choices(n)}, 999n, 4096), [begin()]), x => rounds.go(n, x))

type Count is Data:
  Count{blocks: Nat, calls: Nat, bodies: Nat, numbers: U32}
  Count.bad{}

def State.count(s: State) -> Count:
  match s:
    case State{L.Link{_, _, _, L.Supply{top, _}, shapes, calls, _, _, _, _, _, _, _, _}, Ne.Heap{_, bodies}}:
      Count{List.length(&2, U32, Tr.Tree.keys(~L.Shape, shapes)), List.length(&2, U32, Tr.Tree.keys(~L.Call, calls)), List.length(&2, U32, Tr.Tree.keys(~T.Bytes(), bodies)), top}
    case State.bad{}: Count.bad{}

def Count.blocks(c: Count) -> Nat:
  match c:
    case Count{b, _, _, _}: b
    case Count.bad{}: 99n

def Count.calls(c: Count) -> Nat:
  match c:
    case Count{_, b, _, _}: b
    case Count.bad{}: 99n

def Count.bodies(c: Count) -> Nat:
  match c:
    case Count{_, _, b, _}: b
    case Count.bad{}: 99n

def State.blocks(s: State) -> Nat:
  Count.blocks(State.count(s))


def Queue.sizes(q: L.Queue) -> Nat:
  match q:
    case L.Queue{a, b}: Nat.add(List.length(&2, U32, a), List.length(&2, U32, b))

def News.sizes(n: L.News) -> List<&2, Nat>:
  match n:
    case L.News{a, b, c}: [Queue.sizes(a), Queue.sizes(b), Queue.sizes(c)]

def len(xs: L.Us()) -> Nat:
  List.length(&2, U32, xs)

def Side.sizes(s: L.Side) -> List<&2, Nat>:
  match s:
    case L.Side{L.View{has, cells, L.Supply{_, free}}, keys, open, work, count, _, awaits, near, drops, _, first, news, _, _}:
      List.append(&2, Nat, [len(Tr.Tree.keys(~U32, has)), len(Tr.Tree.keys(~U32, cells)), len(free), len(Tr.Tree.keys(~U32, keys)), len(Tr.Tree.keys(~U32, open)), len(Tr.Tree.keys(~Unit, work)), count,
        len(Tr.Tree.keys(~Unit, awaits)), len(Tr.Tree.keys(~Unit, near)), len(drops), len(first)], News.sizes(news))

# the size of each table and of each list
def State.sizes(s: State) -> List<&2, Nat>:
  match s:
    case State{L.Link{_, _, _, L.Supply{top, spare}, shapes, calls, one, two, out, places, _, asked, loose, gone}, Ne.Heap{L.Supply{next, free}, bodies}}:
      List.append(&2, Nat, [U32.to_nat(top), len(spare), len(Tr.Tree.keys(~L.Shape, shapes)), len(Tr.Tree.keys(~L.Call, calls)), List.length(&2, L.Who, places), len(asked), len(loose), len(gone),
        U32.to_nat(next), len(free), len(Tr.Tree.keys(~T.Bytes(), bodies))], List.append(&2, Nat, Side.sizes(one), List.append(&2, Nat, Side.sizes(two), Side.sizes(out))))
    case State.bad{}: Nil{}

def some(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{_, _}: True{}

# the rounds did not break off
def ran() -> {some(State.sizes(rounds(5n))) == True{} : Bool}:
  {==}

def eq2_3() -> {State.count(rounds(2n)) == State.count(rounds(3n)) : Count}:
  {==}

def sizes5_9() -> {State.sizes(rounds(5n)) == State.sizes(rounds(9n)) : List<&2, Nat>}:
  {==}

def same6_12() -> {rounds(6n) == rounds(12n) : State}:
  {==}
