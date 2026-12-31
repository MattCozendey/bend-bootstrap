# A pair as a role of another pair
# ================================
#
# One target runs the first role, another one the second, and a link joins them. For the outside the three are one role. The second is always
# a helper. The first is main or a helper, as the pair is. In each step the pair hears a row of commands, takes in the steps of no role, one or both, starts the next step
# of both, and says in one message all that the outside must hear.

import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ../shared/reach.bend as R
import ../../Shared/shared.bend as Sd
import ../../Shared/tree.bend as Tr
import ../../Compiler/Flow/spec.bend as Fs
import ./Model/host.bend as H
import ./Model/impl.bend as F
import ./body.bend as Bo
import ./role.bend as Ro
import ./read.bend as Rd
import ./link.bend as L

# The bodies
# ----------
#
# The link has a number for each body. Here is what the number stands for: bytes in this statement, a range of memory in the compiled coordinator

type Heap<-A: Data> is Data:
  Heap{names: L.Supply, bodies: L.Dict(A)}

type Kept<-A: Data> is Data:
  Kept{h: Heap<A>, n: U32}

def Heap.add(~A: Data, h: Heap<A>, x: A) -> Kept<A>:
  match h:
    case Heap{+names, bodies}:
      +n = L.Supply.next(names)
      Kept{Heap{L.Supply.take(names), Tr.Tree.add(~A, bodies, n, x)}, n}

# these bodies are not needed any more
def Heap.free(~A: Data, ns: L.Us(), h: Heap<A>) -> Heap<A>:
  match ns h:
    case Nil{} same: same
    case Con{+n, rest} Heap{names, bodies}: Heap.free(~A, rest, Heap{L.Supply.give(names, n), Tr.Tree.del(~A, bodies, n)})

def Heap.get(~A: Data, h: Heap<A>, n: U32) -> Maybe<&2, A>:
  match h:
    case Heap{_, bodies}: Tr.Tree.get(~A, bodies, n)

# a pair that has no number left ends
def Heap.is_full(-A: Data, h: Heap<A>) -> Bool:
  match h:
    case Heap{names, _}: L.Supply.is_full(names)

type Slices<-A: Data> is Data:
  Slices{h: Heap<A>, rev: List<&2, Ro.Slice<L.Body>>}

def Slices.add(-A: Data, k: Kept<A>, cell: U32, kids: L.Us(), n: Nat, rev: List<&2, Ro.Slice<L.Body>>) -> Slices<A>:
  match k:
    case Kept{h, at}: Slices{h, Con{Ro.Slice{cell, kids, L.Body{at, n}}, rev}}

def Slices.name(~A: Data, ~size: A -> Nat, ss: List<&2, Ro.Slice<A>>, x: Slices<A>) -> Slices<A>:
  match ss x:
    case Nil{} Slices{h, rev}: Slices{h, List.reverse(&2, Ro.Slice<L.Body>, rev)}
    case Con{Ro.Slice{cell, kids, +body}, rest} Slices{h, rev}: Slices.name(~A, ~size, rest, Slices.add(A, Heap.add(~A, h, body), cell, kids, size(body), rev))

type Says<-A: Data> is Data:
  Says{h: Heap<A>, rev: List<&2, Ro.Say<L.Body>>}

def Says.by(-A: Data, x: Slices<A>, rev: List<&2, Ro.Say<L.Body>>, f: List<&2, Ro.Slice<L.Body>> -> Ro.Say<L.Body>) -> Says<A>:
  match x:
    case Slices{h, ss}: Says{h, Con{f(ss), rev}}

def Says.body(-A: Data, k: Kept<A>, n: Nat, rev: List<&2, Ro.Say<L.Body>>, f: L.Body -> Ro.Say<L.Body>) -> Says<A>:
  match k:
    case Kept{h, at}: Says{h, Con{f(L.Body{at, n}), rev}}

def Say.name(~A: Data, ~size: A -> Nat, s: Ro.Say<A>, x: Says<A>) -> Says<A>:
  match s x:
    case Ro.Say.begin{+i} Says{h, rev}: Says.body(A, Heap.add(~A, h, i), size(i), rev, b => Ro.Say.begin{b})
    case Ro.Say.response{+r} Says{h, rev}: Says.body(A, Heap.add(~A, h, r), size(r), rev, b => Ro.Say.response{b})
    case Ro.Say.submit{t, Ro.Handle{root, ss}} Says{h, rev}: Says.by(A, Slices.name(~A, ~size, ss, Slices{h, Nil{}}), rev, xs => Ro.Say.submit{t, Ro.Handle{root, xs}})
    case Ro.Say.value{t, Ro.Handle{root, ss}} Says{h, rev}: Says.by(A, Slices.name(~A, ~size, ss, Slices{h, Nil{}}), rev, xs => Ro.Say.value{t, Ro.Handle{root, xs}})
    case Ro.Say.cancel{t} Says{h, rev}: Says{h, Con{Ro.Say.cancel{t}, rev}}
    case Ro.Say.local{t} Says{h, rev}: Says{h, Con{Ro.Say.local{t}, rev}}
    case Ro.Say.evict{cells} Says{h, rev}: Says{h, Con{Ro.Say.evict{cells}, rev}}
    case Ro.Say.welcome{yes} Says{h, rev}: Says{h, Con{Ro.Say.welcome{yes}, rev}}

def Says.name(~A: Data, ~size: A -> Nat, ss: List<&2, Ro.Say<A>>, x: Says<A>) -> Says<A>:
  match ss x:
    case Nil{} Says{h, rev}: Says{h, List.reverse(&2, Ro.Say<L.Body>, rev)}
    case Con{s, rest} other: Says.name(~A, ~size, rest, Say.name(~A, ~size, s, other))

def Body.of(~A: Data, ~none: A, h: Heap<A>, b: L.Body) -> A:
  match b:
    case L.Body{n, _}: Maybe.default(&2, A, Heap.get(~A, h, n), none)

def Slices.of(~A: Data, ~none: A, ss: List<&2, Ro.Slice<L.Body>>, +h: Heap<A>) -> List<&2, Ro.Slice<A>>:
  match ss:
    case Nil{}: Nil{}
    case Con{Ro.Slice{cell, kids, b}, rest}: Con{Ro.Slice{cell, kids, Body.of(~A, ~none, h, b)}, Slices.of(~A, ~none, rest, h)}

def Say.of(~A: Data, ~none: A, s: Ro.Say<L.Body>, h: Heap<A>) -> Ro.Say<A>:
  match s:
    case Ro.Say.begin{i}: Ro.Say.begin{Body.of(~A, ~none, h, i)}
    case Ro.Say.response{r}: Ro.Say.response{Body.of(~A, ~none, h, r)}
    case Ro.Say.submit{t, Ro.Handle{root, ss}}: Ro.Say.submit{t, Ro.Handle{root, Slices.of(~A, ~none, ss, h)}}
    case Ro.Say.value{t, Ro.Handle{root, ss}}: Ro.Say.value{t, Ro.Handle{root, Slices.of(~A, ~none, ss, h)}}
    case Ro.Say.cancel{t}: Ro.Say.cancel{t}
    case Ro.Say.local{t}: Ro.Say.local{t}
    case Ro.Say.evict{cells}: Ro.Say.evict{cells}
    case Ro.Say.welcome{yes}: Ro.Say.welcome{yes}

# the row as its reader gets it
def Says.of(~A: Data, ~none: A, ss: List<&2, Ro.Say<L.Body>>, +h: Heap<A>) -> List<&2, Ro.Say<A>>:
  match ss:
    case Nil{}: Nil{}
    case Con{s, rest}: Con{Say.of(~A, ~none, s, h), Says.of(~A, ~none, rest, h)}

type Parts<-A: Data> is Data:
  Parts{h: Heap<A>, rev: List<&2, L.Part>}

def Parts.block(-A: Data, k: Kept<A>, key: U32, kids: L.Us(), n: Nat, rev: List<&2, L.Part>) -> Parts<A>:
  match k:
    case Kept{h, at}: Parts{h, Con{L.Part.block{Ro.Slice{key, kids, L.Body{at, n}}}, rev}}

# the blocks of a message. read: what stands in the memory of the role that said it
def Parts.name(~A: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, A>, ~none: A, es: List<&2, Ro.Entry>, +y: X, x: Parts<A>) -> Parts<A>:
  match es x:
    case Nil{} Parts{h, rev}: Parts{h, List.reverse(&2, L.Part, rev)}
    case Con{Ro.Entry.retire{k}, rest} Parts{h, rev}: Parts.name(~A, ~X, ~read, ~none, rest, y, Parts{h, Con{L.Part.retire{k}, rev}})
    case Con{Ro.Entry.block{Ro.Spot{a, +n}, k, kids}, rest} Parts{h, rev}:
      Parts.name(~A, ~X, ~read, ~none, rest, y, Parts.block(A, Heap.add(~A, h, Maybe.default(&2, A, read(y)(a)(n), none)), k, kids, n, rev))

type Asked<-A: Data> is Data:
  Asked{h: Heap<A>, q: Maybe<&2, L.Body>}

def Asked.of(-A: Data, k: Kept<A>, n: Nat) -> Asked<A>:
  match k:
    case Kept{h, at}: Asked{h, Some{L.Body{at, n}}}

def Last.name(~A: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, A>, ~none: A, last: Ro.Last, y: X, h: Heap<A>) -> Asked<A>:
  match last:
    case Ro.Last.ask{Ro.Spot{a, +n}}: Asked.of(A, Heap.add(~A, h, Maybe.default(&2, A, read(y)(a)(n), none)), n)
    case _: Asked{h, None{}}

# What the host may protect from a role: only what the role lent
# --------------------------------------------------------------

def Live.none() -> H.Live:
  H.Live{0n, Tr.Tree.none{}, Tr.Tree.none{}}

def Lent.have(xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{Ro.Spot{+b, m}, rest}: (Nat.is_le(b, a) && Nat.is_le(Nat.add(a, n), Nat.add(b, m))) || Lent.have(rest, a, n)

def Backing.is_lent(b: Maybe<&2, H.Backing>, slot: Nat, lent: List<&2, Ro.Spot>) -> Bool:
  match b:
    case Some{H.Backing{Some{owner}, _, a, +n}}: Bool.not(Nat.is_eq(slot, owner)) || Nat.is_eq(n, 0n) || Lent.have(lent, a, n)
    case _: True{}

def Regions.are_lent(t: H.Regions(), +slot: Nat, +lent: List<&2, Ro.Spot>) -> Bool:
  match t:
    case Tr.Tree.none{}: True{}
    case Tr.Tree.node{b, x, y}: Backing.is_lent(b, slot, lent) && Regions.are_lent(x, slot, lent) && Regions.are_lent(y, slot, lent)

def Pins.are_lent(xs: List<&2, H.Pin>, +slot: Nat, +lent: List<&2, Ro.Spot>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{H.Pin{owner, a, n, _}, rest}: Backing.is_lent(Some{H.Backing{Some{owner}, 0n, a, n}}, slot, lent) && Pins.are_lent(rest, slot, lent)

def Port.is_lent(p: Maybe<&2, H.Port>, slot: Nat, lent: List<&2, Ro.Spot>) -> Bool:
  match p:
    case Some{H.Port.running{pins}}: Pins.are_lent(pins, slot, lent)
    case _: True{}

def Ports.are_lent(t: H.Ports(), +slot: Nat, +lent: List<&2, Ro.Spot>) -> Bool:
  match t:
    case Tr.Tree.none{}: True{}
    case Tr.Tree.node{p, x, y}: Port.is_lent(p, slot, lent) && Ports.are_lent(x, slot, lent) && Ports.are_lent(y, slot, lent)

def Live.of(+live: H.Live, lent: List<&2, Ro.Spot>) -> H.Live:
  match live lent:
    case H.Live{+slot, +t, +ps} +xs: Bool.pick(H.Live, Regions.are_lent(t, slot, xs) && Ports.are_lent(ps, slot, xs), H.Live{slot, t, ps}, Live.none())

def Mapped.of(takes: R.Reach, mapped: Bool) -> Bool:
  match takes:
    case R.Reach.never{}: False{}
    case _: mapped

def Entries.lend(es: List<&2, Ro.Entry>, xs: List<&2, Ro.Spot>) -> List<&2, Ro.Spot>:
  match es:
    case Nil{}: xs
    case Con{Ro.Entry.block{x, _, _}, rest}: Entries.lend(rest, Con{x, xs})
    case Con{Ro.Entry.retire{_}, rest}: Entries.lend(rest, xs)

# The pair
# --------

# What the pair does in one step. All of it is free, and the law holds for each list of choices.
# takes: whose steps are taken in, one after the other, before anything starts. places: who gets the calls that come now, one after
# the other. evicts: cells or keys that a side gives up, although they are still of use
type Evict is Data:
  Evict{w: L.Who, cell: U32}

# live, mapped: what the host protects in the step of who, and whether it read its input in place. is_lost: the machine of who is lost
type Take is Data:
  Take{who: L.Who, live: H.Live, mapped: Bool, is_lost: Bool}

type Choice is Data:
  Choice{takes: List<&2, Take>, places: List<&2, L.Who>, evicts: List<&2, Evict>}

def Evicts.give_up(es: List<&2, Evict>, l: L.Link) -> L.Link:
  match es:
    case Nil{}: l
    case Con{Evict{w, k}, rest}: Evicts.give_up(rest, L.Link.give_up(l, w, k))

# main does all by itself
def Choice.last() -> Choice:
  Choice{[Take{L.Who.one{}, Live.none(), False{}, False{}}], Nil{}, Nil{}}

type Next is Data:
  Next{c: Choice, is_last: Bool, rest: List<&2, Choice>}

# the word of the user, which only main hears
def Say.is_user(-A: Data, s: Ro.Say<A>) -> Bool:
  match s:
    case Ro.Say.begin{_}: True{}
    case Ro.Say.response{_}: True{}
    case _: False{}

def Says.has_user(-A: Data, ss: List<&2, Ro.Say<A>>) -> Bool:
  match ss:
    case Nil{}: False{}
    case Con{s, rest}: Say.is_user(A, s) || Says.has_user(A, rest)

# without a choice left: the word of the user starts main, so nobody is taken in then
def Next.of(cs: List<&2, Choice>, has_user: Bool) -> Next:
  match cs has_user:
    case Nil{} True{}: Next{Choice{Nil{}, Nil{}, Nil{}}, True{}, Nil{}}
    case Nil{} False{}: Next{Choice.last(), True{}, Nil{}}
    case Con{c, rest} _: Next{c, False{}, rest}

# lent: all that the role published, to say what the host may protect. Only this statement has it. row: the bytes of the step that runs now
type Held is Data:
  Held{lent: List<&2, Ro.Spot>, row: T.Bytes()}

type Both<-A: Data, -B: Data> is Data:
  Both{a: A, b: B, l: L.Link, h: Heap<T.Bytes()>, of_a: Held, of_b: Held, choices: List<&2, Choice>}

def Held.lend(x: Held, es: List<&2, Ro.Entry>) -> Held:
  match x:
    case Held{lent, row}: Held{Entries.lend(es, lent), row}

def Held.start(row: Maybe<&2, List<&2, Ro.Say<L.Body>>>, x: Held, h: Heap<T.Bytes()>) -> Held:
  match row x:
    case Some{ss} Held{lent, _}: Held{lent, Ro.Says.bytes(Says.of(~T.Bytes(), ~Nil{}, ss, h))}
    case None{} same: same

# cap: about the most bytes that go to a role or to the outside at once. slots: how many calls and blocks a role has room for
type Driver<-A: Data, -B: Data> is Data:
  Driver{a: A, b: B, choices: List<&2, Choice>, cap: Nat, slots: U32}

type Size<-A: Data, -B: Data> is Data:
  Size{a: A, b: B, choices: Nat, cap: Nat}

def Driver.size(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb, d: Driver<Da, Db>) -> Size<Sa, Sb>:
  match d:
    case Driver{a, b, choices, cap, _}: Size{size_a(a), size_b(b), List.length(&2, Choice, choices), cap}

# the program of the pair: its first byte says whether it is main
def Both.program(main: Bool, wa: T.Bytes(), wb: T.Bytes()) -> T.Bytes():
  Con{Sd.Word.from_nat(8n, Bool.pick(Nat, main, 1n, 0n)), F.Bytes.pack(wa, wb)}

def Both.new(~A: Data, ~B: Data, a: A, b: B, main: Bool, choices: List<&2, Choice>, cap: Nat, slots: U32) -> Both<A, B>:
  Both{a, b, L.Link.new(main, cap, slots), Heap{L.Supply.new(), Tr.Tree.none{}}, Held{Nil{}, Nil{}}, Held{Nil{}, Nil{}}, choices}

def Both.start.of(~Da: Data, ~Db: Data, ~A: Data, ~B: Data, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B,
  m: Maybe<&2, F.Modules>, main: Bool, d: Driver<Da, Db>) -> Both<A, B>:
  match m d:
    case Some{F.Modules{wa, wb}} Driver{a, b, choices, cap, slots}: Both.new(~A, ~B, start_a(wa)(a), start_b(wb)(b), main, choices, cap, slots)
    case None{} Driver{a, b, choices, cap, slots}: Both.new(~A, ~B, start_a(Nil{})(a), start_b(Nil{})(b), main, choices, cap, slots)

def Both.start(~Da: Data, ~Db: Data, ~A: Data, ~B: Data, ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B,
  w: T.Bytes(), d: Driver<Da, Db>) -> Both<A, B>:
  match w:
    case Con{m, rest}: Both.start.of(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, F.Bytes.unpack(rest), Nat.is_eq(Word.to_nat(8n, m), 1n), d)
    case Nil{}: Both.start.of(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, None{}, False{}, d)

def Body.read(x: Maybe<&2, T.Bytes()>, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Some{+bs}: Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_eq(Ro.size(bs), n), Some{bs}, None{})
    case None{}: None{}

# the address of a block is the number of its body
def Both.read(~A: Data, ~B: Data, x: Both<A, B>, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Both{_, _, _, h, _, _, _}: Body.read(Heap.get(~T.Bytes(), h, U32.from_nat(a)), n)

def Pulses(-A: Data, -B: Data) -> Data:
  Maybe<&2, H.Pulse<Both<A, B>>>

def Both.link(~A: Data, ~B: Data, x: Both<A, B>) -> L.Link:
  match x:
    case Both{_, _, l, _, _, _, _}: l

def Both.with_link(~A: Data, ~B: Data, x: Both<A, B>, l: L.Link) -> Both<A, B>:
  match x:
    case Both{a, b, _, h, xa, xb, choices}: Both{a, b, l, h, xa, xb, choices}

def Both.told_by(~A: Data, ~B: Data, x: Both<A, B>, w: L.Who, l: L.Link, h: Heap<T.Bytes()>, es: List<&2, Ro.Entry>) -> Both<A, B>:
  match x w:
    case Both{a, b, _, _, xa, xb, choices} L.Who.one{}: Both{a, b, l, h, Held.lend(xa, es), xb, choices}
    case Both{a, b, _, _, xa, xb, choices} _: Both{a, b, l, h, xa, Held.lend(xb, es), choices}

def Parts.told(~A: Data, ~B: Data, p: Parts<T.Bytes()>, +x: Both<A, B>, +w: L.Who, es: List<&2, Ro.Entry>, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>) -> Both<A, B>:
  match p:
    case Parts{h, ps}: Both.told_by(~A, ~B, x, w, L.Link.told(Both.link(~A, ~B, x), w, ps, ns, last, q), h, es)

def Asked.told(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Asked<T.Bytes()>, y: X, x: Both<A, B>, w: L.Who, +es: List<&2, Ro.Entry>, ns: List<&2, Ro.Note>, last: Ro.Last) -> Both<A, B>:
  match k:
    case Asked{h, q}: Parts.told(~A, ~B, Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Parts{h, Nil{}}), x, w, es, ns, last, q)

def Both.heap(~A: Data, ~B: Data, x: Both<A, B>) -> Heap<T.Bytes()>:
  match x:
    case Both{_, _, _, h, _, _, _}: h

# all that the role w said. y: the role after its step
def Both.told(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, t: Ro.Tell, +y: X, +x: Both<A, B>, w: L.Who) -> Both<A, B>:
  match t:
    case Ro.Tell{es, ns, +last}: Asked.told(~A, ~B, ~X, ~read, Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, Both.heap(~A, ~B, x)), y, x, w, es, ns, last)

def Out.pulse(~A: Data, ~B: Data, o: L.Out, x: Both<A, B>) -> Pulses(A, B):
  match o x:
    case L.Out{+l, w} Both{a, b, _, h, xa, xb, choices}:
      +k = Heap.free(~T.Bytes(), L.Link.gone(l), h)
      +y: Both<A, B> = Both{a, b, L.Link.with_gone(l, Nil{}), k, xa, xb, choices}
      Some{Bool.pick(H.Pulse<Both<A, B>>, L.Link.is_full(l) || Heap.is_full(T.Bytes(), k), H.Pulse.end{y, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{y, Ro.Tell.bytes(w)})}

def Launch.one(~A: Data, ~B: Data, x: L.Launch, y: Both<A, B>) -> Both<A, B>:
  match x y:
    case L.Launch{l, row} Both{a, b, _, +h, xa, xb, choices}: Both{a, b, l, h, Held.start(row, xa, h), xb, choices}

def Launch.two(~A: Data, ~B: Data, x: L.Launch, y: Both<A, B>) -> Both<A, B>:
  match x y:
    case L.Launch{l, row} Both{a, b, _, +h, xa, xb, choices}: Both{a, b, l, h, xa, Held.start(row, xb, h), choices}

def Both.one(~A: Data, ~B: Data, +x: Both<A, B>) -> Both<A, B>:
  Launch.one(~A, ~B, L.Link.launch(Both.link(~A, ~B, x), L.Who.one{}), x)

def Both.two(~A: Data, ~B: Data, +x: Both<A, B>) -> Both<A, B>:
  Launch.two(~A, ~B, L.Link.launch(Both.link(~A, ~B, x), L.Who.two{}), x)

def Both.out(~A: Data, ~B: Data, +x: Both<A, B>, is_last: Bool) -> Pulses(A, B):
  Out.pulse(~A, ~B, L.Link.out_of(Both.link(~A, ~B, x), is_last), x)

# both roles start before the pair speaks, so they run while the outside works
def Both.say(~A: Data, ~B: Data, +x: Both<A, B>, es: List<&2, Evict>, is_last: Bool) -> Pulses(A, B):
  Both.out(~A, ~B, Both.one(~A, ~B, Both.two(~A, ~B, Both.with_link(~A, ~B, x, L.Link.clean(Evicts.give_up(es, Both.link(~A, ~B, x)))))), is_last)

def Both.is_main(~A: Data, ~B: Data, x: Both<A, B>, w: L.Who) -> Bool:
  L.Link.main(Both.link(~A, ~B, x)) && L.Who.is_same(w, L.Who.one{})

# next: what the pair does after this take

def Both.end.if(~A: Data, ~B: Data, is_over: Bool, +x: Both<A, B>, w: L.Who, o: Oc.Outcome, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  match is_over:
    case True{}: Some{H.Pulse.end{x, o}}
    case False{}: next(Both.with_link(~A, ~B, x, L.Link.died(Both.link(~A, ~B, x), w)))

def Outcome.is_short(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.not_done{}: True{}
    case _: False{}

# the role w ended with o. The pair ends with its main, and lives on without a helper. A role with too little fuel ends the pair in the same way: End.is_right
# (role.bend) allows not_done only without Due, and Due holds for a helper too
def Both.end(~A: Data, ~B: Data, +x: Both<A, B>, +w: L.Who, +o: Oc.Outcome, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  Both.end.if(~A, ~B, Both.is_main(~A, ~B, x, w) || Outcome.is_short(o), x, w, o, next)

def Tell.heard(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, t: Maybe<&2, Ro.Tell>, y: X, x: Both<A, B>, w: L.Who, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  match t:
    case Some{t}: next(Both.told(~A, ~B, ~X, ~read, t, y, x, w))
    case None{}: Some{H.Pulse.end{x, Oc.Outcome.unsupported{}}}

# a step of w. put: the pair with the role after it
def Both.taken(~A: Data, ~B: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, p: Maybe<&2, H.Pulse<X>>, put: X -> Both<A, B>, w: L.Who, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  match p:
    # a forbidden write of a role is one of the pair
    case None{}: None{}
    case Some{H.Pulse.reply{+y, bs}}: Tell.heard(~A, ~B, ~X, ~read, Rd.Tell.read(bs), y, put(y), w, next)
    case Some{H.Pulse.end{y, o}}: Both.end(~A, ~B, put(y), w, o, next)

def Both.act(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach,
  act: L.Act, x: Both<A, B>, f: Nat, live: H.Live, mapped: Bool, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  match act x:
    case L.Act.take{L.Who.one{}} Both{a, b, l, h, Held{+lent, row}, xb, choices}:
      Both.taken(~A, ~B, ~A, ~read_a, drive_a(Live.of(live, Ro.Lent.by(gives_a, lent)))(Mapped.of(takes_a, mapped))(f)(a)(row),
        y => Both{y, b, L.Link.taken(l, L.Who.one{}), h, Held{lent, Nil{}}, xb, choices}, L.Who.one{}, next)
    case L.Act.take{_} Both{a, b, l, h, xa, Held{+lent, row}, choices}:
      Both.taken(~A, ~B, ~B, ~read_b, drive_b(Live.of(live, Ro.Lent.by(gives_b, lent)))(Mapped.of(takes_b, mapped))(f)(b)(row),
        y => Both{a, y, L.Link.taken(l, L.Who.two{}), h, xa, Held{lent, Nil{}}, choices}, L.Who.two{}, next)
    case L.Act.wake{c} +y: next(Both.with_link(~A, ~B, y, L.Link.wake(Both.link(~A, ~B, y), c)))
    case L.Act.idle{} y: next(y)

def Both.acting(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach,
  y: L.Acting, x: Both<A, B>, f: Nat, live: H.Live, mapped: Bool, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  match y:
    case L.Acting{l, act}: Both.act(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, act, Both.with_link(~A, ~B, x, l), f, live, mapped, next)

def Both.take(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach,
  t: Take, f: Nat, +x: Both<A, B>, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  match t:
    case Take{L.Who.one{}, _, _, True{}}: Both.end(~A, ~B, x, L.Who.one{}, Oc.Outcome.no_result{}, next)
    case Take{L.Who.two{}, _, _, True{}}: Both.end(~A, ~B, x, L.Who.two{}, Oc.Outcome.no_result{}, next)
    case Take{w, live, mapped, _}:
      Both.acting(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, L.Link.act(Both.link(~A, ~B, x), w), x, f, live, mapped, next)

def Both.takes(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach,
  ts: List<&2, Take>, +f: Nat, x: Both<A, B>, next: Both<A, B> -> Pulses(A, B)) -> Pulses(A, B):
  match ts:
    case Nil{}: next(x)
    case Con{t, rest}:
      Both.take(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, t, f, x,
        y => Both.takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, rest, f, y, next))

def Row.heard(~A: Data, ~B: Data, s: Says<T.Bytes()>, x: Both<A, B>, places: List<&2, L.Who>, rest: List<&2, Choice>) -> Both<A, B>:
  match s x:
    case Says{h, ss} Both{a, b, l, _, xa, xb, _}: Both{a, b, L.Link.says(ss, L.Link.next(l, places)), h, xa, xb, rest}

def Both.choices(~A: Data, ~B: Data, x: Both<A, B>) -> List<&2, Choice>:
  match x:
    case Both{_, _, _, _, _, _, choices}: choices

def Both.next(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach,
  n: Next, row: List<&2, Ro.Say<T.Bytes()>>, f: Nat, +x: Both<A, B>) -> Pulses(A, B):
  match n:
    case Next{Choice{ts, places, es}, is_last, rest}:
      Both.takes(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, ts, f,
        Row.heard(~A, ~B, Says.name(~T.Bytes(), ~Ro.size, row, Says{Both.heap(~A, ~B, x), Nil{}}), x, places, rest), y => Both.say(~A, ~B, y, es, is_last))

def Both.hear(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach,
  row: Maybe<&2, List<&2, Ro.Say<T.Bytes()>>>, f: Nat, +x: Both<A, B>) -> Pulses(A, B):
  match row:
    case Some{+ss}: Both.next(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Next.of(Both.choices(~A, ~B, x), Says.has_user(T.Bytes(), ss)), ss, f, x)
    case None{}: Some{H.Pulse.end{x, Oc.Outcome.unsupported{}}}

# The pair copies its input, so it does not look at mapped. It uses the place of a block again when nobody needs the block. So it gives with Never, and does not look at live
def Both.drive(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach,
  live: H.Live, mapped: Bool, f: Nat, x: Both<A, B>, bs: T.Bytes()) -> Pulses(A, B):
  Both.hear(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b, Rd.Says.all(bs), f, x)

# The step: from two roles to one
# -------------------------------
#
# When wa is a right role of the program q (main or a helper), and wb is a right helper of it, their pair is a right role of q, main or a helper as
# wa is. Its two roles can have any reach. The pair takes with any reach, and gives with Never. So it can be put into another pair
def Pair.is_role(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~gives_a: R.Reach, ~gives_b: R.Reach, ~takes_a: R.Reach, ~takes_b: R.Reach, ~names: Fs.Prog -> Bo.Names) -> Type:
  @+main: Bool -> @+q: Fs.Prog -> @+p: T.Bytes() -> @+wa: T.Bytes() -> @+wb: T.Bytes() ->
    Ro.Role.is_right(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p) ->
    Ro.Role.is_right(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p) ->
    Ro.Role.is_right(~Driver<Da, Db>, ~Size<Sa, Sb>, ~Both<A, B>, ~Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b),
      ~Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Both.read(~A, ~B),
      ~Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~gives_a, ~gives_b, ~takes_a, ~takes_b),
      ~R.Reach.never{}, ~R.Reach.always{}, ~names, main, Both.program(main, wa, wb), q, p)
