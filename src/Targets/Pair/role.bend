# What a role owes to the other side
# ==================================
#
# A role is a program that a pair starts: the main that offers calls, or a helper that runs them. It gets a row of commands for
# each step and answers with one message, which can offer, answer and drop many calls at once. The law speaks of values, not of the tables of a coordinator, and names no target.

import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ../shared/reach.bend as R
import ../../Compiler/Flow/impl.bend as Fl
import ../../Compiler/Flow/spec.bend as Fs
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Native/calls.bend as Nc
import ../../Session/impl.bend as Sn
import ./Model/host.bend as H
import ./Model/impl.bend as F
import ./partner.bend as Pa
import ./body.bend as B

# Commands
# --------

def size(bs: T.Bytes()) -> Nat:
  List.length(&2, Word(8n), bs)

# a block for the cell of a role. kids: the cells of its children. A: how a body is held, bytes for a role
type Slice<-A: Data> is Data:
  Slice{cell: U32, kids: List<&2, U32>, body: A}

# the block at the cell root, after these slices
type Handle<-A: Data> is Data:
  Handle{root: U32, slices: List<&2, Slice<A>>}

type Say<-A: Data> is Data:
  # to main: the input, and the response to its request
  Say.begin{i: A}
  Say.response{r: A}
  # to a helper: a call to run, and a call that nobody needs any more
  Say.submit{t: U32, h: Handle<A>}
  Say.cancel{t: U32}
  # the answer to an open offer, in any later row: the role runs the call itself, or here is the value. The offer ends with it
  Say.local{t: U32}
  Say.value{t: U32, h: Handle<A>}
  Say.evict{cells: List<&2, U32>}
  # a hint: whether offers are welcome from now on
  Say.welcome{yes: Bool}

# tickets, keys and cells
def Name.put(n: U32, tail: T.Bytes()) -> T.Bytes():
  F.Field.put(U32.to_nat(n), tail)

def Names.put(ns: List<&2, U32>, tail: T.Bytes()) -> T.Bytes():
  match ns:
    case Nil{}: tail
    case Con{n, rest}: Name.put(n, Names.put(rest, tail))

def Names.list(+ns: List<&2, U32>, tail: T.Bytes()) -> T.Bytes():
  F.Field.put(List.length(&2, U32, ns), Names.put(ns, tail))

def Bytes.put(+bs: T.Bytes(), tail: T.Bytes()) -> T.Bytes():
  F.Field.put(size(bs), List.append(&2, Word(8n), bs, tail))

def Slices.put(ss: List<&2, Slice<T.Bytes()>>, tail: T.Bytes()) -> T.Bytes():
  match ss:
    case Nil{}: tail
    case Con{Slice{cell, kids, body}, rest}: Name.put(cell, Names.list(kids, Bytes.put(body, Slices.put(rest, tail))))

def Handle.put(h: Handle<T.Bytes()>, tail: T.Bytes()) -> T.Bytes():
  match h:
    case Handle{root, +ss}: Name.put(root, F.Field.put(List.length(&2, Slice<T.Bytes()>, ss), Slices.put(ss, tail)))

def Say.put(s: Say<T.Bytes()>, tail: T.Bytes()) -> T.Bytes():
  match s:
    case Say.begin{i}: F.Field.put(1n, Bytes.put(i, tail))
    case Say.response{r}: F.Field.put(2n, Bytes.put(r, tail))
    case Say.submit{t, h}: F.Field.put(3n, Name.put(t, Handle.put(h, tail)))
    case Say.cancel{t}: F.Field.put(4n, Name.put(t, tail))
    case Say.local{t}: F.Field.put(6n, Name.put(t, tail))
    case Say.value{t, h}: F.Field.put(7n, Name.put(t, Handle.put(h, tail)))
    case Say.evict{cells}: F.Field.put(9n, Names.list(cells, tail))
    case Say.welcome{yes}: F.Field.put(Bool.pick(Nat, yes, 11n, 12n), tail)

# what a step gets
def Says.bytes(ss: List<&2, Say<T.Bytes()>>) -> T.Bytes():
  match ss:
    case Nil{}: F.Field.put(0n, Nil{})
    case Con{s, rest}: Say.put(s, Says.bytes(rest))

# Messages
# --------

# n bytes from the address a on in the memory of the role
type Spot is Data:
  Spot{a: Nat, n: Nat}

type Entry is Data:
  # a block with this key. Its children have the keys kids
  Entry.block{at: Spot, k: U32, kids: List<&2, U32>}
  Entry.retire{k: U32}

type Note is Data:
  # an offer of the call in the block at. Its ticket is open from now on, and the role goes on. parent: the call that this one is a part of, in a helper
  Note.fork{parent: Maybe<&2, U32>, t: U32, at: U32}
  # the value of a call is in the block at
  Note.ready{t: U32, at: U32}
  # a helper has no value for this call
  Note.none{t: U32}
  # an offered call is not needed any more
  Note.drop{t: U32}

# what the role does next
type Last is Data:
  # it can go on
  Last.go{}
  # a request to the user. main can not go on without the response
  Last.ask{q: Spot}
  # it can not go on before one of these offers has ended. No names: any of its open offers. For a helper a new call will do, too
  Last.wait{ts: List<&2, U32>}

# the notes count from left to right, and all of them can use all of the entries
type Tell is Data:
  Tell{es: List<&2, Entry>, ns: List<&2, Note>, last: Last}

def Head.put(+head: T.Bytes(), tail: T.Bytes()) -> T.Bytes():
  Bytes.put(head, tail)

def Entry.put(a: Nat, n: Nat, h: T.Bytes(), tail: T.Bytes()) -> T.Bytes():
  F.Field.put(a, F.Field.put(n, Bytes.put(h, tail)))

def Entries.put(es: List<&2, Entry>) -> T.Bytes():
  match es:
    case Nil{}: Nil{}
    case Con{Entry.block{Spot{a, n}, k, kids}, rest}: Entry.put(a, n, Name.put(k, Names.list(kids, Nil{})), Entries.put(rest))
    case Con{Entry.retire{k}, rest}: Entry.put(0n, 0n, Name.put(k, Nil{}), Entries.put(rest))

def Note.put(n: Note, tail: T.Bytes()) -> T.Bytes():
  match n:
    case Note.fork{None{}, t, at}: Names.put([2, t, at], tail)
    case Note.fork{Some{p}, t, at}: Names.put([9, t, at, p], tail)
    case Note.ready{t, at}: Names.put([4, t, at], tail)
    case Note.none{t}: Names.put([5, t], tail)
    case Note.drop{t}: Names.put([6, t], tail)

def Notes.put(ns: List<&2, Note>) -> T.Bytes():
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: Note.put(n, Notes.put(rest))

# the head has the last word and then the notes. A request is the first entry
def Tell.bytes(w: Tell) -> T.Bytes():
  match w:
    case Tell{es, ns, Last.ask{Spot{a, n}}}: Head.put(Names.put([0], Notes.put(ns)), Entry.put(a, n, Nil{}, Entries.put(es)))
    case Tell{es, ns, Last.go{}}: Head.put(Names.put([7], Notes.put(ns)), Entries.put(es))
    case Tell{es, ns, Last.wait{ts}}: Head.put(Names.put([3], Names.list(ts, Notes.put(ns))), Entries.put(es))

# What both sides know
# --------------------

type Row<-A: Data> is Data:
  Row{k: U32, x: A}

def Table(-A: Data) -> Data:
  List<&2, Row<A>>

def Table.get(~A: Data, t: Table(A), +k: U32) -> Maybe<&2, A>:
  match t:
    case Nil{}: None{}
    case Con{Row{j, x}, rest}: Bool.pick(Maybe<&2, A>, U32.is_eq(j, k), Some{x}, Table.get(~A, rest, k))

def Row.unless(-A: Data, out: Bool, r: Row<A>, rest: Table(A)) -> Table(A):
  match out:
    case True{}: rest
    case False{}: Con{r, rest}

def Table.del(~A: Data, t: Table(A), +k: U32) -> Table(A):
  match t:
    case Nil{}: Nil{}
    case Con{Row{+j, x}, rest}: Row.unless(A, U32.is_eq(j, k), Row{j, x}, Table.del(~A, rest, k))

def Table.put(~A: Data, t: Table(A), +k: U32, x: A) -> Table(A):
  Con{Row{k, x}, Table.del(~A, t, k)}

def Table.cut(~A: Data, ks: List<&2, U32>, t: Table(A)) -> Table(A):
  match ks:
    case Nil{}: t
    case Con{k, rest}: Table.del(~A, Table.cut(~A, rest, t), k)

# what a cell or a key stands for
def Blocks() -> Data:
  Table(B.Item)

def Item.value(x: Maybe<&2, B.Item>) -> Maybe<&2, Fl.Val>:
  match x:
    case Some{B.Item.val{v}}: Some{v}
    case _: None{}

def Item.offer(x: Maybe<&2, B.Item>) -> Maybe<&2, Pa.Offer>:
  match x:
    case Some{B.Item.call{t}}: Some{t}
    case _: None{}

def Blocks.values(+b: Blocks(), ks: List<&2, U32>) -> Maybe<&2, List<&2, Fl.Val>>:
  match ks:
    case Nil{}: Some{Nil{}}
    case Con{k, rest}: Maybe.bind(&2, Fl.Val, List<&2, Fl.Val>, Item.value(Table.get(~B.Item, b, k)),
      v => Maybe.map(&2, List<&2, Fl.Val>, List<&2, Fl.Val>, vs => Con{v, vs}, Blocks.values(b, rest)))

# with one block more. A parent has the values that its children have now
def Blocks.add(ns: B.Names, +b: Blocks(), k: U32, kids: List<&2, U32>, bs: Maybe<&2, T.Bytes()>) -> Maybe<&2, Blocks()>:
  Maybe.map(&2, B.Item, Blocks(), x => Table.put(~B.Item, b, k, x),
    Maybe.bind(&2, List<&2, Fl.Val>, B.Item, Blocks.values(b, kids), vs => Maybe.bind(&2, T.Bytes(), B.Item, bs, body => B.Body.is(ns, vs, body))))

def Slices.read(ss: List<&2, Slice<T.Bytes()>>, +ns: B.Names, b: Maybe<&2, Blocks()>) -> Maybe<&2, Blocks()>:
  match ss b:
    case Nil{} now: now
    case Con{Slice{cell, kids, body}, rest} Some{now}: Slices.read(rest, ns, Blocks.add(ns, now, cell, kids, Some{body}))
    case _ None{}: None{}

# a call that was offered, and the call that it is a part of
type Open is Data:
  Open{parent: Maybe<&2, U32>, t: Pa.Offer}

# what the next row must bring
type Wait is Data:
  Wait.none{}
  Wait.begin{}
  Wait.response{}
  # the end of one of these offers, or a new call
  Wait.any{ts: List<&2, U32>}

# got: the cells of the role. sent: its keys. lent: all that it published. open: its offers without an answer. work: the calls of a helper.
# rest: the responses to come. asked: the requests so far
type Talk is Data:
  Talk{got: Blocks(), sent: Blocks(), lent: List<&2, Spot>, wait: Wait, open: Table(Open), work: Table(Pa.Offer),
    rest: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>}

# both roles start with nothing. main waits for the input
def Talk.new(main: Bool, rs: List<&2, T.Bytes()>) -> Talk:
  Talk{Nil{}, Nil{}, Nil{}, Bool.pick(Wait, main, Wait.begin{}, Wait.none{}), Nil{}, Nil{}, rs, Nil{}}

# What a value or a call must be
# ------------------------------

# the program q of the book p, and what the user sends: the input i and the responses rs
type Run is Data:
  Run{q: Fs.Prog, p: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>}

# In memory a list of one value looks like this value. So a level of an offer, or a value, can stand for either
def Level.is_like(sent: Fl.Val, +real: Fl.Val) -> Type:
  {sent == real : Fl.Val} | {Fl.Val.con{sent, Fl.Val.nil{}} == real : Fl.Val}

def Levels.are_like(sent: Fl.Val, real: Fl.Val) -> Type:
  match sent real:
    case Fl.Val.con{+x, xs} Fl.Val.con{+y, ys}: Level.is_like(x, y) & Levels.are_like(xs, ys)
    case Fl.Val.nil{} Fl.Val.nil{}: Unit
    case _ _: Empty

# the sent call can stand for the real one
def Offer.is_like(sent: Pa.Offer, real: Pa.Offer) -> Type:
  match sent real:
    case Pa.Offer{+f, vs, +hs} Pa.Offer{g, us, ks}: {f == g : Nt.Fn} & {hs == ks : Nc.Holes()} & Levels.are_like(vs, us)

# some place of the run needs this call
def Offer.is_needed(r: Run, +o: Pa.Offer) -> Type:
  match r:
    case Run{+q, _, +i, +rs}: Sigma<Pa.Path, path => Sigma<Nat, k => Sigma<Pa.Offer, t => Pa.Fork.at(q, i, rs, path, k, t) & Offer.is_like(o, t)>>>

# the values vs of a frame from the level i on, and nothing at the holes
def Values.left(vs: Fl.Val, +hs: Nc.Holes(), +i: Nat) -> Fl.Val:
  match vs:
    case Fl.Val.con{x, rest}: Fl.Val.con{Bool.pick(Fl.Val, Nc.Holes.has(hs, i), Fl.Val.opq{}, x), Values.left(rest, hs, 1n+i)}
    case _: Fl.Val.nil{}

def Holes.are_in(gs: Nc.Holes(), +hs: Nc.Holes()) -> Bool:
  match gs:
    case Nil{}: True{}
    case Con{j, rest}: Nc.Holes.has(hs, j) && Holes.are_in(rest, hs)

def Holes.go(b: Maybe<&2, Nc.Beside>, hs: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Bool) -> Bool:
  match b hs:
    case None{} Some{h}: more(h)
    case _ _: False{}

# the code from s on gets stuck in at most k steps. It uses no hole and does not leave its block before, and it does not
# come to a call beside. So it gets stuck whatever the values of the holes are
def Step.sticks(k: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +hs: Nc.Holes()) -> Bool:
  match k s:
    case _ Fl.Step.stuck{}: True{}
    case 1n+m Fl.Step.next{Fl.State{+c, +e, +js}}:
      Holes.go(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), h => Step.sticks(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), h))
    case _ _: False{}

# a frame of the run gets stuck before it comes to this call. A program can go on without an end before it gives this frame
# its value. So the program is not stuck, and nobody needs the call. us: the values of the frame that go over
def Offer.is_stuck(r: Run, o: Pa.Offer) -> Type:
  match r o:
    case Run{+q, _, +i, +rs} Pa.Offer{+f, us, +hs}:
      Sigma<Pa.Path, path => Sigma<Fl.Val, vs => Sigma<Nc.Holes(), gs => Sigma<Nat, k =>
        {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>} &
          {Holes.are_in(gs, hs) == True{} : Bool} &
          Levels.are_like(us, Values.left(vs, hs, 1n)) &
          {Step.sticks(k, Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs) == True{} : Bool}>>>>

# a place of the run needs this call, or its frame gets stuck before it
def Offer.is_real(+r: Run, +o: Pa.Offer) -> Type:
  Offer.is_needed(r, o) | Offer.is_stuck(r, o)

# the call b is never wrong while the frames f and fs wait for it. When the call before b ends, the run without
# helpers comes to b, so this holds for its frames
def Beside.is_safe(+bs: List<&2, Fl.Block>, +b: Nc.Beside, +f: Fl.Frame, +fs: List<&2, Fl.Frame>) -> Type:
  @+n: Nat -> {Fl.State.run(n, bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs})) == Fl.Step.wrong{} : Fl.Step} -> Empty

# v is right for each place that it can stand for, when some frames can wait for it there. u: the value there. A
# helper reads v from a word in memory, and v and the list [v] are one word: so u is v or [v]
def Offer.gives(r: Run, +o: Pa.Offer, +v: Fl.Val) -> Type:
  match r:
    case Run{+q, _, +i, +rs}:
      {Fl.Val.is_term(v) == True{} : Bool} &
      (@+path: Pa.Path -> @+k: Nat -> @+t: Pa.Offer -> Pa.Fork.at(q, i, rs, path, k, t) -> Offer.is_like(o, t) ->
        Sigma<Nc.Beside, b => {Pa.Offer.beside(k, Fs.Prog.blocks(q), t) == Some{b} : Maybe<&2, Nc.Beside>} &
          (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Beside.is_safe(Fs.Prog.blocks(q), b, f, fs) -> Sigma<Fl.Val, u => Level.is_like(v, u) & Nc.Beside.gives(Fs.Prog.blocks(q), b, u)>)>)

# What a role may count on
# ------------------------

type Claim is Data:
  Claim.input{i: T.Bytes()}
  Claim.same{a: T.Bytes(), b: T.Bytes()}
  Claim.real{o: Pa.Offer}
  Claim.gives{o: Pa.Offer, v: Fl.Val}

def Claim.holds(r: Run, c: Claim) -> Type:
  match r c:
    case Run{_, _, i, _} Claim.input{a}: {a == i : T.Bytes()}
    case _ Claim.same{a, b}: {a == b : T.Bytes()}
    case s Claim.real{o}: Offer.is_real(s, o)
    case s Claim.gives{o, v}: Offer.gives(s, o, v)

def Claims.hold(+r: Run, cs: List<&2, Claim>) -> Type:
  match cs:
    case Nil{}: Unit
    case Con{c, rest}: Claim.holds(r, c) & Claims.hold(r, rest)

# None: a command that must not come
type Heard is Data:
  Heard{t: Talk, cs: List<&2, Claim>}

type Landed is Data:
  Landed{got: Blocks(), x: Maybe<&2, B.Item>}

def Landed.of(+b: Blocks(), root: U32) -> Landed:
  Landed{b, Table.get(~B.Item, b, root)}

def Handle.read(ns: B.Names, b: Blocks(), h: Handle<T.Bytes()>) -> Maybe<&2, Landed>:
  match h:
    case Handle{+root, ss}: Maybe.map(&2, Blocks(), Landed, now => Landed.of(now, root), Slices.read(ss, ns, Some{b}))

def Open.is_under(o: Open, +t: U32) -> Bool:
  match o:
    case Open{Some{p}, _}: U32.is_eq(p, t)
    case _: False{}

# the offers that are no part of the call t
def Opens.without(os: Table(Open), +t: U32) -> Table(Open):
  match os:
    case Nil{}: Nil{}
    case Con{Row{k, +o}, rest}: Row.unless(Open, Open.is_under(o, t), Row{k, o}, Opens.without(rest, t))

def Work.new(there: Maybe<&2, Pa.Offer>, x: Maybe<&2, B.Item>) -> Maybe<&2, Pa.Offer>:
  match there:
    case None{}: Item.offer(x)
    case Some{_}: None{}

# a new call ends the wait of a helper
def Talk.submit(t: Talk, +k: U32, l: Maybe<&2, Landed>) -> Maybe<&2, Heard>:
  match t l:
    case Talk{_, sent, lent, _, open, +work, rest, asked} Some{Landed{got, x}}:
      Maybe.map(&2, Pa.Offer, Heard, (+o) => Heard{Talk{got, sent, lent, Wait.none{}, open, Table.put(~Pa.Offer, work, k, o), rest, asked}, [Claim.real{o}]},
        Work.new(Table.get(~Pa.Offer, work, k), x))
    case _ None{}: None{}

def Open.offer(o: Open) -> Pa.Offer:
  match o:
    case Open{_, t}: t

def Talk.value(t: Talk, +k: U32, l: Maybe<&2, Landed>) -> Maybe<&2, Heard>:
  match t l:
    case Talk{_, sent, lent, wait, +open, work, rest, asked} Some{Landed{got, x}}:
      Maybe.bind(&2, Open, Heard, Table.get(~Open, open, k), o => Maybe.map(&2, Fl.Val, Heard,
        v => Heard{Talk{got, sent, lent, wait, Table.del(~Open, open, k), work, rest, asked}, [Claim.gives{Open.offer(o), v}]}, Item.value(x)))
    case _ None{}: None{}

def Talk.local(t: Talk, +k: U32) -> Maybe<&2, Heard>:
  match t:
    case Talk{got, sent, lent, wait, +open, work, rest, asked}:
      Maybe.map(&2, Open, Heard, _ => Heard{Talk{got, sent, lent, wait, Table.del(~Open, open, k), work, rest, asked}, Nil{}}, Table.get(~Open, open, k))

def Talk.cancel(t: Talk, +k: U32) -> Maybe<&2, Heard>:
  match t:
    case Talk{got, sent, lent, wait, open, +work, rest, asked}:
      Bool.pick(Maybe<&2, Heard>, Maybe.is_some(&2, Pa.Offer, Table.get(~Pa.Offer, work, k)),
        Some{Heard{Talk{got, sent, lent, wait, Opens.without(open, k), Table.del(~Pa.Offer, work, k), rest, asked}, Nil{}}}, None{})

def Talk.got(t: Talk) -> Blocks():
  match t:
    case Talk{got, _, _, _, _, _, _, _}: got

def Say.hear(s: Say<T.Bytes()>, main: Bool, +ns: B.Names, +t: Talk) -> Maybe<&2, Heard>:
  match s main t:
    case Say.begin{i} True{} Talk{got, sent, lent, Wait.begin{}, open, work, rest, asked}:
      Some{Heard{Talk{got, sent, lent, Wait.none{}, open, work, rest, asked}, [Claim.input{i}]}}
    case Say.response{r} True{} Talk{got, sent, lent, Wait.response{}, open, work, Con{a, rest}, asked}:
      Some{Heard{Talk{got, sent, lent, Wait.none{}, open, work, rest, asked}, [Claim.same{r, a}]}}
    case Say.submit{k, h} False{} +u: Talk.submit(u, k, Handle.read(ns, Talk.got(u), h))
    case Say.cancel{k} False{} u: Talk.cancel(u, k)
    case Say.local{k} _ u: Talk.local(u, k)
    case Say.value{k, h} _ +u: Talk.value(u, k, Handle.read(ns, Talk.got(u), h))
    case Say.evict{cells} _ Talk{got, sent, lent, wait, open, work, rest, asked}:
      Some{Heard{Talk{Table.cut(~B.Item, cells, got), sent, lent, wait, open, work, rest, asked}, Nil{}}}
    case Say.welcome{_} _ u: Some{Heard{u, Nil{}}}
    case _ _ _: None{}

def Heard.also(cs: List<&2, Claim>, h: Maybe<&2, Heard>) -> Maybe<&2, Heard>:
  match h:
    case Some{Heard{t, ds}}: Some{Heard{t, List.append(&2, Claim, cs, ds)}}
    case None{}: None{}

def Opens.have(os: Table(Open), +k: U32) -> Bool:
  Maybe.is_some(&2, Open, Table.get(~Open, os, k))

def Opens.have_all(ts: List<&2, U32>, +os: Table(Open)) -> Bool:
  match ts:
    case Nil{}: True{}
    case Con{t, rest}: Opens.have(os, t) && Opens.have_all(rest, os)

# a row of commands is right when at its end the role can go on
def Wait.is_over(w: Wait, open: Table(Open)) -> Bool:
  match w:
    case Wait.none{}: True{}
    case Wait.any{ts}: Bool.not(Opens.have_all(ts, open))
    case _: False{}

def Talk.ready(t: Talk) -> Maybe<&2, Heard>:
  match t:
    case Talk{got, sent, lent, wait, +open, work, rest, asked}:
      Bool.pick(Maybe<&2, Heard>, Wait.is_over(wait, open), Some{Heard{Talk{got, sent, lent, Wait.none{}, open, work, rest, asked}, Nil{}}}, None{})

def Heard.next(h: Maybe<&2, Heard>, more: Talk -> Maybe<&2, Heard>) -> Maybe<&2, Heard>:
  match h:
    case Some{Heard{t, cs}}: Heard.also(cs, more(t))
    case None{}: None{}

def Says.hear(ss: List<&2, Say<T.Bytes()>>, +main: Bool, +ns: B.Names, t: Talk) -> Maybe<&2, Heard>:
  match ss:
    case Nil{}: Talk.ready(t)
    case Con{s, rest}: Heard.next(Say.hear(s, main, ns, t), u => Says.hear(rest, main, ns, u))

# What a role owes
# ----------------

type Sent is Data:
  Sent{sent: Blocks(), lent: List<&2, Spot>}

def Sent.with(lent: List<&2, Spot>, b: Maybe<&2, Blocks()>) -> Maybe<&2, Sent>:
  Maybe.map(&2, Blocks(), Sent, now => Sent{now, lent}, b)

# n bytes, or nothing: a block has as many bytes as its message says
def Bytes.exact(x: Maybe<&2, T.Bytes()>, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Some{+bs}: Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_eq(size(bs), n), Some{bs}, None{})
    case None{}: None{}

# x: the role after its step
def Entries.read(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, es: List<&2, Entry>, +ns: B.Names, +x: X, s: Maybe<&2, Sent>) -> Maybe<&2, Sent>:
  match es s:
    case Nil{} now: now
    case Con{Entry.block{Spot{+a, +n}, k, kids}, rest} Some{Sent{sent, lent}}:
      Entries.read(~X, ~read, rest, ns, x, Sent.with(Con{Spot{a, n}, lent}, Blocks.add(ns, sent, k, kids, Bytes.exact(read(x)(a)(n), n))))
    case Con{Entry.retire{k}, rest} Some{Sent{sent, lent}}: Entries.read(~X, ~read, rest, ns, x, Some{Sent{Table.del(~B.Item, sent, k), lent}})
    case _ None{}: None{}

# main offers calls of its own, and a helper calls that are a part of one that it runs
def Parent.is_ok(main: Bool, parent: Maybe<&2, U32>, work: Table(Pa.Offer)) -> Bool:
  match main parent:
    case True{} None{}: True{}
    case False{} Some{k}: Maybe.is_some(&2, Pa.Offer, Table.get(~Pa.Offer, work, k))
    case _ _: False{}

def Sent.next(t: Talk, s: Sent, next: Talk -> Type) -> Type:
  match t s:
    case Talk{got, _, _, wait, open, work, rest, asked} Sent{sent, lent}: next(Talk{got, sent, lent, wait, open, work, rest, asked})

def Talk.sent(t: Talk) -> Sent:
  match t:
    case Talk{_, sent, lent, _, _, _, _, _}: Sent{sent, lent}

# all entries of the message have a meaning
def Told.sent(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +ns: B.Names, +x: X, es: List<&2, Entry>, +t: Talk, next: Talk -> Type) -> Type:
  Sigma<Sent, s => {Entries.read(~X, ~read, es, ns, x, Some{Talk.sent(t)}) == Some{s} : Maybe<&2, Sent>} & Sent.next(t, s, next)>

# the request is the next one that the program gives
def Told.ask(r: Run, main: Bool, t: Talk, bs: Maybe<&2, T.Bytes()>, next: Talk -> Type) -> Type:
  match r t:
    case Run{_, +p, +i, +rs} Talk{got, sent, lent, _, open, work, rest, +asked}:
      {main == True{} : Bool} &
      Sigma<T.Bytes(), q => Sigma<List<&2, Nat>, ns =>
        {bs == Some{q} : Maybe<&2, T.Bytes()>} &
        {Sn.Session.gives(p, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), ns) ==
          Some{Sn.Session.Trace.yield{List.append(&2, T.Bytes(), asked, [q])}} : Maybe<&2, Sn.Session.Trace>} &
        next(Talk{got, sent, lent, Wait.response{}, open, work, rest, List.append(&2, T.Bytes(), asked, [q])})>>

# the ticket is free, the block at has a call, and some place of the program needs it
def Told.fork(+r: Run, main: Bool, parent: Maybe<&2, U32>, +k: U32, at: U32, t: Talk, next: Talk -> Type) -> Type:
  match t:
    case Talk{got, +sent, lent, wait, +open, +work, rest, asked}:
      {Parent.is_ok(main, parent, work) == True{} : Bool} &
      {Table.get(~Open, open, k) == None{} : Maybe<&2, Open>} &
      Sigma<Pa.Offer, o => {Item.offer(Table.get(~B.Item, sent, at)) == Some{o} : Maybe<&2, Pa.Offer>} & Offer.is_real(r, o) &
        next(Talk{got, sent, lent, wait, Table.put(~Open, open, k, Open{parent, o}), work, rest, asked})>

def List.has_one(ts: List<&2, U32>) -> Bool:
  match ts:
    case Nil{}: False{}
    case Con{_, _}: True{}

def Opens.names(os: Table(Open)) -> List<&2, U32>:
  match os:
    case Nil{}: Nil{}
    case Con{Row{k, _}, rest}: Con{k, Opens.names(rest)}

def Waits.of(ts: List<&2, U32>, os: Table(Open)) -> List<&2, U32>:
  match ts:
    case Nil{}: Opens.names(os)
    case Con{t, rest}: Con{t, rest}

# there is something to wait for, and all of it is open. So the next row can bring it
def Told.wait(+ts: List<&2, U32>, t: Talk, next: Talk -> Type) -> Type:
  match t:
    case Talk{got, sent, lent, _, +open, work, rest, asked}:
      {List.has_one(Waits.of(ts, open)) && Opens.have_all(ts, open) == True{} : Bool} & next(Talk{got, sent, lent, Wait.any{Waits.of(ts, open)}, open, work, rest, asked})

def Told.drop(+k: U32, t: Talk, next: Talk -> Type) -> Type:
  match t:
    case Talk{got, sent, lent, wait, +open, work, rest, asked}:
      {Maybe.is_some(&2, Open, Table.get(~Open, open, k)) == True{} : Bool} &
      next(Talk{got, sent, lent, wait, Table.del(~Open, open, k), work, rest, asked})

# the block at has a value of this call. With it ends all that the helper offered for the call
def Told.ready(+r: Run, +k: U32, at: U32, t: Talk, next: Talk -> Type) -> Type:
  match t:
    case Talk{got, +sent, lent, wait, open, +work, rest, asked}:
      Sigma<Pa.Offer, o => Sigma<Fl.Val, v =>
        {Table.get(~Pa.Offer, work, k) == Some{o} : Maybe<&2, Pa.Offer>} &
        {Item.value(Table.get(~B.Item, sent, at)) == Some{v} : Maybe<&2, Fl.Val>} & Offer.gives(r, o, v) &
        next(Talk{got, sent, lent, wait, Opens.without(open, k), Table.del(~Pa.Offer, work, k), rest, asked})>>

# with it ends all that the helper offered for the call
def Told.none(+k: U32, t: Talk, next: Talk -> Type) -> Type:
  match t:
    case Talk{got, sent, lent, wait, open, +work, rest, asked}:
      {Maybe.is_some(&2, Pa.Offer, Table.get(~Pa.Offer, work, k)) == True{} : Bool} &
      next(Talk{got, sent, lent, wait, Opens.without(open, k), Table.del(~Pa.Offer, work, k), rest, asked})

def Note.is_right(n: Note, +r: Run, main: Bool, t: Talk, next: Talk -> Type) -> Type:
  match n:
    case Note.fork{parent, k, at}: Told.fork(r, main, parent, k, at, t, next)
    case Note.ready{k, at}: Told.ready(r, k, at, t, next)
    case Note.none{k}: Told.none(k, t, next)
    case Note.drop{k}: Told.drop(k, t, next)

def Notes.are_right(ns: List<&2, Note>, +r: Run, +main: Bool, t: Talk, next: Talk -> Type) -> Type:
  match ns:
    case Nil{}: next(t)
    case Con{n, rest}: Note.is_right(n, r, main, t, u => Notes.are_right(rest, r, main, u, next))

def Last.is_right(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, l: Last, r: Run, main: Bool, x: X, t: Talk, next: Talk -> Type) -> Type:
  match l:
    case Last.go{}: next(t)
    case Last.ask{Spot{a, +n}}: Told.ask(r, main, t, Bytes.exact(read(x)(a)(n), n), next)
    case Last.wait{ts}: Told.wait(ts, t, next)

def Tell.is_right(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, w: Tell, +r: Run, +main: Bool, ns: B.Names, +x: X, t: Talk, next: Talk -> Type) -> Type:
  match w:
    case Tell{es, notes, last}: Told.sent(~X, ~read, ns, x, es, t, u => Notes.are_right(notes, r, main, u, v => Last.is_right(~X, ~read, last, r, main, x, v, next)))

# A role that gives up is right: then the ordinary program goes on, or main runs the call. due: whether the fuel is enough
def End.is_right(o: Oc.Outcome, r: Run, main: Bool, due: Bool, t: Talk) -> Type:
  match o r t:
    case Oc.Outcome.halt{reqs, +out} Run{_, +p, +i, +rs} Talk{_, _, _, _, _, _, _, +asked}:
      {main == True{} : Bool} & {reqs == Nil{} : List<&2, T.Bytes()>} &
      Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{Sn.Session.Trace.halt{asked, out}} : Maybe<&2, Sn.Session.Trace>}>
    case Oc.Outcome.yield{_} _ _: Empty
    case Oc.Outcome.unsupported{} _ _: Empty
    case Oc.Outcome.not_done{} _ _: {due == False{} : Bool}
    case _ _ _: Unit

# How much a step may take and give. due: with fuel steps for each command row of at most long bytes, no step may come short, each one publishes at most most bytes, and main must come to its end
type Due is Data:
  Due{due: Bool, fuel: Nat, long: Nat, most: Nat}

def Due.is_met(d: Due, f: Nat, n: Nat) -> Type:
  match d:
    case Due{True{}, fuel, long, _}: {Nat.is_le(fuel, f) && Nat.is_le(n, long) == True{} : Bool}
    case Due{False{}, _, _, _}: Unit

def Due.is_due(d: Due) -> Bool:
  match d:
    case Due{due, _, _, _}: due

def Due.is_kept(d: Due, n: Nat) -> Bool:
  match d:
    case Due{due, _, _, most}: Bool.not(due) || Nat.is_le(n, most)

def Entries.size(es: List<&2, Entry>) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{Entry.block{Spot{_, n}, _, _}, rest}: Nat.add(n, Entries.size(rest))
    case Con{Entry.retire{_}, rest}: Entries.size(rest)

# the bytes that the others get by this message
def Last.size(l: Last) -> Nat:
  match l:
    case Last.ask{Spot{_, n}}: n
    case _: 0n

def Tell.size(w: Tell) -> Nat:
  match w:
    case Tell{es, _, last}: Nat.add(Last.size(last), Entries.size(es))

# None: a write that is forbidden
def Pulse.is_right(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Maybe<&2, H.Pulse<X>>,
  +r: Run, +main: Bool, +due: Due, +ns: B.Names, +t: Talk, next: X -> Talk -> Type) -> Type:
  match m:
    case None{}: Empty
    case Some{H.Pulse.end{_, o}}: End.is_right(o, r, main, Due.is_due(due), t)
    case Some{H.Pulse.reply{+x, +bs}}: Sigma<Tell, w => {bs == Tell.bytes(w) : T.Bytes()} &
      {Due.is_kept(due, Nat.add(size(bs), Tell.size(w))) == True{} : Bool} & Tell.is_right(~X, ~read, w, r, main, ns, x, t, next(x))>

# The memory that a role lends
# ----------------------------
#
# A role says how far others can read what it publishes (gives), and how it can read what others publish (takes). With Never each one gets
# a copy, so nothing is protected. A role that gives more must keep all that it published. A command that gives such memory back to it comes with the first such role.

def Lent.by(gives: R.Reach, lent: List<&2, Spot>) -> List<&2, Spot>:
  match gives:
    case R.Reach.never{}: Nil{}
    case _: lent

def Lent.apart(xs: List<&2, Spot>, +a: Nat, +n: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{Spot{+b, +m}, rest}: (Nat.is_le(Nat.add(a, n), b) || Nat.is_le(Nat.add(b, m), a)) && Lent.apart(rest, a, n)

# what the host protects from this step is only what the role lent
def Live.is_fair(+live: H.Live, +lent: List<&2, Spot>) -> Type:
  @+a: Nat -> @+n: Nat -> {Lent.apart(lent, a, n) == True{} : Bool} -> {H.Live.safe(live, a, n) == True{} : Bool}

def Mapped.is_fair(takes: R.Reach, mapped: Bool) -> Type:
  match takes:
    case R.Reach.never{}: {mapped == False{} : Bool}
    case _: Unit

def Talk.lent(t: Talk) -> List<&2, Spot>:
  match t:
    case Talk{_, _, lent, _, _, _, _, _}: lent

# main has no more to do: the user gives no response
def Talk.is_over(t: Talk) -> Bool:
  match t:
    case Talk{_, _, _, Wait.response{}, _, _, Nil{}, _}: True{}
    case _: False{}

# the role x is right for n steps more, whatever right commands come
def Role.goes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>,
  ~gives: R.Reach, ~takes: R.Reach, n: Nat, +r: Run, +main: Bool, +due: Due, +ns: B.Names, +x: X, +t: Talk) -> Type:
  match n:
    case 0n: {Bool.not(main) || Bool.not(Due.is_due(due)) || Talk.is_over(t) == True{} : Bool}
    case 1n+(+m):
      @+f: Nat -> @+live: H.Live -> @+mapped: Bool -> @+ss: List<&2, Say<T.Bytes()>> -> @+u: Talk -> @+cs: List<&2, Claim> ->
      {Says.hear(ss, main, ns, t) == Some{Heard{u, cs}} : Maybe<&2, Heard>} -> Claims.hold(r, cs) ->
      Due.is_met(due, f, size(Says.bytes(ss))) -> Live.is_fair(live, Lent.by(gives, Talk.lent(t))) -> Mapped.is_fair(takes, mapped) ->
      Pulse.is_right(~X, ~read, drive(live)(mapped)(f)(x)(Says.bytes(ss)), r, main, due, ns, u,
        y => v => Role.goes(~X, ~read, ~drive, ~gives, ~takes, m, r, main, due, ns, y, v))

# P3 (main) and P4 (a helper), and with a trace P5: the role w of the program q, which is the one of the book p
def Role.is_right(~D: Data, ~S: Data, ~X: Data, ~size: D -> S, ~start: T.Bytes() -> D -> X, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: R.Reach, ~takes: R.Reach, ~names: Fs.Prog -> B.Names,
  +main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> ->
    (@+n: Nat -> @+d: D ->
      Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Run{q, p, i, rs}, main, Due{False{}, 0n, 0n, 0n}, names(q), start(w)(d), Talk.new(main, rs))) &
    (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: S -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
      Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+d: D -> {Nat.is_le(steps, n) == True{} : Bool} -> {size(d) == m : S} ->
        Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Run{q, p, i, rs}, main, Due{True{}, fuel, long, most}, names(q), start(w)(d), Talk.new(main, rs))>>>)
