# What a role said
# ================
#
# The words of the law of told.bend: the pair takes in the message of a role that ran, and all that the link says stays right. The message brings new bodies, so the ghosts of the link grow with it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Session/impl.bend as Sn
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./traces.bend as Tc
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./line.bend as Ln
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./notes.bend as Nn

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

def Body() -> Data:
  Maybe<&2, T.Bytes()>

# The message
# -----------
#
# A law about each memory of a role would be a template. So here an entry has its bytes with it, and a request too

# bs: what stands at the place of the entry. None: nothing, or no block
type Piece is Data:
  Piece{e: Ro.Entry, bs: Body()}

type Message is Data:
  Message{ps: List<&2, Piece>, ns: Nn.Notes(), last: Ro.Last, q: Body()}

def bytes(m: Body()) -> T.Bytes():
  Maybe.default(&2, T.Bytes(), m, Nil{})

# Ro.Entries.read for these bytes
def reads(ps: List<&2, Piece>, +ns: Bo.Names, s: Maybe<&2, Ro.Sent>) -> Maybe<&2, Ro.Sent>:
  match ps s:
    case Nil{} now:
      now
    case Con{Piece{Ro.Entry.block{Ro.Spot{+a, +n}, k, kids}, bs}, rest} Some{Ro.Sent{sent, lent}}:
      reads(rest, ns, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(bs, n))))
    case Con{Piece{Ro.Entry.retire{k}, _}, rest} Some{Ro.Sent{sent, lent}}:
      reads(rest, ns, Some{Ro.Sent{Ro.Table.del(~Bo.Item, sent, k), lent}})
    case Con{_, _} None{}:
      None{}

# Ro.Last.is_right for these bytes
def Ends(x: Ro.Last, +r: Ro.Run, main: Bool, q: Body(), t: Ro.Talk, next: Nn.Talks()) -> Type:
  match x:
    case Ro.Last.go{}:
      next(t)
    case Ro.Last.ask{Ro.Spot{_, +n}}:
      Ro.Told.ask(r, main, t, Ro.Bytes.exact(q, n), next)
    case Ro.Last.wait{ts}:
      Ro.Told.wait(ts, t, next)

# Ro.Tell.is_right for these bytes
def Right(m: Message, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, next: Nn.Talks()) -> Type:
  match m:
    case Message{ps, notes, last, q}:
      Sigma<Ro.Sent, s => {reads(ps, ns, Some{Ro.Talk.sent(t)}) == Some{s} : Maybe<&2, Ro.Sent>} & Ro.Sent.next(t, s, u => Ro.Notes.are_right(notes, r, main, u, v => Ends(last, r, main, q, v, next)))>

# What the pair does with it
# --------------------------

# Ne.Parts.name for these bytes
def parts(ps: List<&2, Piece>, x: Ne.Parts<T.Bytes()>) -> Ne.Parts<T.Bytes()>:
  match ps x:
    case Nil{} Ne.Parts{h, rev}:
      Ne.Parts{h, List.reverse(&2, L.Part, rev)}
    case Con{Piece{Ro.Entry.retire{k}, _}, rest} Ne.Parts{h, rev}:
      parts(rest, Ne.Parts{h, Con{L.Part.retire{k}, rev}})
    case Con{Piece{Ro.Entry.block{Ro.Spot{_, +n}, k, kids}, bs}, rest} Ne.Parts{h, rev}:
      parts(rest, Ne.Parts.block(T.Bytes(), Ne.Heap.add(~T.Bytes(), h, bytes(bs)), k, kids, n, rev))

# Ne.Last.name for these bytes
def request(x: Ro.Last, q: Body(), h: Heap()) -> Ne.Asked<T.Bytes()>:
  match x:
    case Ro.Last.ask{Ro.Spot{_, +n}}:
      Ne.Asked.of(T.Bytes(), Ne.Heap.add(~T.Bytes(), h, bytes(q)), n)
    case Ro.Last.go{}:
      Ne.Asked{h, None{}}
    case Ro.Last.wait{_}:
      Ne.Asked{h, None{}}

type Now is Data:
  Now{l: L.Link, h: Heap()}

def now.parts(x: Ne.Parts<T.Bytes()>, +l: L.Link, +w: L.Who, ns: Nn.Notes(), last: Ro.Last, q: Maybe<&2, L.Body>) -> Now:
  match x:
    case Ne.Parts{h, ps}:
      Now{L.Link.told(L.Link.taken(l, w), w, ps, ns, last, q), h}

def now.asked(x: Ne.Asked<T.Bytes()>, ps: List<&2, Piece>, +l: L.Link, +w: L.Who, ns: Nn.Notes(), last: Ro.Last) -> Now:
  match x:
    case Ne.Asked{h, q}:
      now.parts(parts(ps, Ne.Parts{h, Nil{}}), l, w, ns, last, q)

# Ne.Both.told, for the link and the heap: the step of w is taken in, and all that w said
def now(m: Message, +l: L.Link, +w: L.Who, h: Heap()) -> Now:
  match m:
    case Message{ps, ns, +last, q}:
      now.asked(request(last, q, h), ps, l, w, ns, last)

# The state before it
# -------------------

# h has the size of each body of the heap, and a free number has no body
def Heaped(+f: R.Fix) -> Data:
  K.P2(Su.Free(~T.Bytes(), R.Fix.names(f), R.Fix.b(f)), Ev.Every(n => {Tr.Tree.get(~Nat, R.Fix.h(f), n) == Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n)) : Maybe<&2, Nat>}))

# f: l0 is the link, w the role, t its talk, main whether w is main. d, g, h, a: the ghosts. names, b: the heap
def Stands(+f: R.Fix) -> Data:
  K.P2(St.Fine(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n), K.P2(Bl.Blocks(R.Fix.l0(f), R.mean(f)), K.P2(Heaped(f), Ta.Talks(R.Fix.l0(f), R.Fix.d(f), R.Fix.w(f), R.Fix.t(f)))))

# w lives, and it has no word of the user left. Only main waited for the user before that. The outside never ends
def Ran(+f: R.Fix) -> Data:
  K.P2({L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, K.P2(So(Bool.not(I.s.dead(R.Fix.l0(f), R.Fix.w(f)))), K.P2(So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), K.P2(So(Tt.so(I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)), R.Fix.main(f))), K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, So(Bool.not(I.s.dead(R.Fix.l0(f), L.Who.out{}))))))))

# no request waits when there comes one
def Quiet(m: Message, -l: L.Link) -> Data:
  match m:
    case Message{_, _, Ro.Last.ask{_}, _}:
      {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}
    case Message{_, _, _, _}:
      Unit

# a pair that has no number left ends
def Room(x: Now) -> Data:
  match x:
    case Now{l, h}:
      K.P2(Su.Fa(L.Link.is_full(l)), Su.Fa(Ne.Heap.is_full(T.Bytes(), h)))

# What the others see
# -------------------

# all of a side but the blocks that it may give up, and the queues
def seen(v: L.Who, w: L.Who, s: L.Side) -> Tc.CalmSide:
  Bool.pick(Tc.CalmSide, L.Who.is_same(v, w), R.nothing(), R.less(Tc.calm.side(s)))

type Aside is Data:
  Aside{main: Bool, cap: Nat, slots: U32, one: Tc.CalmSide, two: Tc.CalmSide, out: Tc.CalmSide, asked: L.Us(), gone: L.Us()}

def aside(l: L.Link, +w: L.Who) -> Aside:
  match l:
    case L.Link{main, cap, slots, _, _, _, one, two, out, _, _, asked, _, gone}:
      Aside{main, cap, slots, seen(L.Who.one{}, w, one), seen(L.Who.two{}, w, two), seen(L.Who.out{}, w, out), asked, gone}

def Same.at(-d: I.Items(), -l: L.Link, -e: I.Items(), -m: L.Link, -v: L.Who, +k: U32) -> Data:
  {Ta.side4(e, m, v, k) == Ta.side4(d, l, v, k) : Ta.Four}

# an open call that is not of w was open
def Older.at(-l: L.Link, +m: L.Link, +w: L.Who, +k: U32) -> Data:
  W.Unless(I.c.from(m, k, w), Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)))

# the talks of the others stay, and each body has the bytes that it had
def Beside.of(+w: L.Who, -d: I.Items(), +l: L.Link, -b: L.Dict(T.Bytes()), -e: I.Items(), +m: L.Link, -c: L.Dict(T.Bytes())) -> Data:
  K.P2({aside(m, w) == aside(l, w) : Aside}, K.P2(W.Sides(v => W.Unless(L.Who.is_same(w, v), Ev.Every(k => Same.at(d, l, e, m, v, k)))),
    K.P2(Ev.Every(k => Older.at(l, m, w, k)), Ev.Every(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~T.Bytes(), c, n))))))

# from the state f to y
def Beside(+f: R.Fix, +y: R.Fix) -> Data:
  Beside.of(R.Fix.w(f), R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y))

# The last word
# -------------

# q is the next request that the program gives after the requests as
def Gives(r: Ro.Run, +as: List<&2, T.Bytes()>, q: T.Bytes(), ns: List<&2, Nat>) -> Data:
  match r:
    case Ro.Run{_, p, i, rs}:
      {Sn.Session.gives(p, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), as)), ns) == Some{Sn.Session.Trace.yield{List.append(&2, T.Bytes(), as, [q])}} : Maybe<&2, Sn.Session.Trace>}

# the link has the request q of main, to be said
def Asks.at(+f: R.Fix, +y: R.Fix, +n: U32, +size: Nat, +q: T.Bytes(), +ns: List<&2, Nat>) -> Data:
  K.P2({L.Link.ask(R.Fix.l0(y)) == Some{L.Body{n, size}} : Maybe<&2, L.Body>}, K.P2({Ro.Bytes.exact(Tr.Tree.get(~T.Bytes(), R.Fix.b(y), n), size) == Some{q} : Body()},
    K.P2(Gives(R.Fix.r(f), W.asked(R.Fix.t(f)), q, ns), K.P2({W.asked(R.Fix.t(y)) == List.append(&2, T.Bytes(), W.asked(R.Fix.t(f)), [q]) : List<&2, T.Bytes()>}, K.P2(So(R.Fix.main(f)), {W.wait(R.Fix.t(y)) == Ro.Wait.response{} : Ro.Wait})))))

def Closed(x: Ro.Last, +f: R.Fix, +y: R.Fix) -> Type:
  match x:
    case Ro.Last.ask{_}:
      Sigma<U32, n => Sigma<Nat, size => Sigma<T.Bytes(), q => Sigma<List<&2, Nat>, ns => Asks.at(f, y, n, size, q, ns)>>>>
    case _:
      K.P2({L.Link.ask(R.Fix.l0(y)) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>}, K.P2({W.asked(R.Fix.t(y)) == W.asked(R.Fix.t(f)) : List<&2, T.Bytes()>}, {I.Wait.is_asking(W.wait(R.Fix.t(y))) == False{} : Bool}))

# The law
# -------

def Message.last(m: Message) -> Ro.Last:
  match m:
    case Message{_, _, last, _}:
      last

def heap(+f: R.Fix) -> Heap():
  Ne.Heap{R.Fix.names(f), R.Fix.b(f)}

def after(+f: R.Fix, v: Ro.Talk, l: L.Link, d: I.Items(), h: I.Ranks(), o: I.Ranks(), g: I.Ranks(), hp: Heap()) -> R.Fix:
  match hp:
    case Ne.Heap{names, b}:
      R.Fix{R.Fix.r(f), R.Fix.main(f), v, l, R.Fix.w(f), d, g, h, o, R.Fix.ns(f), names, b}

# Ne.Entries.lend for these pieces
def lends(ps: List<&2, Piece>, xs: List<&2, Ro.Spot>) -> List<&2, Ro.Spot>:
  match ps:
    case Nil{}:
      xs
    case Con{Piece{Ro.Entry.block{at, _, _}, _}, rest}:
      lends(rest, Con{at, xs})
    case Con{Piece{Ro.Entry.retire{_}, _}, rest}:
      lends(rest, xs)

def Message.ps(m: Message) -> List<&2, Piece>:
  match m:
    case Message{ps, _, _, _}:
      ps

# no word of the user is left for w
def Wordless(-l: L.Link, -w: L.Who) -> Data:
  {L.Side.user(L.Link.side(l, w)) == None{} : Maybe<&2, Ro.Say<L.Body>>}

# ps: the blocks, that w lent to the pair
def Told.at(+f: R.Fix, +ps: List<&2, Piece>, +last: Ro.Last, +y: R.Fix, next: Nn.Talks()) -> Type:
  next(R.Fix.t(y)) & {Ro.Talk.lent(R.Fix.t(y)) == lends(ps, Ro.Talk.lent(R.Fix.t(f))) : List<&2, Ro.Spot>} & Tk.Tokens(R.Fix.r(f), R.Fix.l0(y), R.Fix.d(y)) & Closed(last, f, y) & K.P2(Stands(y), K.P2(R.Awake(R.Fix.l0(y), R.Fix.w(f)), K.P2(Ln.Waits(R.Fix.l0(y), R.Fix.w(f), R.Fix.t(y)), K.P2(Beside(f, y), K.P2(Wordless(R.Fix.l0(y), R.Fix.w(f)), {W.rest(R.Fix.t(y)) == W.rest(R.Fix.t(f)) : List<&2, I.Bs()>})))))

# the pair took the message in, and v is the talk after it
def Told(+f: R.Fix, +ps: List<&2, Piece>, +last: Ro.Last, x: Now, next: Nn.Talks()) -> Type:
  match x:
    case Now{+l, +hp}:
      Sigma<Ro.Talk, v => Sigma<I.Items(), d => Sigma<I.Ranks(), h => Sigma<I.Ranks(), o => Sigma<I.Ranks(), g => Told.at(f, ps, last, after(f, v, l, d, h, o, g, hp), next)>>>>>

# LAW, proven in told.bend: when a role that ran says a right message, the link after it is right for the talk after it, and the others see nothing of it
def Law(-u: Unit) -> Type:
  @+f: R.Fix -> @+m: Message -> @-N: Nn.Talks() -> Rc.Mains(f) -> Stands(f) -> Ran(f) -> Quiet(m, R.Fix.l0(f)) -> Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) ->
    Room(now(m, R.Fix.l0(f), R.Fix.w(f), heap(f))) -> Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), N) -> Told(f, Message.ps(m), Message.last(m), now(m, R.Fix.l0(f), R.Fix.w(f), heap(f)), N)
