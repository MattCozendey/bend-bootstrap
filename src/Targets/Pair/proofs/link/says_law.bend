# What the outside said
# =====================
#
# The words of the law of says.bend: the pair takes in a row of the outside, and all that the link says stays right. The row brings new bodies, so the ghosts of the link grow with it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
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

def Row() -> Data:
  List<&2, Ro.Say<T.Bytes()>>

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

# The state of the link
# ---------------------
#
# f: l0 is the link, w the outside, t its talk, main whether the pair is main. d, g, h, a: the ghosts. names, b: the heap

def size(m: Maybe<&2, T.Bytes()>) -> Maybe<&2, Nat>:
  match m:
    case Some{bs}:
      Some{Ro.size(bs)}
    case None{}:
      None{}

# h has the size of each body of the heap, and a free number has no body
def Heaped(+f: R.Fix) -> Data:
  K.P2(Su.Free(~T.Bytes(), R.Fix.names(f), R.Fix.b(f)), Ev.Every(n => {Tr.Tree.get(~Nat, R.Fix.h(f), n) == size(Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n)) : Maybe<&2, Nat>}))

# the talk of the outside says what the link says of it
def Talks(-l: L.Link, -d: I.Items(), -u: Ro.Talk) -> Data:
  K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.out4(d, l, k) : Ta.Four}), W.Once(u))

def Stands(+f: R.Fix) -> Data:
  K.P2(St.Fine(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n), K.P2(Bl.Blocks(R.Fix.l0(f), R.mean(f)), K.P2(Heaped(f), K.P2(Talks(R.Fix.l0(f), R.Fix.d(f), R.Fix.t(f)), R.Awake(R.Fix.l0(f), L.Who.out{})))))

# What the roles see
# ------------------

# all but the word of the user, the blocks that a side may give up, and the queues
def plain(s: Tc.CalmSide) -> Tc.CalmSide:
  match s:
    case Tc.CalmSide{view, keys, wait, awaits, _, _, runs, is_dead}:
      Tc.CalmSide{view, keys, wait, awaits, Nil{}, None{}, runs, is_dead}

type Roles is Data:
  Roles{main: Bool, cap: Nat, slots: U32, one: Tc.CalmSide, two: Tc.CalmSide, ask: Maybe<&2, L.Body>}

def roles(+l: L.Link) -> Roles:
  Roles{L.Link.main(l), L.Link.cap(l), L.Link.slots(l), plain(Tc.calm.side(L.Link.side(l, L.Who.one{}))), plain(Tc.calm.side(L.Link.side(l, L.Who.two{}))), L.Link.ask(l)}

def Same.at(-d: I.Items(), -l: L.Link, -e: I.Items(), -m: L.Link, -w: L.Who, +k: U32) -> Data:
  {Ta.role4(e, m, w, k) == Ta.role4(d, l, w, k) : Ta.Four}

# an open call that is not of the outside was open
def Older.at(-l: L.Link, +m: L.Link, +k: U32) -> Data:
  W.Unless(I.c.from(m, k, L.Who.out{}), Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)))

# from l with the items d to m with the items e
def Beside(-d: I.Items(), -l: L.Link, -e: I.Items(), -m: L.Link) -> Data:
  K.P2({roles(m) == roles(l) : Roles}, K.P2(Ev.Every(k => Same.at(d, l, e, m, L.Who.one{}, k)), K.P2(Ev.Every(k => Same.at(d, l, e, m, L.Who.two{}, k)), Ev.Every(k => Older.at(l, m, k)))))

# The word of the user
# --------------------

# role one, that hears the user
def first(+f: R.Fix, a: Ro.Talk) -> R.Fix:
  R.Fix{R.Fix.r(f), R.Fix.main(f), a, R.Fix.l0(f), L.Who.one{}, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)}

# the talk a of role one waits for the word that the outside heard
def Words(+f: R.Fix, +a: Ro.Talk) -> Data:
  K.P2(W.Asked(R.Fix.l0(f), a, R.Fix.t(f)), Ln.Speaks(first(f, a), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{}))))

# No number is given twice
# ------------------------

def Bodies(ss: List<&2, Ro.Slice<T.Bytes()>>, +names: L.Supply) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{_, rest}:
      K.P2(Su.Fa(L.Supply.is_full(names)), Bodies(rest, L.Supply.take(names)))

def Room.at(s: Ro.Say<T.Bytes()>, +names: L.Supply, +l: L.Link) -> Data:
  match s:
    case Ro.Say.begin{_}:
      Su.Fa(L.Supply.is_full(names))
    case Ro.Say.response{_}:
      Su.Fa(L.Supply.is_full(names))
    case Ro.Say.submit{_, Ro.Handle{_, ss}}:
      K.P2(Bodies(ss, names), Su.Fa(L.Link.is_full(l)))
    case Ro.Say.value{_, Ro.Handle{_, ss}}:
      Bodies(ss, names)
    case _:
      Unit

def named(s: Ro.Say<T.Bytes()>, h: Heap()) -> Ne.Says<T.Bytes()>:
  Ne.Say.name(~T.Bytes(), ~Ro.size, s, Ne.Says{h, Nil{}})

def heap.of(x: Ne.Says<T.Bytes()>) -> Heap():
  match x:
    case Ne.Says{h, _}:
      h

def said(x: Ne.Says<T.Bytes()>, l: L.Link) -> L.Link:
  match x:
    case Ne.Says{_, ss}:
      L.Link.says(ss, l)

def names.of(h: Heap()) -> L.Supply:
  match h:
    case Ne.Heap{names, _}:
      names

# at each point of the row there is a free number for the next body, and for the next call
def Room(ss: Row(), +h: Heap(), +l: L.Link) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+s, rest}:
      K.P2(Room.at(s, names.of(h), l), Room(rest, heap.of(named(s, h)), said(named(s, h), l)))

# The law
# -------

def after(+f: R.Fix, u: Ro.Talk, l: L.Link, d: I.Items(), h: I.Ranks(), o: I.Ranks(), hp: Heap()) -> R.Fix:
  match hp:
    case Ne.Heap{names, b}:
      R.Fix{R.Fix.r(f), R.Fix.main(f), u, l, L.Who.out{}, d, R.Fix.g(f), h, o, R.Fix.ns(f), names, b}

def Took.at(+f: R.Fix, +a: Ro.Talk, +l: L.Link, +y: R.Fix) -> Type:
  Tk.Tokens(R.Fix.r(f), R.Fix.l0(y), R.Fix.d(y)) & K.P2(Stands(y), K.P2(Beside(R.Fix.d(f), l, R.Fix.d(y), R.Fix.l0(y)), Words(y, a)))

# the pair heard the row, that is named now, and u is the talk after it
def Took(+f: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +l: L.Link, x: Ne.Says<T.Bytes()>) -> Type:
  match x:
    case Ne.Says{+hp, +ss}:
      Sigma<I.Items(), d => Sigma<I.Ranks(), h => Sigma<I.Ranks(), o => Took.at(f, a, l, after(f, u, L.Link.says(ss, l), d, h, o, hp))>>>

def heap(+f: R.Fix) -> Heap():
  Ne.Heap{R.Fix.names(f), R.Fix.b(f)}

# LAW, proven in says.bend: when the outside says a right row and its claims hold, the link after it is right for the talk after it, and the roles see nothing of it
def Law(-u: Unit) -> Type:
  @+f: R.Fix -> @+a: Ro.Talk -> @+ss: Row() -> @+places: List<&2, L.Who> -> @+u: Ro.Talk -> @+cs: Ln.Claims() ->
    {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool} -> Stands(f) -> W.Waiting(R.Fix.l0(f), L.Who.one{}, a) -> Words(f, a) -> {L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>} ->
    Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{})) -> Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) ->
    {Ro.Says.hear(ss, R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f)) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(R.Fix.r(f), cs) ->
    Room(ss, heap(f), L.Link.next(R.Fix.l0(f), places)) -> Took(f, a, u, L.Link.next(R.Fix.l0(f), places), Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{heap(f), Nil{}}))
