# The invariant of a pair
# =======================
#
# Inv: the link and the three talks belong together. Each step of the pair keeps it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./keys.bend as Ks
import ./opens.bend as Op
import ./supply.bend as Su

# For all sides and numbers
# -------------------------

# Each of these is a type of its own. A def that opens to a property of something is no such type: our solver opens it
# to P(x) with a P that has no type, and then does not take a proof of it as a value that one can use twice
type Three<-P: L.Who -> Data> is Data:
  Three{one: P(L.Who.one{}), two: P(L.Who.two{}), out: P(L.Who.out{})}

def Sides(-P: L.Who -> Data) -> Data:
  Three<P>

type Holds<-P: I.Spots -> Data> is Data:
  Holds{all: Sides(v => Ev.Every(c => Ev.Every(k => Ev.Every(r => P(I.Spots{v, c, k, r})))))}

def Spots(-P: I.Spots -> Data) -> Data:
  Holds<P>

def Unless(b: Bool, P: Data) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      P

# The state
# ---------

# d: the item of each node. g: how deep each call is. h: how many bytes each body has. a, b: the talks of the roles, after the row of a step that runs. t: that of the outside
type S is Data:
  S{l: L.Link, d: I.Items(), g: I.Ranks(), h: I.Ranks(), a: Ro.Talk, b: Ro.Talk, t: Ro.Talk}

# The tables of the talks
# -----------------------

def open(t: Ro.Talk) -> Ro.Table(Ro.Open):
  match t:
    case Ro.Talk{_, _, _, _, os, _, _, _}:
      os

def work(t: Ro.Talk) -> Ro.Table(Pa.Offer):
  match t:
    case Ro.Talk{_, _, _, _, _, ws, _, _}:
      ws

def sent(t: Ro.Talk) -> Ro.Blocks():
  match t:
    case Ro.Talk{_, bs, _, _, _, _, _, _}:
      bs

def wait(t: Ro.Talk) -> Ro.Wait:
  match t:
    case Ro.Talk{_, _, _, w, _, _, _, _}:
      w

def rest(t: Ro.Talk) -> List<&2, I.Bs()>:
  match t:
    case Ro.Talk{_, _, _, _, _, _, rs, _}:
      rs

def asked(t: Ro.Talk) -> List<&2, I.Bs()>:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, qs}:
      qs

def Table.is(-A: Data, x: Maybe<&2, A>, y: Maybe<&2, A>) -> Data:
  {x == y : Maybe<&2, A>}

# the talk u of the role w, that lives
def Role.at(-l: L.Link, -d: I.Items(), -w: L.Who, -u: Ro.Talk, -k: U32) -> Data:
  K.P2(Table.is(Bo.Item, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), I.role.got(d, l, w, k)), K.P2(Table.is(Bo.Item, Ro.Table.get(~Bo.Item, sent(u), k), I.role.sent(d, l, w, k)),
    K.P2(Table.is(Ro.Open, Ro.Table.get(~Ro.Open, open(u), k), I.role.open(d, l, w, k)), Table.is(Pa.Offer, Ro.Table.get(~Pa.Offer, work(u), k), I.role.work(d, l, w, k)))))

def Out.at(-l: L.Link, -d: I.Items(), -t: Ro.Talk, -k: U32) -> Data:
  K.P2(Table.is(Bo.Item, Ro.Table.get(~Bo.Item, Ro.Talk.got(t), k), I.out.got(d, l, k)), K.P2(Table.is(Bo.Item, Ro.Table.get(~Bo.Item, sent(t), k), I.out.sent(d, l, k)),
    K.P2(Table.is(Ro.Open, Ro.Table.get(~Ro.Open, open(t), k), I.out.open(d, l, k)), Table.is(Pa.Offer, Ro.Table.get(~Pa.Offer, work(t), k), I.out.work(d, l, k)))))

# a key has one row
def Once(-t: Ro.Talk) -> Data:
  K.P2(Op.Once(~Bo.Item, Ro.Talk.got(t)), K.P2(Op.Once(~Bo.Item, sent(t)), K.P2(Op.Once(~Ro.Open, open(t)), Op.Once(~Pa.Offer, work(t)))))

def Role(+l: L.Link, -d: I.Items(), +w: L.Who, -u: Ro.Talk) -> Data:
  Unless(I.s.dead(l, w), K.P2(Ev.Every(k => Role.at(l, d, w, u, k)), Once(u)))

# The trees of the link
# ---------------------

def Fits.call(x: Maybe<&2, L.Call>) -> Data:
  match x:
    case Some{+y}:
      K.P2(Ks.Fit(Unit, L.Call.parts(y)), Ks.Fit(Unit, L.Call.away(y)))
    case None{}:
      Unit

def Fits.side(-s: L.Side) -> Data:
  K.P2(Ks.Fit(Unit, L.Side.work(s)), K.P2(Ks.Fit(U32, L.Side.open(s)), K.P2(Ks.Fit(U32, L.Side.keys(s)), Ks.Fit(U32, L.View.has(L.Side.view(s))))))

# Numbers
# -------

def Shape.size(x: L.Shape) -> Nat:
  match x:
    case L.Shape{_, n, _}:
      n

def Node.is(x: Maybe<&2, L.Shape>, -size: Maybe<&2, Nat>, -uses: Nat) -> Data:
  match x:
    case Some{+y}:
      K.P2({L.Shape.users(y) == uses : Nat}, {size == Some{Shape.size(y)} : Maybe<&2, Nat>})
    case None{}:
      {uses == 0n : Nat}

# the bytes of a node are there. Its count is what uses it, and nothing uses a number that is no node
def Node.at(-l: L.Link, -h: I.Ranks(), +n: U32) -> Data:
  K.P2(Node.is(I.shape(l, n), Tr.Tree.get(~Nat, h, n), I.uses(l, n)), {I.body.uses(l, n) == I.one_if(L.Dict.has(~Nat, h, n)) : Nat})

def one(~A: Data, u: U32, x: A) -> Nat:
  1n

def count(~A: Data, t: L.Dict(A)) -> Nat:
  I.sum(~A, ~one(~A), t, 0)

def call.parts(u: U32, x: L.Call) -> Nat:
  count(~Unit, L.Call.parts(x))

def call.is_part(u: U32, +x: L.Call) -> Nat:
  I.one_if(L.Call.is_open(x) && Maybe.is_some(&2, U32, L.Call.under(x)))

def Names.is(s: L.Supply, -n: Nat) -> Data:
  match s:
    case L.Supply{top, spare}:
      {Nat.add(n, List.length(&2, U32, spare)) == U32.to_nat(top) : Nat}

# how many calls there are, and how many parts of calls
def Counts(-l: L.Link) -> Data:
  K.P2(Names.is(L.Link.names(l), count(~L.Call, L.Link.calls(l))), {Nat.is_le(I.sum(~L.Call, ~call.parts, L.Link.calls(l), 0), I.sum(~L.Call, ~call.is_part, L.Link.calls(l), 0)) == True{} : Bool})

def names(v: L.View) -> L.Supply:
  match v:
    case L.View{_, _, s}:
      s

def Supplies(-l: L.Link) -> Data:
  K.P2(Su.Free(~L.Call, L.Link.names(l), L.Link.calls(l)),
    K.P2(Su.Free(~U32, names(L.Side.view(L.Link.side(l, L.Who.one{}))), L.View.cells(L.Side.view(L.Link.side(l, L.Who.one{})))),
      Su.Free(~U32, names(L.Side.view(L.Link.side(l, L.Who.two{}))), L.View.cells(L.Side.view(L.Link.side(l, L.Who.two{}))))))

# What is waited for
# ------------------

def Waiting(+l: L.Link, +w: L.Who, -u: Ro.Talk) -> Data:
  Unless(I.s.dead(l, w), {I.is.waiting(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), wait(u), open(u), l) == True{} : Bool})

# got: main got the word of the user, that the pair heard, and did not hear it yet. as: the responses to come for it
def Rests(got: Bool, as: List<&2, I.Bs()>, -ts: List<&2, I.Bs()>) -> Data:
  match got as:
    case False{} as:
      {as == ts : List<&2, I.Bs()>}
    case True{} Con{_, as}:
      {as == ts : List<&2, I.Bs()>}
    case True{} Nil{}:
      Empty

def Asked(-l: L.Link, -a: Ro.Talk, -t: Ro.Talk) -> Data:
  K.P2({I.is.asked(l, wait(a), wait(t)) == True{} : Bool}, K.P2({asked(a) == asked(t) : List<&2, I.Bs()>},
    K.P2({L.Link.ask(l) == None{} : Maybe<&2, L.Body>}, Rests(I.s.word(l, L.Who.one{}) && Bool.not(I.Wait.is_begin(wait(a))), rest(a), rest(t)))))

# All of it
# ---------

# what a change of calls must keep
def Core(s: S, -x: I.X) -> Data:
  match s:
    case S{+l, +d, +g, +h, +a, +b, +t}:
      K.P2(Spots(y => I.Local(l, d, g, x, y)), K.P2(K.P2(Role(l, d, L.Who.one{}, a), K.P2(Role(l, d, L.Who.two{}, b), K.P2(Ev.Every(k => Out.at(l, d, t, k)), Once(t)))),
        K.P2(K.P2(Ev.Every(c => Fits.call(I.call(l, c))), Sides(w => Fits.side(L.Link.side(l, w)))), K.P2(Ev.Every(n => Node.at(l, h, n)), K.P2(Counts(l), Supplies(l))))))

def Inv(s: S) -> Data:
  match s:
    case S{+l, +d, +g, +h, +a, +b, +t}:
      K.P2(Core(S{l, d, g, h, a, b, t}, I.X.none()), K.P2(Waiting(l, L.Who.one{}, a), K.P2(Waiting(l, L.Who.two{}, b), Asked(l, a, t))))
