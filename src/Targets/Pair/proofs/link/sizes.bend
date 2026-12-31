# How many bytes a row and a message have
# =======================================
#
# Statements, for P5 of a pair (Due in role.bend). cap alone is no bound: when the room of a row is used up, a command still goes in whose blocks
# are all there. So each call counts too, once for each thing that can still be said of it. sizes_row.bend and sizes_out.bend have the proofs.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

# What can still be said of a call
# --------------------------------
#
# That it is new, that nobody needs it, and its answer

def Runs.turns(r: L.Runs) -> Nat:
  match r:
    case L.Runs.none{}:
      0n
    case L.Runs.stop{_}:
      1n
    case L.Runs.at{_}:
      2n
    case L.Runs.new{_}:
      3n

def Call.turns(n: U32, +x: L.Call) -> Nat:
  Nat.add(I.one_if(L.Call.is_open(x)), Runs.turns(L.Call.runs(x)))

def turns(l: L.Link) -> Nat:
  I.sum(~L.Call, ~Call.turns, L.Link.calls(l), 0)

# LAW: the free numbers bound it, so it is never more than 4 times 2^32
def Few(+l: L.Link) -> Type:
  W.Counts(l) -> Le(turns(l), Nat.mul(4n, U32.to_nat(L.Supply.top(L.Link.names(l)))))

# The bytes that are there
# ------------------------
#
# A body has at most the bytes that the link counts for it. This is the part of the state of a pair that the two laws need

def Body.fits(-h: Heap(), b: L.Body) -> Data:
  match b:
    case L.Body{+n, +size}:
      Le(Ro.size(Ne.Body.of(~T.Bytes(), ~Nil{}, h, L.Body{n, size})), size)

def Shape.fits(-h: Heap(), +n: U32, x: Maybe<&2, L.Shape>) -> Data:
  match x:
    case Some{y}:
      Body.fits(h, L.Body{n, W.Shape.size(y)})
    case None{}:
      Unit

def Shapes.fit(-h: Heap(), -l: L.Link) -> Data:
  Ev.Every(n => Shape.fits(h, n, I.shape(l, n)))

# the word of the user has exactly the bytes that the link counts for it
def Body.exact(-h: Heap(), b: L.Body) -> Data:
  match b:
    case L.Body{+n, +size}:
      {Ro.size(Ne.Body.of(~T.Bytes(), ~Nil{}, h, L.Body{n, size})) == size : Nat}

def exact.fits(+h: Heap(), b: L.Body, e: Body.exact(h, b)) -> Body.fits(h, b):
  match b e:
    case L.Body{+n, +size} +e1:
      %e1 : Le(Ro.size(Ne.Body.of(~T.Bytes(), ~Nil{}, h, L.Body{n, size})), _)
      K.le.refl(Ro.size(Ne.Body.of(~T.Bytes(), ~Nil{}, h, L.Body{n, size})))

def Word.fits(-h: Heap(), x: Maybe<&2, Ro.Say<L.Body>>) -> Data:
  match x:
    case Some{Ro.Say.begin{b}}:
      Body.exact(h, b)
    case Some{Ro.Say.response{b}}:
      Body.exact(h, b)
    case _:
      {x == None{} : Maybe<&2, Ro.Say<L.Body>>}

# The bounds
# ----------

def Body.size(b: L.Body) -> Nat:
  match b:
    case L.Body{_, n}:
      n

def Word.size(x: Maybe<&2, Ro.Say<L.Body>>) -> Nat:
  match x:
    case Some{Ro.Say.begin{b}}:
      Body.size(b)
    case Some{Ro.Say.response{b}}:
      Body.size(b)
    case _:
      0n

# word: the bytes of the word of the user in it. n: the turns
def Row.most(+cap: Nat, +word: Nat, +n: Nat) -> Nat:
  Nat.add(5n, Nat.add(Nat.mul(2n, word), Nat.add(Nat.mul(4n, cap), Nat.mul(12n, n))))

# ask: the bytes of the request. named: how many offers main waits for by their names
def Message.most(+cap: Nat, +ask: Nat, +named: Nat, +n: Nat) -> Nat:
  Nat.add(12n, Nat.add(Nat.mul(2n, ask), Nat.add(Nat.mul(12n, named), Nat.add(Nat.mul(6n, cap), Nat.mul(32n, n)))))

def Row.fits(-h: Heap(), row: Maybe<&2, List<&2, Ro.Say<L.Body>>>, -most: Nat) -> Data:
  match row:
    case Some{ss}:
      Le(Ro.size(Ro.Says.bytes(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h))), most)
    case None{}:
      Unit

def Launch.row(x: L.Launch) -> Maybe<&2, List<&2, Ro.Say<L.Body>>>:
  match x:
    case L.Launch{_, row}:
      row

# LAW: the row that a role gets
def Row.law(+l: L.Link, +w: L.Who, +h: Heap()) -> Type:
  Shapes.fit(h, l) -> Word.fits(h, L.Side.user(L.Link.side(l, w))) ->
    Row.fits(h, Launch.row(L.Link.launch(l, w)), Row.most(L.Link.cap(l), Word.size(L.Side.user(L.Link.side(l, w))), turns(l)))

def Out.bytes(x: L.Out) -> Nat:
  match x:
    case L.Out{_, +w}:
      Nat.add(Ro.size(Ro.Tell.bytes(w)), Ro.Tell.size(w))

def Ask.size(x: Maybe<&2, L.Body>) -> Nat:
  match x:
    case Some{b}:
      Body.size(b)
    case None{}:
      0n

def named(l: L.Link) -> Nat:
  List.length(&2, U32, I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.one{}))))

# LAW: the message that the outside gets. It holds for each link
def Message.law(+l: L.Link, +is_last: Bool) -> Type:
  Le(Out.bytes(L.Link.out_of(l, is_last)), Message.most(L.Link.cap(l), Ask.size(L.Link.ask(l)), named(l), turns(l)))
