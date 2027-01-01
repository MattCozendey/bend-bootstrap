# A command and the talk after it
# ===============================
#
# Written by mktalks4.py.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./tables.bend as Tb
import ./opens.bend as Op
import ./talks.bend as Ta

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Tabs(-u: Ro.Talk, -f: U32 -> Ta.Four) -> Data:
  K.P2(Ev.Every(k => {Ta.talk4(u, k) == f(k) : Ta.Four}), W.Once(u))

# The talks after the commands
# ----------------------------

# an offer has ended. g: the blocks that the talk has then
def ended(u: Ro.Talk, +j: U32, g: Ro.Blocks()) -> Ro.Talk:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Ro.Talk{g, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked}

# nobody needs the call c
def stopped(u: Ro.Talk, +c: U32) -> Ro.Talk:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, c), Ro.Table.del(~Pa.Offer, work, c), rest, asked}

def begun(u: Ro.Talk, +c: U32, g: Ro.Blocks(), o: Pa.Offer) -> Ro.Talk:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Ro.Talk{g, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, o), rest, asked}

def without(u: Ro.Talk, ks: L.Us()) -> Ro.Talk:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Ro.Talk{Ro.Table.cut(~Bo.Item, ks, got), sent, lent, wait, open, work, rest, asked}

# the talk has the blocks g
def with(u: Ro.Talk, g: Ro.Blocks()) -> Ro.Talk:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      Ro.Talk{g, sent, lent, wait, open, work, rest, asked}

# Each command is heard
# ---------------------

def local(u: Ro.Talk, +j: U32, +x: Ro.Open, h: {Ro.Table.get(~Ro.Open, W.open(u), j) == Some{x} : Maybe<&2, Ro.Open>}) -> {Ro.Talk.local(u, j) == Some{Ro.Heard{ended(u, j, Ro.Talk.got(u)), Nil{}}} : Maybe<&2, Ro.Heard>}:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, open, j), Some{x}, h) : {Maybe.map(&2, Ro.Open, Ro.Heard, z => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked}, Nil{}}, _) == Some{Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked}, Nil{}}} : Maybe<&2, Ro.Heard>}
      {==}

def value(u: Ro.Talk, +j: U32, +g: Ro.Blocks(), +i: Maybe<&2, Bo.Item>, +p: Maybe<&2, U32>, +o: Pa.Offer, +y: Fl.Val, h: {Ro.Table.get(~Ro.Open, W.open(u), j) == Some{Ro.Open{p, o}} : Maybe<&2, Ro.Open>}, e: {Ro.Item.value(i) == Some{y} : Maybe<&2, Fl.Val>}) ->
  {Ro.Talk.value(u, j, Some{Ro.Landed{g, i}}) == Some{Ro.Heard{ended(u, j, g), [Ro.Claim.gives{o, y}]}} : Maybe<&2, Ro.Heard>}:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, open, j), Some{Ro.Open{p, o}}, h) : {Maybe.bind(&2, Ro.Open, Ro.Heard, _, z => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{g, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(z), v}]}, Ro.Item.value(i))) ==
        Some{Ro.Heard{Ro.Talk{g, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked}, [Ro.Claim.gives{o, y}]}} : Maybe<&2, Ro.Heard>}
      %Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(i), Some{y}, e) : {Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{g, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked}, [Ro.Claim.gives{o, v}]}, _) == Some{Ro.Heard{Ro.Talk{g, sent, lent, wait, Ro.Table.del(~Ro.Open, open, j), work, rest, asked}, [Ro.Claim.gives{o, y}]}} : Maybe<&2, Ro.Heard>}
      {==}

def cancel(u: Ro.Talk, +c: U32, +o: Pa.Offer, h: {Ro.Table.get(~Pa.Offer, W.work(u), c) == Some{o} : Maybe<&2, Pa.Offer>}) -> {Ro.Talk.cancel(u, c) == Some{Ro.Heard{stopped(u, c), Nil{}}} : Maybe<&2, Ro.Heard>}:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Table.get(~Pa.Offer, work, c), Some{o}, h) : {Bool.pick(Maybe<&2, Ro.Heard>, Maybe.is_some(&2, Pa.Offer, _), Some{Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, c), Ro.Table.del(~Pa.Offer, work, c), rest, asked}, Nil{}}}, None{}) == Some{Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, c), Ro.Table.del(~Pa.Offer, work, c), rest, asked}, Nil{}}} : Maybe<&2, Ro.Heard>}
      {==}

def submit(u: Ro.Talk, +c: U32, +g: Ro.Blocks(), +i: Maybe<&2, Bo.Item>, +o: Pa.Offer, h: {Ro.Table.get(~Pa.Offer, W.work(u), c) == None{} : Maybe<&2, Pa.Offer>}, e: {Ro.Item.offer(i) == Some{o} : Maybe<&2, Pa.Offer>}) -> {Ro.Talk.submit(u, c, Some{Ro.Landed{g, i}}) == Some{Ro.Heard{begun(u, c, g, o), [Ro.Claim.real{o}]}} : Maybe<&2, Ro.Heard>}:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Table.get(~Pa.Offer, work, c), None{}, h) : {Maybe.map(&2, Pa.Offer, Ro.Heard, (+z) => Ro.Heard{Ro.Talk{g, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, z), rest, asked}, [Ro.Claim.real{z}]}, Ro.Work.new(_, i)) == Some{Ro.Heard{Ro.Talk{g, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, o), rest, asked}, [Ro.Claim.real{o}]}} : Maybe<&2, Ro.Heard>}
      %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(i), Some{o}, e) : {Maybe.map(&2, Pa.Offer, Ro.Heard, (+z) => Ro.Heard{Ro.Talk{g, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, z), rest, asked}, [Ro.Claim.real{z}]}, _) == Some{Ro.Heard{Ro.Talk{g, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, c, o), rest, asked}, [Ro.Claim.real{o}]}} : Maybe<&2, Ro.Heard>}
      {==}

# The tables after each one
# -------------------------
