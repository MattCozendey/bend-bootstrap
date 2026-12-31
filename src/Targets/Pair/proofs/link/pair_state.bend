# The state of a pair
# ===================
#
# The words of the law of the step (pair_law.bend). Here: what the link, its heap and the three talks say of each other, without the machines of the roles.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./line.bend as Ln
import ./supply.bend as Su
import ./says_law.bend as Sl
import ./sizes.bend as Sz
import ./dues.bend as Du

# What the pair owes
# ------------------

# all: the due of the pair, one, two: those of its roles. cap: about the most bytes that the pair says at once
type Dues is Data:
  Dues{all: Ro.Due, one: Ro.Due, two: Ro.Due, cap: Nat}

def Dues.all(d: Dues) -> Ro.Due:
  match d:
    case Dues{x, _, _, _}:
      x

def Dues.one(d: Dues) -> Ro.Due:
  match d:
    case Dues{_, x, _, _}:
      x

def Dues.two(d: Dues) -> Ro.Due:
  match d:
    case Dues{_, _, x, _}:
      x

def Dues.cap(d: Dues) -> Nat:
  match d:
    case Dues{_, _, _, x}:
      x

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# a row of n bytes is one that the due counts on
def Fits(d: Ro.Due, -n: Nat) -> Data:
  match d:
    case Ro.Due{True{}, _, long, _}:
      Le(n, long)
    case Ro.Due{False{}, _, _, _}:
      Unit

# Due.is_met of role.bend, as a value that can be used again
def Met(d: Ro.Due, -f: Nat, -n: Nat) -> Data:
  match d:
    case Ro.Due{True{}, fuel, long, _}:
      {Nat.is_le(fuel, f) && Nat.is_le(n, long) == True{} : Bool}
    case Ro.Due{False{}, _, _, _}:
      Unit

# a role is due when the pair is. Then it has enough fuel, and its rows can be as long as the pair makes them
def Covers.role(all: Ro.Due, d: Ro.Due, +cap: Nat) -> Data:
  match all d:
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _}:
      Unit
    case Ro.Due{True{}, f, long, _} Ro.Due{True{}, g, most, _}:
      K.P2(Le(g, f), Le(Du.Long(cap, long), most))
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _}:
      Empty
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _}:
      Empty

# a message of the pair is not longer than its due allows
def Covers.said(all: Ro.Due, one: Ro.Due, +cap: Nat) -> Data:
  match all one:
    case Ro.Due{True{}, _, _, most} Ro.Due{True{}, _, _, n}:
      Le(Du.Said(cap, n), most)
    case _ _:
      Unit

def Covers(d: Dues) -> Data:
  match d:
    case Dues{+all, +one, +two, +cap}:
      K.P2(Covers.role(all, one, cap), K.P2(Covers.role(all, two, cap), Covers.said(all, one, cap)))

# the word of the user came in a row that the pair counts on, and what waits to be said was in one message of role one
def Small.of(all: Ro.Due, one: Ro.Due, -cap: Nat, +l: L.Link) -> Data:
  match all one:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, _, +most}:
      K.P2({L.Link.cap(l) == cap : Nat}, K.P2(Le(Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))), long), K.P2(Le(Sz.Ask.size(L.Link.ask(l)), most), Le(Sz.named(l), most))))
    case _ _:
      Unit

def Small(d: Dues, +l: L.Link) -> Data:
  match d:
    case Dues{+all, +one, _, +cap}:
      Small.of(all, one, cap, l)

# Small, and the size that is written with the word of the user is not less than its bytes
def Sized(d: Dues, -h: Sz.Heap(), +l: L.Link) -> Data:
  K.P2(Small(d, l), Sz.Word.fits(h, L.Side.user(L.Link.side(l, L.Who.one{}))))

# The link and the talks
# ----------------------
#
# f: l0 is the link, t the talk of the outside, names and b the heap, main whether the pair is main, and the rest are ghosts. a, b: the talks of the roles

# a role that lives waits as its talk says, or runs
def Seat(+l: L.Link, -d: I.Items(), +w: L.Who, -u: Ro.Talk) -> Data:
  W.Unless(I.s.dead(l, w), K.P2(Ta.Talks(l, d, w, u), {I.is.waiting(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l) == True{} : Bool}))

# all the time. A pair whose main is gone ends, so it is not dead here
def Holds(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & K.P2(Sl.Stands(f), K.P2({R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, K.P2(Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{})),
    K.P2(Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b)))))

# Between two steps
# -----------------

# the word of the user went on to role one, and the last request was said
def Start(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Holds(f, a, b) & K.P2({L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f)))

# In a step
# ---------

# the program asks q after the requests as
def Gives(r: Ro.Run, +as: List<&2, T.Bytes()>, q: T.Bytes(), ns: List<&2, Nat>) -> Data:
  match r:
    case Ro.Run{_, p, i, rs}:
      {Sn.Session.gives(p, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), as)), ns) == Some{Sn.Session.Trace.yield{List.append(&2, T.Bytes(), as, [q])}} : Maybe<&2, Sn.Session.Trace>}

# role one asked, and the outside does not know it yet: the talk a has one request more
def Asks(+f: R.Fix, +a: Ro.Talk, n: U32, size: Nat) -> Type:
  Sigma<T.Bytes(), q => Sigma<List<&2, Nat>, ns => K.P2({R.Fix.main(f) == True{} : Bool}, K.P2({Ro.Bytes.exact(Ne.Heap.get(~T.Bytes(), Sl.heap(f), n), size) == Some{q} : Maybe<&2, T.Bytes()>},
    K.P2(Gives(R.Fix.r(f), W.asked(R.Fix.t(f)), q, ns), K.P2({W.asked(a) == List.append(&2, T.Bytes(), W.asked(R.Fix.t(f)), [q]) : List<&2, T.Bytes()>}, K.P2({W.rest(a) == W.rest(R.Fix.t(f)) : List<&2, T.Bytes()>},
      K.P2({W.wait(a) == Ro.Wait.response{} : Ro.Wait}, K.P2({L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.one{})) == L.Wait.user{} : L.Wait}, K.P2({I.s.runs(R.Fix.l0(f), L.Who.one{}) == False{} : Bool}, {I.s.word(R.Fix.l0(f), L.Who.one{}) == False{} : Bool}))))))))>>

def Owes(+f: R.Fix, +a: Ro.Talk, ask: Maybe<&2, L.Body>) -> Type:
  match ask:
    case None{}:
      W.Asked(R.Fix.l0(f), a, R.Fix.t(f))
    case Some{L.Body{n, size}}:
      Asks(f, a, n, size)

# the outside waits for nothing, and role one can have a word to hear
def Mid(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Holds(f, a, b) & K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, K.P2({I.asked(R.Fix.l0(f)) == Nil{} : L.Us()}, Ln.Speaks(Sl.first(f, a), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{}))))) & Owes(f, a, L.Link.ask(R.Fix.l0(f)))
