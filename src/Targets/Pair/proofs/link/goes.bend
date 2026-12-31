# Something is always done when it can be
# =======================================
#
# Statements, for P5 of a main pair. A step hears the outside, takes in a step (Link.act), starts role two and then role one, which is main, and says a message.
# So main and the outside never wait for each other:
#   Act.law     a take does nothing only when no role runs, and no role waits for an offer that the other role has.
#   Start.law   main runs after its start, or it waits, and nothing is there that could end its wait.
#   End.law     then the message says something, or says that the pair waits (so the outside must answer), or the next take wakes an offer that main waits for,
#               or less can be said of the calls than before. The last one happens when a call was too long for the outside: main gets it back.
#   Wake.law    after a wake main runs.
# The number of the turns (sizes.bend) and that of the blocks of the outside bound how often a message can say something.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./sizes.bend as Sz

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def one(l: L.Link) -> L.Side:
  L.Link.side(l, L.Who.one{})

# A take
# ------

def Act.is_idle(x: L.Acting) -> Bool:
  match x:
    case L.Acting{_, L.Act.idle{}}:
      True{}
    case L.Acting{_, L.Act.take{_}}:
      False{}
    case L.Acting{_, L.Act.wake{_}}:
      False{}

def Woken.is_none(x: L.Woken) -> Bool:
  match x:
    case L.Woken{_, None{}}:
      True{}
    case L.Woken{_, Some{_}}:
      False{}

def Woken.link(x: L.Woken) -> L.Link:
  match x:
    case L.Woken{l, _}:
      l

# nothing to take in, and nothing to wake
def Rests(+l: L.Link, +w: L.Who) -> Data:
  K.P2(So(Bool.not(L.Side.runs(L.Link.side(l, w)))), So(Woken.is_none(L.Link.near(l, w))))

# LAW: v: the one that comes first. The other one is seen after the look at v, which only shortens a list of v
def Act.law(+l: L.Link, +v: L.Who) -> Type:
  So(Act.is_idle(L.Link.act(l, v))) -> K.P2(Rests(l, v), Rests(Woken.link(L.Link.near(l, v)), L.Who.other(v)))

# Main starts
# -----------

# main waits, and has nothing that could end its wait
def Stuck(-l: L.Link) -> Data:
  K.P2(So(L.Side.is_idle(one(l))), K.P2(So(Bool.not(L.Side.hears(one(l)))), So(Bool.not(L.Wait.is_none(L.Side.wait(one(l)))))))

# what main hears first is what it waits for, and nobody gives main a call: clauses firsts and main of inv.bend
def Mine(-l: L.Link) -> Data:
  K.P2({L.Link.main(l) == True{} : Bool}, K.P2(Ev.Every(c => So(Tt.so(I.s.first(l, L.Who.one{}, c), I.s.awaits(l, L.Who.one{}, c)))), Ev.Every(c => So(Bool.not(I.c.new(l, c, L.Who.one{}))))))

def Launch.link(x: L.Launch) -> L.Link:
  match x:
    case L.Launch{l, _}:
      l

type Alt<-P: Data, -Q: Data> is Data:
  Alt.l{p: P}
  Alt.r{q: Q}

def Start.law(+l: L.Link) -> Type:
  Mine(l) -> So(L.Side.is_idle(one(l))) -> Alt<So(L.Side.runs(one(Launch.link(L.Link.launch(l, L.Who.one{}))))), Stuck(Launch.link(L.Link.launch(l, L.Who.one{})))>

# The message
# -----------

def Last.waits(x: Ro.Last) -> Bool:
  match x:
    case Ro.Last.go{}:
      False{}
    case Ro.Last.ask{_}:
      True{}
    case Ro.Last.wait{_}:
      True{}

def Tell.says(w: Ro.Tell) -> Bool:
  match w:
    case Ro.Tell{Nil{}, Nil{}, last}:
      Last.waits(last)
    case Ro.Tell{Nil{}, Con{_, _}, _}:
      True{}
    case Ro.Tell{Con{_, _}, _, _}:
      True{}

def Act.wakes(x: L.Acting) -> Bool:
  match x:
    case L.Acting{_, L.Act.wake{_}}:
      True{}
    case L.Acting{_, L.Act.take{_}}:
      False{}
    case L.Acting{_, L.Act.idle{}}:
      False{}

# turns: what could be said of the calls before the message
def Out.moves(x: L.Out, turns: Nat) -> Bool:
  match x:
    case L.Out{+l, w}:
      Tell.says(w) || (Act.wakes(L.Link.act(l, L.Who.one{})) || Nat.is_lt(Sz.turns(l), turns))

# when main waits for the user, this message has the request. The outside has no word of the user
def Asks(-l: L.Link) -> Data:
  K.P2(So(Tt.so(I.is_user(L.Side.wait(one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l)))), {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>})

# there are no more choices, so is_last is True
def End.law(+l: L.Link) -> Type:
  {L.Link.main(l) == True{} : Bool} -> Stuck(l) -> Asks(l) -> So(Out.moves(L.Link.out_of(l, True{}), Sz.turns(l)))

# A wake
# ------

# an open offer of main without an answer, that main waits for. A wait by names needs the mark in awaits too: the answer of a call that is named but has no mark
# does not come first (Side.first), so main would not hear it. looks.bend shows that main has the mark for each call that a wake looks at
def Awaited(-l: L.Link, +c: U32) -> Data:
  K.P2(So(I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && I.c.silent(l, c))), So(L.Wait.is_any(L.Side.wait(one(l))) || (I.s.named(l, L.Who.one{}, c) && I.s.awaits(l, L.Who.one{}, c))))

def Wake.law(+l: L.Link, +c: U32) -> Type:
  Mine(l) -> So(L.Side.is_idle(one(l))) -> Awaited(l, c) -> So(L.Side.runs(one(Launch.link(L.Link.launch(L.Link.wake(l, c), L.Who.one{})))))
