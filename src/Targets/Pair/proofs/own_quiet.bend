# A quiet turn of low goes on in the run that ships
# =================================================
#
# After 1000 requests that send nothing, low.bend sends an empty message and goes on. told of steps.bend sends an operation that
# changes nothing in its place (own_kept.bend), since an empty request says that the result is next.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../instances.bend as I
import ../link.bend as L
import ../low.bend as Lo
import ../nest.bend as N
import ../steps.bend as St
import ../top.bend as To
import ./own_links.bend as Re

# FACT: each empty message of low, for each state
def quiet.goes(-s: Lo.Low<To.Top>) -> {St.told(H.Pulse.reply{s, Nil{}}) == H.Pulse.reply{St.State.runs{s}, St.nothing()} : H.Pulse<St.State>}:
  {==}

# FACT: the host reads it as an empty part of the handle 0
def nothing.is() -> {Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(St.nothing()), ns => Raw.Raw.ops(ns)) == Some{[Raw.Raw.part{0n, 0n, 0n}]} : Maybe<&2, List<&2, Raw.Raw>>}:
  {==}

# A state of top.bend that is quiet for ever: main waits for any call, and the mark of the call 5 is there without the call
def marked(s: L.Side) -> L.Side:
  L.Side.with_wait(L.Side.with_near(s, L.Marks.add(Tr.Tree.none{}, 5)), L.Wait.any{})

def link() -> L.Link:
  +l = L.Link.new(True{}, St.cap(), St.slots())
  L.Link.set(l, L.Who.one{}, marked(L.Link.side(l, L.Who.one{})))

def stuck() -> Lo.Low<To.Top>:
  Lo.Low.acts{Lo.Tabs.new(0n, Re.links()), H.Action.send{To.Top{To.At.woken{}, link(), N.Heap{L.Supply.new(), Tr.Tree.none{}}}, H.Request.change{H.Change{Nil{}, Nil{}}}}}

def says(p: H.Pulse<Lo.Low<To.Top>>) -> Maybe<&2, T.Bytes()>:
  match p:
    case H.Pulse.reply{_, q}: Some{q}
    case H.Pulse.end{_, _}: None{}

# one turn gives the same state again, so any number of them does. n is a variable: a checker would do 1000 turns to compare
def turns.at(n: Nat) -> {says(Lo.Low.go(~To.Top, ~To.Top.next, n, Lo.Tabs.new(0n, Re.links()), H.Action.send{To.Top{To.At.woken{}, link(), N.Heap{L.Supply.new(), Tr.Tree.none{}}}, H.Request.change{H.Change{Nil{}, Nil{}}}})) == Some{Nil{}} : Maybe<&2, T.Bytes()>}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      turns.at(m)

def step.is(+t: Lo.Tabs, +a: H.Action<To.Top>) -> {Lo.Low.step(~To.Top, ~To.Top.next, Lo.Low.acts{t, a}, Nil{}) == Lo.Low.go(~To.Top, ~To.Top.next, Lo.Low.most(), t, a) : H.Pulse<Lo.Low<To.Top>>}:
  {==}

def stuck.is() -> {stuck() == Lo.Low.acts{Lo.Tabs.new(0n, Re.links()), H.Action.send{To.Top{To.At.woken{}, link(), N.Heap{L.Supply.new(), Tr.Tree.none{}}}, H.Request.change{H.Change{Nil{}, Nil{}}}}} : Lo.Low<To.Top>}:
  {==}

# FACT: low goes on from there with an empty message
def stuck.is_quiet() -> {says(Lo.Low.step(~To.Top, ~To.Top.next, stuck(), Nil{})) == Some{Nil{}} : Maybe<&2, T.Bytes()>}:
  %Equal.sym(Lo.Low<To.Top>, stuck(), Lo.Low.acts{Lo.Tabs.new(0n, Re.links()), H.Action.send{To.Top{To.At.woken{}, link(), N.Heap{L.Supply.new(), Tr.Tree.none{}}}, H.Request.change{H.Change{Nil{}, Nil{}}}}}, stuck.is()) : {says(Lo.Low.step(~To.Top, ~To.Top.next, _, Nil{})) == Some{Nil{}} : Maybe<&2, T.Bytes()>}
  %Equal.sym(H.Pulse<Lo.Low<To.Top>>, Lo.Low.step(~To.Top, ~To.Top.next, Lo.Low.acts{Lo.Tabs.new(0n, Re.links()), H.Action.send{To.Top{To.At.woken{}, link(), N.Heap{L.Supply.new(), Tr.Tree.none{}}}, H.Request.change{H.Change{Nil{}, Nil{}}}}}, Nil{}), Lo.Low.go(~To.Top, ~To.Top.next, Lo.Low.most(), Lo.Tabs.new(0n, Re.links()), H.Action.send{To.Top{To.At.woken{}, link(), N.Heap{L.Supply.new(), Tr.Tree.none{}}}, H.Request.change{H.Change{Nil{}, Nil{}}}}), step.is(Lo.Tabs.new(0n, Re.links()), H.Action.send{To.Top{To.At.woken{}, link(), N.Heap{L.Supply.new(), Tr.Tree.none{}}}, H.Request.change{H.Change{Nil{}, Nil{}}}})) : {says(_) == Some{Nil{}} : Maybe<&2, T.Bytes()>}
  turns.at(Lo.Low.most())

def ships(p: H.Pulse<St.State>) -> Maybe<&2, T.Bytes()>:
  match p:
    case H.Pulse.reply{St.State.runs{_}, q}: Some{q}
    case _: None{}

def is_empty(m: Maybe<&2, T.Bytes()>) -> Bool:
  match m:
    case Some{Con{_, _}}:
      False{}
    case _:
      True{}

def told.quiet(p: H.Pulse<Lo.Low<To.Top>>, h: {says(p) == Some{Nil{}} : Maybe<&2, T.Bytes()>}) -> {ships(St.told(p)) == Some{St.nothing()} : Maybe<&2, T.Bytes()>}:
  match p:
    case H.Pulse.reply{_, Nil{}}:
      {==}
    case H.Pulse.reply{+s, Con{+x, +xs}}:
      K.ff({ships(St.told(H.Pulse.reply{s, Con{x, xs}})) == Some{St.nothing()} : Maybe<&2, T.Bytes()>}, Equal.cong(Maybe<&2, T.Bytes()>, Bool, m => is_empty(m), Some{Con{x, xs}}, Some{Nil{}}, h))
    case H.Pulse.end{+s, +o}:
      K.none.some(T.Bytes(), {ships(St.told(H.Pulse.end{s, o})) == Some{St.nothing()} : Maybe<&2, T.Bytes()>}, Nil{}, h)

def step.told(+s: Lo.Low<To.Top>) -> {St.step(St.State.runs{s}, Nil{}) == St.told(Lo.Low.step(~To.Top, ~To.Top.next, s, Nil{})) : H.Pulse<St.State>}:
  {==}

# FACT: the coordinator that ships goes on, too
def stuck.goes_on() -> {ships(St.step(St.State.runs{stuck()}, Nil{})) == Some{St.nothing()} : Maybe<&2, T.Bytes()>}:
  %Equal.sym(H.Pulse<St.State>, St.step(St.State.runs{stuck()}, Nil{}), St.told(Lo.Low.step(~To.Top, ~To.Top.next, stuck(), Nil{})), step.told(stuck())) : {ships(_) == Some{St.nothing()} : Maybe<&2, T.Bytes()>}
  told.quiet(Lo.Low.step(~To.Top, ~To.Top.next, stuck(), Nil{}), stuck.is_quiet())
