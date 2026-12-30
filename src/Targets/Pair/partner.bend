# Which calls a program offers
# ============================

import Base
import ../shared/target.bend as T
import ../../Compiler/Flow/impl.bend as Fl
import ../../Compiler/Flow/spec.bend as Fs
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Native/calls.bend as Nc

# Places
# ------

# a frame that waits for a call, and the holes of its values
type Place is Data:
  Place{f: Fl.Frame, hs: Nc.Holes()}

# the way to a place
type Path is Data:
  # the frame that the program pushes after these steps of a turn
  Path.turn{fuel: Nat, turn: Nat, steps: Nat}
  # the one that the call beside the place at path pushes after these steps. k: the steps of the frame to this call
  Path.child{path: Path, k: Nat, steps: Nat}
  # the frame that waits for the value of this call: the next one in a chain
  Path.next{path: Path, k: Nat}

def Step.fork(s: Fl.Step) -> Maybe<&2, Place>:
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.push{+f, as, _}, env, _}}:
      Maybe.bind(&2, Fl.Val, Place, Fl.Atom.vals(env, as), vs => Some{Place{Fl.Frame{f, vs}, [0n]}})
    case _:
      None{}

def Beside.first(before: Maybe<&2, Nc.Beside>, now: Maybe<&2, Nc.Beside>) -> Maybe<&2, Nc.Beside>:
  match before:
    case None{}:
      now
    case Some{_}:
      None{}

# the first call beside the place, when it starts after exactly k steps of the frame
def Place.beside(+k: Nat, +bs: List<&2, Fl.Block>, p: Place) -> Maybe<&2, Nc.Beside>:
  match p:
    case Place{+f, +hs}:
      Beside.first(Nc.Frame.beside(k, bs, hs, f, Fl.Val.opq{}), Nc.Frame.beside(1n+k, bs, hs, f, Fl.Val.opq{}))

def Turn.after(turn: Fs.Turn, resume: Fl.Val -> Maybe<&2, Place>) -> Maybe<&2, Place>:
  match turn:
    case Fs.Turn.ask{_, next}:
      resume(next)
    case _:
      None{}

def Turn.fork(+bs: List<&2, Fl.Block>, +fuel: Nat, turn: Nat, steps: Nat, k: Maybe<&2, Fl.Val>, i: T.Bytes(), rs: List<&2, T.Bytes()>) -> Maybe<&2, Place>:
  match turn rs:
    case 0n _:
      Step.fork(Fl.State.run(steps, bs, Fl.Step.next{Fs.Turn.start(k, i)}))
    case 1n+t Con{r, rest}:
      Turn.after(Fs.Flow.turn(fuel, bs, k, i), next => Turn.fork(bs, fuel, t, steps, Some{next}, r, rest))
    case _ _:
      None{}

def Child.fork(+bs: List<&2, Fl.Block>, steps: Nat, b: Maybe<&2, Nc.Beside>) -> Maybe<&2, Place>:
  match b:
    case Some{+c}:
      Step.fork(Fl.State.run(steps, bs, Nc.Beside.start(c, Nc.Beside.values(c), Nil{})))
    case None{}:
      None{}

def Next.fork(b: Maybe<&2, Nc.Beside>) -> Maybe<&2, Place>:
  match b:
    case Some{Nc.Beside{_, _, _, g, gs, _}}:
      Some{Place{g, gs}}
    case None{}:
      None{}

def Path.fork(+bs: List<&2, Fl.Block>, x: Path, i: T.Bytes(), rs: List<&2, T.Bytes()>) -> Maybe<&2, Place>:
  match x:
    case Path.turn{fuel, turn, steps}:
      Turn.fork(bs, fuel, turn, steps, None{}, i, rs)
    case Path.child{path, +k, steps}:
      Child.fork(bs, steps, Maybe.bind(&2, Place, Nc.Beside, Path.fork(bs, path, i, rs), p => Place.beside(k, bs, p)))
    case Path.next{path, +k}:
      Next.fork(Maybe.bind(&2, Place, Nc.Beside, Path.fork(bs, path, i, rs), p => Place.beside(k, bs, p)))

# What goes over
# --------------

# what another machine starts from: it enters f with the values vs, of which those at hs are holes
type Offer is Data:
  Offer{f: Nt.Fn, vs: Fl.Val, hs: Nc.Holes()}

def Beside.is_none(b: Maybe<&2, Nc.Beside>) -> Bool:
  match b:
    case None{}:
      True{}
    case Some{_}:
      False{}

# the value at the level i is there, and with a hole in its place the call after k steps is not found
def Place.needs(+k: Nat, +bs: List<&2, Fl.Block>, p: Place, +i: Nat) -> Bool:
  match p:
    case Place{f, +hs}:
      Bool.not(Nc.Holes.has(hs, i)) && Beside.is_none(Nc.Frame.beside(1n+k, bs, Con{i, hs}, f, Fl.Val.opq{}))

# Offer.holes and Offer.values say only what is right. Nobody runs them: the compiler makes the mask for each arm
# of the values vs from the level i on: the levels that do not go over
def Offer.holes(+k: Nat, +bs: List<&2, Fl.Block>, +p: Place, vs: Fl.Val, +i: Nat) -> Nc.Holes():
  match vs:
    case Fl.Val.con{_, rest}:
      Nc.Holes.add(Place.needs(k, bs, p, i), i, Offer.holes(k, bs, p, rest, 1n+i))
    case _:
      Nil{}

# the values that go over, and nothing in the place of the others
def Offer.values(+k: Nat, +bs: List<&2, Fl.Block>, +p: Place, vs: Fl.Val, +i: Nat) -> Fl.Val:
  match vs:
    case Fl.Val.con{x, rest}:
      Fl.Val.con{Bool.pick(Fl.Val, Place.needs(k, bs, p, i), x, Fl.Val.opq{}), Offer.values(k, bs, p, rest, 1n+i)}
    case _:
      Fl.Val.nil{}

def Offer.make(+k: Nat, +bs: List<&2, Fl.Block>, p: Place) -> Offer:
  match p:
    case Place{Fl.Frame{+f, +vs}, +hs}:
      Offer{f, Offer.values(k, bs, Place{Fl.Frame{f, vs}, hs}, vs, 1n), Con{0n, Offer.holes(k, bs, Place{Fl.Frame{f, vs}, hs}, vs, 1n)}}

def Offer.if(b: Maybe<&2, Nc.Beside>, t: Offer) -> Maybe<&2, Offer>:
  match b:
    case Some{_}:
      Some{t}
    case None{}:
      None{}

# the offer of the call beside the place, which starts after k steps
def Place.offer(+k: Nat, +bs: List<&2, Fl.Block>, +p: Place) -> Maybe<&2, Offer>:
  Offer.if(Place.beside(k, bs, p), Offer.make(k, bs, p))

# the call that the other machine comes to
def Offer.beside(k: Nat, +bs: List<&2, Fl.Block>, t: Offer) -> Maybe<&2, Nc.Beside>:
  match t:
    case Offer{f, vs, hs}:
      Nc.Frame.beside(1n+k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{})

def Fork.at(+p: Fs.Prog, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, path: Path, +k: Nat, t: Offer) -> Type:
  {Fs.Prog.is_ok(p) == True{} : Bool} & Fs.Safe(p, i, rs) &
  {Maybe.bind(&2, Place, Offer, Path.fork(Fs.Prog.blocks(p), path, i, rs), x => Place.offer(k, Fs.Prog.blocks(p), x)) == Some{t} : Maybe<&2, Offer>}

# r is the call b, found with other values: the same code of B and the same frame g
def Offer.is_like(b: Nc.Beside, r: Nc.Beside) -> Type:
  match b r:
    case Nc.Beside{+c, e, _, Fl.Frame{+g, vs}, _, _} Nc.Beside{d, u, +hs, Fl.Frame{h, ws}, +gs, _}:
      {c == d : Fl.Code} & {g == h : Nt.Fn} & Nc.Alike(hs, e, u) & Nc.Alike(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws})

def Offer.gaps(t: Offer) -> Nc.Holes():
  match t:
    case Offer{_, _, hs}:
      hs

# LAW: the values of an offer are enough. The other machine comes to the same call r, and for all real values of the
# frame the program needs r: it comes to it, and goes on with the value that r gives. Only when a value for a hole of the
# place is no term can the program be wrong before, as it is without a fork
law an_offer_is_enough:
  for +bs: List<&2, Fl.Block>
  for +path: Path
  for +i: T.Bytes()
  for +rs: List<&2, T.Bytes()>
  for +k: Nat
  for +f: Nt.Fn
  for +vs: Fl.Val
  for +hs: Nc.Holes()
  for +b: Nc.Beside
  for +t: Offer
  for place: {Path.fork(bs, path, i, rs) == Some{Place{Fl.Frame{f, vs}, hs}} : Maybe<&2, Place>}
  for found: {Place.beside(k, bs, Place{Fl.Frame{f, vs}, hs}) == Some{b} : Maybe<&2, Nc.Beside>}
  for offered: {Place.offer(k, bs, Place{Fl.Frame{f, vs}, hs}) == Some{t} : Maybe<&2, Offer>}
  Sigma<Nc.Beside, r => {Offer.beside(k, bs, t) == Some{r} : Maybe<&2, Nc.Beside>} & Offer.is_like(b, r) & Nc.Beside.is_one(bs, r) &
    (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) ->
      Either<Nc.Frame.is_wrong(bs, hs, Fl.Frame{f, ws}, x), Nc.Beside.comes(1n+k, bs, Offer.gaps(t), r, Fl.Frame{f, ws}, x)>)>
