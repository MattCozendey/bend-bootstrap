# X2: all dispatches of a run
# ===========================
#
# UNFINISHED: First, Boots, Memory are stand-ins for texts of other tracks. The invariant of lanes_loop.bend for the module with lanes, and a step of it from named premises. A place of the run is one of three:
#   first   the module that every program starts with (Wait.shader). Its state: lanesorder, lanesslice
#   boots   one lane between the last call of a turn and the first call of the next one, or at the start: lanes_boots.bend of lanesorder. The word says how far it is with the host
#   works   all lanes at work for a turn: N.State of lanes_now.bend
# A step is a dispatch (Dispatch.law) and what the host does after it (Host.law). Each is a law for all three places here; lanes_x2_works.bend and lanes_x2_boots.bend take them apart.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/act.bend as Ho
import ../../Machine/proofs/host/one.bend as On
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_four.bend as R
import ./lanes_loop.bend as Lo

def Bs() -> Data:
  List<&2, T.Bytes()>

def Rounds() -> Data:
  List<&2, Sv.Spirv.Round>

def Grows() -> Data:
  List<&2, Maybe<&2, Nat>>

# What does not change in a run
# -----------------------------

# run: the program in Flow, the input, the responses, and whether the driver is free of limits. Its blocks are those that the lanes run. b: at most so many steps of the host in a dispatch. pages: the most pages of a buffer
type Fixed is Data:
  Fixed{run: R.Run, g: N.Prog, x: Ss.Fix, b: Nat, most: U32, host: Sv.Spirv.Host}

def Fixed.run(z: Fixed) -> R.Run:
  match z:
    case Fixed{r, _, _, _, _, _}:
      r

def Fixed.g(z: Fixed) -> N.Prog:
  match z:
    case Fixed{_, g, _, _, _, _}:
      g

def Fixed.x(z: Fixed) -> Ss.Fix:
  match z:
    case Fixed{_, _, x, _, _, _}:
      x

def Fixed.b(z: Fixed) -> Nat:
  match z:
    case Fixed{_, _, _, b, _, _}:
      b

def Fixed.host(z: Fixed) -> Sv.Spirv.Host:
  match z:
    case Fixed{_, _, _, _, _, h}:
      h

def Run.i(r: R.Run) -> T.Bytes():
  match r:
    case R.Run{_, i, _, _}:
      i

def Run.rs(r: R.Run) -> Bs():
  match r:
    case R.Run{_, _, rs, _}:
      rs

def Run.free(r: R.Run) -> Bool:
  match r:
    case R.Run{_, _, _, f}:
      f

def Fixed.blocks(z: Fixed) -> S.Blocks():
  N.Prog.blocks(Fixed.g(z))

# A place of the run
# ------------------

# How far the first lane is with the host. gives: the turn ended with y, and the host does not have it yet. wants: the host has it, or there was no turn yet, and the program asks for the input or the next response.
# has: it took that, and is on its way to the first call. From wants the status 1 comes, from has it does not come again: else the program would take two
type Talk is Data:
  Talk.gives{y: Fs.Turn}
  Talk.wants{}
  Talk.has{}

type Place is Data:
  Place.first{o: Talk}
  Place.boots{o: Talk}
  Place.works{}

# at: where it is. t, n, us, asked, k, j: as in F.At, the turn at hand, or the last one that ended while the host does not have its value or the next response is not there. s: the step where the next call
# belongs to. xs, qs: what the host still has, and the requests, the last one first. odd, e, w0: the bank, the epoch, and how many lanes the last dispatch had. left: at most so many dispatches come, when that is known
type Pos is Data:
  Pos{at: Place, t: Nat, n: Nat, us: Bs(), asked: Bs(), k: F.Fn(), j: T.Bytes(), s: Fl.Step, xs: Bs(), qs: Bs(), odd: Bool, e: U32, w0: Nat, left: Maybe<&2, Nat>}

def Pos.xs(w: Pos) -> Bs():
  match w:
    case Pos{_, _, _, _, _, _, _, _, xs, _, _, _, _, _}:
      xs

def Pos.qs(w: Pos) -> Bs():
  match w:
    case Pos{_, _, _, _, _, _, _, _, _, qs, _, _, _, _}:
      qs

def Pos.s(w: Pos) -> Fl.Step:
  match w:
    case Pos{_, _, _, _, _, _, _, s, _, _, _, _, _, _}:
      s

def Pos.left(w: Pos) -> Maybe<&2, Nat>:
  match w:
    case Pos{_, _, _, _, _, _, _, _, _, _, _, _, _, l}:
      l

def Bank(odd: Bool) -> U32:
  match odd:
    case True{}:
      1
    case False{}:
      0

# The session
# -----------

def Start(+k: F.Fn(), +j: T.Bytes()) -> Fl.Step:
  Fl.Step.next{Fs.Turn.start(k, j)}

# the next call belongs to the turn of f on the first one of xs
def Next.starts(+f: F.Fn(), xs: Bs(), +s: Fl.Step) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+i, _}:
      {s == Start(f, i) : Fl.Step}

def Gives.starts(y: Fs.Turn, +us: Bs(), +s: Fl.Step) -> Data:
  match y:
    case Fs.Turn.ask{_, +f}:
      Next.starts(Some{f}, us, s)
    case _:
      Unit

def Said.qs(+asked: Bs(), +qs: Bs()) -> Data:
  {List.reverse(&2, T.Bytes(), qs) == asked : Bs()}

# the turn at hand ended with y, and the host has us
def Ended(+z: Fixed, +t: Nat, +n: Nat, +us: Bs(), +asked: Bs(), +k: F.Fn(), +j: T.Bytes(), +y: Fs.Turn) -> Data:
  Gc.And(F.At(t, n, Fixed.blocks(z), None{}, Run.i(Fixed.run(z)), Run.rs(Fixed.run(z)), us, asked, k, j), Hp.Ex(Nat, m => {F.Turn(m, Fixed.blocks(z), k, j) == y : Fs.Turn}))

# the program is in the turn of k on j, which starts at s
def Goes.where(+z: Fixed, +t: Nat, +n: Nat, +us: Bs(), +asked: Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: Bs(), +qs: Bs()) -> Data:
  Gc.And(F.At(t, n, Fixed.blocks(z), None{}, Run.i(Fixed.run(z)), Run.rs(Fixed.run(z)), us, asked, k, j), Gc.And({s == Start(k, j) : Fl.Step}, Gc.And({xs == us : Bs()}, Said.qs(asked, qs))))

def Talk.where(o: Talk, +z: Fixed, +t: Nat, +n: Nat, +us: Bs(), +asked: Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: Bs(), +qs: Bs()) -> Data:
  match o:
    case Talk.gives{+y}:
      Gc.And(Ended(z, t, n, us, asked, k, j, y), Gc.And(Gives.starts(y, us, s), Gc.And({xs == us : Bs()}, Said.qs(asked, qs))))
    case Talk.wants{}:
      Gc.Alt(Gc.And({xs == Con{Run.i(Fixed.run(z)), Run.rs(Fixed.run(z))} : Bs()}, Gc.And({qs == Nil{} : Bs()}, Next.starts(None{}, xs, s))),
        Hp.Ex(T.Bytes(), a => Hp.Ex(Fl.Val, f => Hp.Ex(Bs(), ps => Gc.And(Ended(z, t, n, us, asked, k, j, Fs.Turn.ask{a, f}), Gc.And(Next.starts(Some{f}, us, s), Gc.And({xs == us : Bs()}, Gc.And({qs == Con{a, ps} : Bs()}, Said.qs(asked, ps)))))))))
    case Talk.has{}:
      Goes.where(z, t, n, us, asked, k, j, s, xs, qs)

# WHERE THE SESSION IS
def Where(+z: Fixed, w: Pos) -> Data:
  match w:
    case Pos{at, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, _, _, _, _}:
      match at:
        case Place.first{o}:
          Talk.where(o, z, t, n, us, asked, k, j, s, xs, qs)
        case Place.boots{o}:
          Talk.where(o, z, t, n, us, asked, k, j, s, xs, qs)
        case Place.works{}:
          Goes.where(z, t, n, us, asked, k, j, s, xs, qs)

# The machine
# -----------

# STAND-IN for the state of the first module between two dispatches. said: the host has answered
def First(said: Bool, o: Talk, +z: Fixed, +s: Fl.Step, +xs: Bs(), +bs: Mm.Buffers) -> Type:
  Unit

# STAND-IN for Boots of lanes_boots.bend (wip/lanesorder), with the three words of Talk. A bound of the dispatches to go is Pos.left
def Boots(said: Bool, o: Talk, t: N.Turn, +xs: Bs(), +bs: Mm.Buffers) -> Type:
  Unit

# STAND-IN for the text of codec: what holds of the memory when the driver is free, so that no status 5 comes
def Memory(free: Bool, w: Pos, +bs: Mm.Buffers) -> Data:
  Unit

# the buffer i has whole pages, fewer than 2^16
def Size.fine(+bs: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(U32, p => Gc.And({W.Size(bs, i) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}, S.Yes(U32.is_lt(p, 65536))))

def Sized(+bs: Mm.Buffers) -> Data:
  Gc.And(Size.fine(bs, 1), Size.fine(bs, 2))

def Pos.turn(+z: Fixed, w: Pos) -> N.Turn:
  match w:
    case Pos{_, _, _, _, _, _, _, s, _, _, odd, e, w0, _}:
      N.Turn{Fixed.g(z), Fixed.x(z), s, Bank(odd), e, w0}

# which module runs next
def Place.module(p: Place) -> U32:
  match p:
    case Place.first{_}:
      0
    case _:
      1

def Place.holds(p: Place, said: Bool, +z: Fixed, +w: Pos, +bs: Mm.Buffers) -> Type:
  match p:
    case Place.first{o}:
      First(said, o, z, Pos.s(w), Pos.xs(w), bs)
    case Place.boots{o}:
      Boots(said, o, Pos.turn(z, w), Pos.xs(w), bs)
    case Place.works{}:
      N.State(Pos.turn(z, w), bs)

def Pos.at(w: Pos) -> Place:
  match w:
    case Pos{p, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      p

# WHAT HOLDS OF THE BUFFERS bs. said: the host has answered, and the next dispatch may begin. Else a dispatch just ended
def Held(said: Bool, +z: Fixed, +w: Pos, +bs: Mm.Buffers) -> Type:
  Place.holds(Pos.at(w), said, z, w, bs) & Gc.And(Where(z, w), Gc.And(Sized(bs), Memory(Run.free(Fixed.run(z)), w, bs)))

# A step
# ------

# how many dispatches are left: one fewer than before, when that is known. A program that never ends has no such number
def Fewer(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Data:
  match a b:
    case Some{+n} Some{+m}:
      Lo.Le(1n+m, n)
    case Some{_} None{}:
      Empty
    case None{} _:
      Unit

def Left(+z: Fixed, +k: Nat, +w: Pos) -> Data:
  Hp.Ex(Nat, n => Gc.And({Pos.left(w) == Some{n} : Maybe<&2, Nat>}, Lo.Le(n, k)))

# what the host does next, for the buffers bs that it has: the next dispatch, with its rounds and grows
def Goes(+z: Fixed, +w: Pos, +order: List<&2, Nat>, +ts: Rounds(), +gs: Grows(), +bs: Mm.Buffers) -> Sv.Spirv.Next:
  Sv.Spirv.dispatch(Fixed.host(z), bs, order, ts, gs, Pos.xs(w), Pos.qs(w))

# a driver that is free refuses no pages
def Grants(free: Bool, +gs: Grows()) -> Data:
  match free:
    case True{}:
      {Sv.Spirv.grants(gs) == True{} : Bool}
    case False{}:
      Unit

# BEFORE A DISPATCH: x is its start
def Ready(+z: Fixed, +w: Pos, +order: List<&2, Nat>, +ts: Rounds(), +gs: Grows(), +bs: Mm.Buffers, +x: Sv.Spirv.Next) -> Type:
  Held(True{}, z, w, On.Fresh(bs, Sv.Spirv.turn(ts))) & Gc.And({x == Goes(z, w, order, ts, gs, bs) : Sv.Spirv.Next}, Gc.And({Sv.Spirv.control(bs, 1) == Place.module(Pos.at(w)) : U32}, Grants(Run.free(Fixed.run(z)), gs)))

# the invariant of lanes_loop.bend
def Inv(+z: Fixed, +h: Sv.Spirv.Host, +b: Nat, +w: Pos, +x: Sv.Spirv.Next) -> Type:
  Gc.And({h == Fixed.host(z) : Sv.Spirv.Host}, {b == Fixed.b(z) : Nat}) & Sigma<List<&2, Nat>, order => Sigma<Rounds(), ts => Sigma<Grows(), gs => Sigma<Mm.Buffers, bs => Ready(z, w, order, ts, gs, bs, x)>>>>

# AFTER A DISPATCH: it ended, with the buffers ds, and what holds then holds of a place with one dispatch fewer to go
def Dispatched(+z: Fixed, +w: Pos, +order: List<&2, Nat>, +ts: Rounds(), +gs: Grows(), +x: Sv.Spirv.Next) -> Type:
  Sigma<Ln.Code, c => Sigma<Mm.Buffers, u => Sigma<Pos, v => On.Served(Fixed.b(z), Fixed.host(z), c, u, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, Pos.xs(w), Pos.qs(w)) & Held(False{}, z, v, u) &
    Gc.And(Fewer(Pos.left(w), Pos.left(v)), Gc.And({Pos.xs(v) == Pos.xs(w) : Bs()}, {Pos.qs(v) == Pos.qs(w) : Bs()}))>>>

# LAW: a dispatch, in each of the three places
def Dispatch.law() -> Type:
  @+z: Fixed -> @+w: Pos -> @+order: List<&2, Nat> -> @+ts: Rounds() -> @+gs: Grows() -> @+bs: Mm.Buffers -> Held(True{}, z, w, On.Fresh(bs, Sv.Spirv.turn(ts))) -> {Sv.Spirv.control(bs, 1) == Place.module(Pos.at(w)) : U32} ->
    Dispatched(z, w, order, ts, gs, Goes(z, w, order, ts, gs, bs))

# what the host does with the buffers ds of a dispatch that ended
def Serves(+z: Fixed, +w: Pos, +order: List<&2, Nat>, +ts: Rounds(), +gs: Grows(), +ds: Mm.Buffers) -> Sv.Spirv.Next:
  Sv.Spirv.serve(Sv.Spirv.control(ds, 0), Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, Pos.xs(w), Pos.qs(w))

# the run ended well, or the next dispatch begins, and as many are left as before
def Hosted(+z: Fixed, +w: Pos, +y: Sv.Spirv.Next) -> Type:
  Sigma<Oc.Outcome, o => {y == Sv.Spirv.Next.end{o} : Sv.Spirv.Next} & R.Good(Fixed.run(z), o)> |
    Sigma<Pos, v => Gc.And({Pos.left(v) == Pos.left(w) : Maybe<&2, Nat>}, {Lo.Next.is_go(y) == True{} : Bool}) & Sigma<List<&2, Nat>, order => Sigma<Rounds(), ts => Sigma<Grows(), gs => Sigma<Mm.Buffers, bs => Ready(z, v, order, ts, gs, bs, y)>>>>>

# LAW: the host after a dispatch, in each of the three places
def Host.law() -> Type:
  @+z: Fixed -> @+w: Pos -> @+order: List<&2, Nat> -> @+ts: Rounds() -> @+gs: Grows() -> @+ds: Mm.Buffers -> Grants(Run.free(Fixed.run(z)), gs) -> Held(False{}, z, w, Mm.Buffers.settle(ds)) -> Hosted(z, w, Serves(z, w, order, ts, gs, ds))
