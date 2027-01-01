# A turn that goes on right gives what the law of a lane asks for
# ===============================================================
#
# Live: no run of the turn is wrong, and each frame that waits when a block ends goes on in the same way with some value, also when the call above it never ends. Lane.law asks of the
# program that no call beside of an offer is wrong (Right.st). Here: Live gives this. Nothing is said of what the program is: that a turn of a compiled program is Live is proven elsewhere.
#
# An offer is one of the program when its frame waits where a block ends in the run of the program, or in the call beside of such an offer before this call gives its value. The frame
# is named by the state that Flow comes to, not by the step of a call: a stuck call has the same step with any frames (handover/right_case.bend).

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_state.bend as T
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_gets.bend as I
import ./lanes_wrong.bend as Wr

# THE TEXT
# --------

def Never(+bs: T.Blocks(), +t: Fl.Step) -> Type:
  @+n: Nat -> {Fl.State.run(n, bs, t) == Fl.Step.wrong{} : Fl.Step} -> Empty

# after n steps from t a block ends in the state u with the call d, and the frame f waits on the frames gs; js wait above it
def Stops(+bs: T.Blocks(), +t: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs()) -> Data:
  Gc.And({Fl.State.run(n, bs, t) == Fl.Step.next{u} : Fl.Step}, Gc.And({Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}, {T.Call.frames(d) == P.On(js, Con{f, gs}) : P.Fs()}))

# A question to a run: is it wrong after n steps, or what does the frame f do that waits there. It is one question at a time, since an answer can be used only once
type Ask is Data:
  Ask.wrong{n: Nat}
  Ask.waits{n: Nat, u: Fl.State, d: Ss.Call, js: P.Fs(), f: Fl.Frame, gs: P.Fs()}

def Tells(+bs: T.Blocks(), +t: Fl.Step, a: Ask, G: Fl.Frame -> P.Fs() -> Type) -> Type:
  match a:
    case Ask.wrong{+n}:
      {Fl.State.run(n, bs, t) == Fl.Step.wrong{} : Fl.Step} -> Empty
    case Ask.waits{+n, +u, +d, +js, +f, +gs}:
      Stops(bs, t, n, u, d, js, f, gs) -> G(f)(gs)

# no run from t is wrong, and each frame that waits where a block ends goes on in the same way with some value y, k times
def Live(k: Nat, +bs: T.Blocks(), +t: Fl.Step) -> Type:
  match k:
    case 0n:
      Never(bs, t)
    case 1n+(+m):
      @+a: Ask -> Tells(bs, t, a, +f => +gs => Sigma<Fl.Val, y => Live(m, bs, Fl.Step.ret(bs, y, Con{f, gs}))>)

# the frame f waits in the run from t
def Waits(+bs: T.Blocks(), +t: Fl.Step, +f: Fl.Frame) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Fl.State, u => Hp.Ex(Ss.Call, d => Hp.Ex(P.Fs(), js => Hp.Ex(P.Fs(), gs => Stops(bs, t, n, u, d, js, f, gs))))))

# and the run stays above the frames under
def Waits.above(+bs: T.Blocks(), +t: Fl.Step, +under: P.Fs(), +f: Fl.Frame) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Fl.State, u => Hp.Ex(Ss.Call, d => Hp.Ex(P.Fs(), js => Hp.Ex(P.Fs(), hs => Gc.And(Stops(bs, t, n, u, d, js, f, P.On(hs, under)), Ss.Above(n, bs, t, under)))))))

# k: how many offers are between o and the program, which starts at s
def Is.real(k: Nat, +bs: T.Blocks(), +s: Fl.Step, +o: T.Offer) -> Data:
  match k:
    case 0n:
      Gc.And(G.Fine(bs, o), Waits(bs, s, T.Offer.frame(o)))
    case 1n+(+m):
      Gc.And(G.Fine(bs, o), Hp.Ex(T.Offer, u => Hp.Ex(P.Fs(), fs => Gc.And(Is.real(m, bs, s, u), Waits.above(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), T.Offer.frame(o))))))

def Real(+bs: T.Blocks(), +s: Fl.Step, +o: T.Offer) -> Data:
  Hp.Ex(Nat, k => Is.real(k, bs, s, o))

# the frame f waits in the program, or in the call beside of an offer of the program
def Waited(+bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame) -> Data:
  Gc.Alt(Waits(bs, s, f), Hp.Ex(T.Offer, u => Hp.Ex(P.Fs(), fs => Gc.And(Real(bs, s, u), Waits.above(bs, T.Beside.go(T.Offer.beside(u), fs), Nc.Beside.frames(T.Offer.beside(u), fs), f)))))

# the program has the block of the frame f
def Known(+bs: T.Blocks(), f: Fl.Frame) -> Data:
  match f:
    case Fl.Frame{+g, _}:
      Hp.Ex(Fl.Block, b => {Fl.Block.find(bs, g) == Some{b} : Maybe<&2, Fl.Block>})

# The program is right, as J.Right, but for its third part: only when the call beside gives a value y, its frame has to take one. A program whose call beside is stuck need not have
# the block of this frame
def Right(+bs: T.Blocks(), +s: Fl.Step) -> Type:
  Never(bs, s) & (@+o: T.Offer -> Real(bs, s, o) -> Fo.Beside.is_wrong(bs, T.Offer.beside(o)) -> Empty) &
    (@+o: T.Offer -> @+fs: P.Fs() -> @+y: Fl.Val -> Real(bs, s, o) -> T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs))) -> Wr.Takes(bs, o))

# The program has the block of each frame that waits where a block ends. It speaks of a list of frames, since a lane asks for all its new offers, and the fact is used once
def Waited.all(+bs: T.Blocks(), +s: Fl.Step, fs: P.Fs()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+f, more}:
      Gc.And(Waited(bs, s, f), Waited.all(bs, s, more))

def Known.all(+bs: T.Blocks(), fs: P.Fs()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+f, more}:
      Gc.And(Known(bs, f), Known.all(bs, more))

def Knows(+bs: T.Blocks(), +s: Fl.Step) -> Type:
  @+fs: P.Fs() -> Waited.all(bs, s, fs) -> Known.all(bs, fs)

# THE STATEMENT. Each part of Right needs the premise once
def Live.right() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> (@+k: Nat -> Live(k, bs, s)) -> (@+k: Nat -> Live(k, bs, s)) -> (@+k: Nat -> Live(k, bs, s)) -> Right(bs, s)

# and Knows once for each frame
def Lives(n: Nat, +bs: T.Blocks(), +s: Fl.Step) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      (@+k: Nat -> Live(k, bs, s)) & Lives(m, bs, s)

def Live.knows() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> (@+n: Nat -> Lives(n, bs, s)) -> Knows(bs, s)
