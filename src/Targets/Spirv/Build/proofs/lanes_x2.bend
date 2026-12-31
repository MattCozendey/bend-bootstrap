# X2: all dispatches of a run
# ===========================
#
# UNFINISHED: First, Room, Rank, Cap, Done.steps, Fixed.fine are stand-ins for texts of other tracks, each with its owner. The invariant of lanes_loop.bend for the module with lanes, and a step of it from named premises. A place of the run is one of three:
#   first   the module that every program starts with (Wait.shader). Its state: lanesorder, lanesslice
#   boots   one lane between the last call of a turn and the first call of the next one, or at the start: lanes_boots.bend of lanesorder. The word says how far it is with the host
#   works   all lanes at work for a turn: N.State of lanes_now.bend, with what the first lane asks the host for
# A step is a dispatch (Dispatch.law) and what the host does after it (Host.law): lanes_x2_step.bend. Each is a law for all three places here; the texts that the other tracks prove are in lanes_x2_laws.bend.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Sn
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../spec.bend as Sp
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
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
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/act.bend as Ho
import ../../Machine/proofs/host/one.bend as On
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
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

# What the compiler made of the program. g, x: the program as the lanes run it, with its layout and its marks. b: at most so many steps of the host in a dispatch. parts, code: the two modules and the words of the code
type Made is Data:
  Made{g: N.Prog, x: Ss.Fix, b: Nat, parts: List<&2, Sv.Spirv.Part>, code: List<&2, U32>}

# run: the program in Flow, the input, the responses, and whether the driver is free of limits. pages, groups: the size of the driver, as Size of ../../spec.bend: one number of steps has to do for all drivers of a size
type Fixed is Data:
  Fixed{run: R.Run, m: Made, pages: Word(64n), groups: Word(16n)}

def Made.g(m: Made) -> N.Prog:
  match m:
    case Made{g, _, _, _, _}:
      g

def Made.x(m: Made) -> Ss.Fix:
  match m:
    case Made{_, x, _, _, _}:
      x

def Made.b(m: Made) -> Nat:
  match m:
    case Made{_, _, b, _, _}:
      b

def Made.parts(m: Made) -> List<&2, Sv.Spirv.Part>:
  match m:
    case Made{_, _, _, ps, _}:
      ps

def Made.code(m: Made) -> List<&2, U32>:
  match m:
    case Made{_, _, _, _, ws}:
      ws

def Fixed.run(z: Fixed) -> R.Run:
  match z:
    case Fixed{r, _, _, _}:
      r

def Fixed.m(z: Fixed) -> Made:
  match z:
    case Fixed{_, m, _, _}:
      m

def Fixed.g(z: Fixed) -> N.Prog:
  Made.g(Fixed.m(z))

def Fixed.x(z: Fixed) -> Ss.Fix:
  Made.x(Fixed.m(z))

def Fixed.b(z: Fixed) -> Nat:
  Made.b(Fixed.m(z))

# the most pages of a buffer
def Fixed.most(z: Fixed) -> U32:
  match z:
    case Fixed{_, _, pages, _}:
      Sv.Spirv.most(pages)

# how many lanes a dispatch has when the driver says nothing
def Fixed.groups(z: Fixed) -> U32:
  match z:
    case Fixed{_, _, _, k}:
      U32.inc(U32{Sd.Word.pad(16n, 16n, k)})

def Fixed.host(+z: Fixed) -> Sv.Spirv.Host:
  Sv.Spirv.Host{Made.parts(Fixed.m(z)), Fixed.groups(z), Fixed.most(z)}

def Run.q(r: R.Run) -> Fs.Prog:
  match r:
    case R.Run{q, _, _, _}:
      q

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

# Br.Says says how far the first lane is with the host. gives: the turn ended with y, and the host does not have it yet. wants: the host has it, or there was no turn yet, and the program asks for the input or the
# next response. has: it took that, and is on its way to the first call. k: so many steps of Br.Road are left. In the first module c is how many dispatches the whole rest takes if it stays there for ever. In works c: at most so many dispatches until the turn is over, when that is known
type Place is Data:
  Place.first{o: Br.Says, k: Nat, c: Maybe<&2, Nat>}
  Place.boots{o: Br.Says, k: Nat}
  Place.works{c: Maybe<&2, Nat>}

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

def Said.qs(+asked: Bs(), +qs: Bs()) -> Data:
  {List.reverse(&2, T.Bytes(), qs) == asked : Bs()}

# the turn at hand ended with y, and the host has us
def Ended(+z: Fixed, +t: Nat, +n: Nat, +us: Bs(), +asked: Bs(), +k: F.Fn(), +j: T.Bytes(), +y: Fs.Turn) -> Data:
  Gc.And(F.At(t, n, Fixed.blocks(z), None{}, Run.i(Fixed.run(z)), Run.rs(Fixed.run(z)), us, asked, k, j), Hp.Ex(Nat, m => {F.Turn(m, Fixed.blocks(z), k, j) == y : Fs.Turn}))

# the program is in the turn of k on j, which starts at s
def Goes.where(+z: Fixed, +t: Nat, +n: Nat, +us: Bs(), +asked: Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: Bs(), +qs: Bs()) -> Data:
  Gc.And(F.At(t, n, Fixed.blocks(z), None{}, Run.i(Fixed.run(z)), Run.rs(Fixed.run(z)), us, asked, k, j), Gc.And({s == Start(k, j) : Fl.Step}, Gc.And({xs == us : Bs()}, Said.qs(asked, qs))))

def Says.where(o: Br.Says, +z: Fixed, +t: Nat, +n: Nat, +us: Bs(), +asked: Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: Bs(), +qs: Bs()) -> Data:
  match o:
    case Br.Says.gives{+y}:
      Gc.And(Ended(z, t, n, us, asked, k, j, y), Gc.And({s == Br.Start.next(y, us, Start(k, j)) : Fl.Step}, Gc.And({xs == us : Bs()}, Said.qs(asked, qs))))
    case Br.Says.wants{}:
      Gc.Alt(Gc.And({xs == Con{Run.i(Fixed.run(z)), Run.rs(Fixed.run(z))} : Bs()}, Gc.And({qs == Nil{} : Bs()}, {s == Start(None{}, Run.i(Fixed.run(z))) : Fl.Step})),
        Hp.Ex(T.Bytes(), a => Hp.Ex(Fl.Val, f => Hp.Ex(Bs(), ps => Gc.And(Ended(z, t, n, us, asked, k, j, Fs.Turn.ask{a, f}), Gc.And({s == Br.Start.next(Fs.Turn.ask{a, f}, us, Start(k, j)) : Fl.Step}, Gc.And({xs == us : Bs()}, Gc.And({qs == Con{a, ps} : Bs()}, Said.qs(asked, ps)))))))))
    case Br.Says.has{}:
      Goes.where(z, t, n, us, asked, k, j, s, xs, qs)

# WHERE THE SESSION IS
def Where(+z: Fixed, w: Pos) -> Data:
  match w:
    case Pos{at, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, _, _, _, _}:
      match at:
        case Place.first{o, _, _}:
          Says.where(o, z, t, n, us, asked, k, j, s, xs, qs)
        case Place.boots{o, _}:
          Says.where(o, z, t, n, us, asked, k, j, s, xs, qs)
        case Place.works{_}:
          Goes.where(z, t, n, us, asked, k, j, s, xs, qs)

# The machine
# -----------

def Fixed.two(z: Fixed) -> Nat:
  N.Prog.two(Fixed.g(z))

def Fixed.driver(+z: Fixed) -> Br.Driver:
  Br.Driver{Run.free(Fixed.run(z)), Fixed.most(z)}

# STAND-IN, link3 with lanesslice and simspirv: m is what Build/group.bend makes of the program q: the modules, the code with its marks, the layout, the fix, and b
def Built(m: Made, q: Fs.Prog) -> Data:
  Unit

# The book bytes p with the measure ns give a trace, and a driver with so many pages has the memory that the law asks for
def Ample(+ds: List<&2, Bk.Def>, +i: T.Bytes(), +rs: Bs(), +pages: Word(64n)) -> Data:
  Hp.Ex(T.Bytes(), p => Hp.Ex(List<&2, Nat>, ns => Hp.Ex(Sn.Session.Trace, tr => Gc.And({Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, Gc.And({Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>},
    {Nat.is_le(Sp.Spirv.need(p, i, rs, ns), Sv.Spirv.memory(pages)) == True{} : Bool})))))

def Ample.if(free: Bool, +ds: List<&2, Bk.Def>, +i: T.Bytes(), +rs: Bs(), +pages: Word(64n)) -> Data:
  match free:
    case True{}:
      Ample(ds, i, rs, pages)
    case False{}:
      Unit

# the program is what the compiler makes of a book, and a driver that is free has memory enough
def Source(r: R.Run, +pages: Word(64n)) -> Data:
  match r:
    case R.Run{+q, +i, +rs, +free}:
      Hp.Ex(Nat, n => Hp.Ex(List<&2, Bk.Def>, ds => Hp.Ex(List<&2, Nt.Home>, hs => Gc.And(Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), Gc.And({q == R.Prog(n, ds, hs) : Fs.Prog}, Ample.if(free, ds, i, rs, pages))))))

# what is true of the program, whatever the run is. Modules.of of Build/group.bend gives many lanes only to code with at most 256 registers
def Made.fine(+m: Made, +q: Fs.Prog) -> Data:
  Gc.And({Fs.Prog.blocks(q) == N.Prog.blocks(Made.g(m)) : S.Blocks()}, Gc.And(Gc.Le(N.Prog.two(Made.g(m)), 256n), Built(m, q)))

def Fixed.source(z: Fixed) -> Data:
  match z:
    case Fixed{+r, _, +pages, _}:
      Source(r, pages)

# what is true of the program and of the host in the whole run. An address has 32 bits, so a buffer has fewer than 2^16 pages
def Fixed.fine(+z: Fixed) -> Data:
  Gc.And(Made.fine(Fixed.m(z), Run.q(Fixed.run(z))), Gc.And(S.Yes(U32.is_lt(Fixed.most(z), 65536)), Fixed.source(z)))

# STAND-IN for the state of the first module between two dispatches (lanesorder). said: the host has answered
def First(said: Bool, k: Nat, c: Maybe<&2, Nat>, +d: Br.Driver, o: Br.Says, +z: Fixed, +s: Fl.Step, +xs: Bs(), +bs: Mm.Buffers) -> Type:
  Unit

# STAND-IN for the text of codec (handover/lanes-memory.txt): what holds of the memory when the driver is free, so that no status 5 comes
def Room(free: Bool, +t: N.Turn, +bs: Mm.Buffers) -> Data:
  Unit

# STAND-IN for the text of simrole (handover/progress.txt): at most n dispatches from here on until the turn is over, where a is what the lanes do
def Rank(+z: Fixed, +t: N.Turn, +a: S.All, +bs: Mm.Buffers, +n: Nat) -> Data:
  Unit

def Ranked(c: Maybe<&2, Nat>, +z: Fixed, +t: N.Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  match c:
    case Some{+n}:
      Rank(z, t, a, bs, n)
    case None{}:
      Unit

# all lanes at work: N.State, and the rank of the same a
def Work(+z: Fixed, +t: N.Turn, +bs: Mm.Buffers, +c: Maybe<&2, Nat>) -> Type:
  Sigma<S.All, a => N.Means(t, a) & Gc.And(N.Between(t, a, Mm.Buffers.settle(bs)), Ranked(c, z, t, a, Mm.Buffers.settle(bs)))>

# What a number of dispatches may depend on: the program, and the most pages of a buffer. One number has to do for all drivers of a size, so nothing of their choices is here, and not how many lanes they start
type Size is Data:
  Size{g: N.Prog, x: Ss.Fix, most: U32}

def Fixed.size(+z: Fixed) -> Size:
  Size{Fixed.g(z), Fixed.x(z), Fixed.most(z)}

# STAND-IN, simrole: the rank at the start of a turn that ends in b steps of Flow
def Cap(+m: Size, +b: Nat) -> Nat:
  0n

# STAND-IN, lanesorder: the number k of Br.Done.law, as a function
def Done.steps(+m: Size, +s: Fl.Step, +v: Fl.Val, +xs: Bs()) -> Nat:
  0n

# what the buffers have in the whole run: control has a slice for each lane that there can be, the code says how many registers there are, and the memory and the arrays have whole pages, at most those of the driver
def Sized(+two: Nat, +most: U32, +bs: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, n => Gc.And({W.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, Gc.And({Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), N.Lanes.most()), U32.to_nat(n))))),
    Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And(Gc.And(M.Whole(bs, 1), M.Whole(bs, 2)), Br.Pages.most(bs, most))))

def Turn.of(+z: Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{Fixed.g(z), Fixed.x(z), s, r, e, w}

def Pos.turn(+z: Fixed, w: Pos) -> N.Turn:
  match w:
    case Pos{_, _, _, _, _, _, _, s, _, _, odd, e, w0, _}:
      Turn.of(z, s, Bank(odd), e, w0)

# the epoch may get one more, as Few of lanes_main.bend
def Pos.few(w: Pos) -> Data:
  match w:
    case Pos{_, _, _, _, _, _, _, _, _, _, _, e, w0, _}:
      Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), Gc.Le(1n, w0))

# which module runs next
def Place.module(p: Place) -> U32:
  match p:
    case Place.first{_, _, _}:
      0
    case _:
      1

# What the first lane left in control and in its slice for the host, once the dispatch is over and the turn is not: N.Question.now, and the status is 0, 4, or 5: then it has no memory left, and the driver has limits
def Asked(+two: Nat, +free: Bool, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Question.now(bs, two), Gc.And(Hp.Ex(U32, n => S.Control.is(bs, 4, n)), Hp.Ex(U32, q => Gc.And(S.Control.is(bs, 0, q), Gc.Alt({q == 0 : U32}, Gc.Alt({q == 4 : U32}, Gc.And({q == 5 : U32}, {free == False{} : Bool})))))))

# and what is true of these words when the next dispatch begins, or when one ended
def Asks(said: Bool, +two: Nat, +free: Bool, +bs: Mm.Buffers) -> Data:
  match said:
    case True{}:
      M.Answered(two, bs)
    case False{}:
      Asked(two, free, bs)

# How many dispatches are left
# ----------------------------

# The turn at s ends with a value v in b steps, c dispatches are enough for that (Q), then those of the time after its last call, and then m more (G)
def Costs(+z: Fixed, +s: Fl.Step, +xs: Bs(), +r: Nat, -Q: (Nat -> Nat -> Data), -G: (Fl.Val -> Nat -> Data)) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Fl.Val, v => Hp.Ex(Nat, c => Hp.Ex(Nat, m => Gc.And({Fl.State.run(b, Fixed.blocks(z), s) == Fl.Step.done{v} : Fl.Step}, Gc.And(Q(b)(c), Gc.And(Lo.Le(Nat.add(c, Nat.add(Done.steps(Fixed.size(z), s, v, xs), m)), r), G(v)(m))))))))

# the turn y ended, and i is the next response
def Rest.next(y: Fs.Turn, +i: T.Bytes(), +m: Nat, G: (Fl.Step -> Nat -> Data)) -> Data:
  match y:
    case Fs.Turn.ask{_, +f}:
      G(Start(Some{f}, i))(m)
    case _:
      Unit

# r is enough from the start s of a turn on, when the host still has xs after the input of this turn
def Rest(xs: Bs(), +z: Fixed, +s: Fl.Step, +r: Nat) -> Data:
  match xs:
    case Nil{}:
      Costs(z, s, Nil{}, r, b => c => {c == Cap(Fixed.size(z), b) : Nat}, _ => _ => Unit)
    case Con{+i, +us}:
      Costs(z, s, Con{i, us}, r, b => c => {c == Cap(Fixed.size(z), b) : Nat}, v => m => Rest.next(Fs.Val.turn(v), i, m, s2 => m2 => Rest(us, z, s2, m2)))

# and after the turn y
def Rest.after(xs: Bs(), +z: Fixed, y: Fs.Turn, +r: Nat) -> Data:
  match xs y:
    case Con{+i, +us} Fs.Turn.ask{_, +f}:
      Rest(us, z, Start(Some{f}, i), r)
    case _ _:
      Unit

# from between two turns on: s is where the next one starts
def Rest.boots(o: Br.Says, xs: Bs(), +z: Fixed, +s: Fl.Step, +r: Nat) -> Data:
  match o xs:
    case Br.Says.gives{+y} +xs0:
      Rest.after(xs0, z, y, r)
    case Br.Says.wants{} Nil{}:
      Unit
    case Br.Says.wants{} Con{_, +us}:
      Rest(us, z, s, r)
    case Br.Says.has{} +xs0:
      Rest(xs0, z, s, r)

def Counts.place(p: Place, +z: Fixed, +s: Fl.Step, +xs: Bs(), +n: Nat) -> Data:
  match p:
    case Place.first{+o, +k, +c}:
      Gc.And(Hp.Ex(Nat, r => Gc.And(Lo.Le(Nat.add(k, r), n), Rest.boots(o, xs, z, s, r))), Hp.Ex(Nat, a => Gc.And({c == Some{a} : Maybe<&2, Nat>}, Lo.Le(Nat.add(k, a), n))))
    case Place.boots{+o, +k}:
      Hp.Ex(Nat, r => Gc.And(Lo.Le(Nat.add(k, r), n), Rest.boots(o, xs, z, s, r)))
    case Place.works{+c0}:
      Costs(z, s, xs, n, _ => c => {c0 == Some{c} : Maybe<&2, Nat>}, v => m => Rest.after(xs, z, Fs.Val.turn(v), m))

# left is right: at most so many dispatches come
def Counts(left: Maybe<&2, Nat>, +p: Place, +z: Fixed, +s: Fl.Step, +xs: Bs()) -> Data:
  match left:
    case Some{+n}:
      Counts.place(p, z, s, xs, n)
    case None{}:
      Unit

# What holds
# ----------

def Pos.at(w: Pos) -> Place:
  match w:
    case Pos{p, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      p

# with a free driver each input is shorter than 2^32: else the run ends for want of memory
def Inputs.fit(xs: Bs()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And({Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == True{} : Bool}, Inputs.fit(rest))

def Free.fit(free: Bool, +xs: Bs()) -> Data:
  match free:
    case True{}:
      Inputs.fit(xs)
    case False{}:
      Unit

def Place.holds(p: Place, said: Bool, +z: Fixed, +w: Pos, +bs: Mm.Buffers) -> Type:
  match p:
    case Place.first{o, k, c}:
      First(said, k, c, Fixed.driver(z), o, z, Pos.s(w), Pos.xs(w), bs)
    case Place.boots{+o, +k}:
      Br.Boots(said, k, Fixed.driver(z), o, Pos.turn(z, w), Pos.xs(w), bs) & Sized(Fixed.two(z), Fixed.most(z), Mm.Buffers.settle(bs))
    case Place.works{+c}:
      Work(z, Pos.turn(z, w), bs, c) & Gc.And(Sized(Fixed.two(z), Fixed.most(z), Mm.Buffers.settle(bs)), Gc.And(Asks(said, Fixed.two(z), Run.free(Fixed.run(z)), Mm.Buffers.settle(bs)), Room(Run.free(Fixed.run(z)), Pos.turn(z, w), Mm.Buffers.settle(bs))))

# WHAT HOLDS OF THE BUFFERS bs. said: the host has answered, and the next dispatch may begin. Else a dispatch just ended
def Held(said: Bool, +z: Fixed, +w: Pos, +bs: Mm.Buffers) -> Type:
  Place.holds(Pos.at(w), said, z, w, bs) & Gc.And(Where(z, w), Gc.And(Gc.And(Fixed.fine(z), Free.fit(Run.free(Fixed.run(z)), Pos.xs(w))), Gc.And(Gc.And(Pos.few(w), S.Control.is(Mm.Buffers.settle(bs), 1, Place.module(Pos.at(w)))),
    Counts(Pos.left(w), Pos.at(w), z, Pos.s(w), Pos.xs(w)))))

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
  Held(True{}, z, w, On.Fresh(bs, Sv.Spirv.turn(ts))) & Gc.And({x == Goes(z, w, order, ts, gs, bs) : Sv.Spirv.Next}, Grants(Run.free(Fixed.run(z)), gs))

# the invariant of lanes_loop.bend
def Inv(+z: Fixed, +h: Sv.Spirv.Host, +b: Nat, +w: Pos, +x: Sv.Spirv.Next) -> Type:
  Gc.And({h == Fixed.host(z) : Sv.Spirv.Host}, {b == Fixed.b(z) : Nat}) & Sigma<List<&2, Nat>, order => Sigma<Rounds(), ts => Sigma<Grows(), gs => Sigma<Mm.Buffers, bs => Ready(z, w, order, ts, gs, bs, x)>>>>

# AFTER A DISPATCH: it ended, with the buffers ds, and what holds then holds of a place with one dispatch fewer to go
def Dispatched(+z: Fixed, +w: Pos, +order: List<&2, Nat>, +ts: Rounds(), +gs: Grows(), +x: Sv.Spirv.Next) -> Type:
  Sigma<Ln.Code, c => Sigma<Mm.Buffers, u => Sigma<Pos, v => On.Served(Fixed.b(z), Fixed.host(z), c, u, x, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, Pos.xs(w), Pos.qs(w)) & Held(False{}, z, v, u) &
    Gc.And(Fewer(Pos.left(w), Pos.left(v)), Gc.And({Pos.xs(v) == Pos.xs(w) : Bs()}, {Pos.qs(v) == Pos.qs(w) : Bs()}))>>>

# LAW: a dispatch, in each of the three places
def Dispatch.law() -> Type:
  @+z: Fixed -> @+w: Pos -> @+order: List<&2, Nat> -> @+ts: Rounds() -> @+gs: Grows() -> @+bs: Mm.Buffers -> Held(True{}, z, w, On.Fresh(bs, Sv.Spirv.turn(ts))) ->
    Dispatched(z, w, order, ts, gs, Goes(z, w, order, ts, gs, bs))

# what the host does with the buffers ds of a dispatch that ended
def Serves(+z: Fixed, +w: Pos, +order: List<&2, Nat>, +ts: Rounds(), +gs: Grows(), +ds: Mm.Buffers) -> Sv.Spirv.Next:
  Sv.Spirv.serve(Sv.Spirv.control(ds, 0), Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, Pos.xs(w), Pos.qs(w))

# the run ended well, or the next dispatch begins, and as many are left as before
def Hosted(+z: Fixed, +w: Pos, +y: Sv.Spirv.Next) -> Type:
  Sigma<Oc.Outcome, o => {y == Sv.Spirv.Next.end{o} : Sv.Spirv.Next} & R.Good(Fixed.run(z), o)> |
    Sigma<Pos, v => Gc.And({Pos.left(v) == Pos.left(w) : Maybe<&2, Nat>}, {Lo.Next.is_go(y) == True{} : Bool}) & Sigma<List<&2, Nat>, order => Sigma<Rounds(), ts => Sigma<Grows(), gs => Sigma<Mm.Buffers, bs => Ready(z, v, order, ts, gs, bs, y)>>>>>

def Good(+z: Fixed, +o: Oc.Outcome) -> Type:
  R.Good(Fixed.run(z), o)

# or the first module goes on alone for ever, as the host has no memory for more lanes: then the proof for one lane says all of it. It takes as many dispatches as are left
def Hosted.any(+z: Fixed, +w: Pos, +y: Sv.Spirv.Next) -> Type:
  Either<Hosted(z, w, y), Lo.Known(~Fixed, ~Pos, ~Left, ~Good, z, Fixed.host(z), Fixed.b(z), w, y)>

# LAW: the host after a dispatch, in each of the three places
def Host.law() -> Type:
  @+z: Fixed -> @+w: Pos -> @+order: List<&2, Nat> -> @+ts: Rounds() -> @+gs: Grows() -> @+ds: Mm.Buffers -> Grants(Run.free(Fixed.run(z)), gs) -> Held(False{}, z, w, Mm.Buffers.settle(ds)) -> Hosted.any(z, w, Serves(z, w, order, ts, gs, ds))
