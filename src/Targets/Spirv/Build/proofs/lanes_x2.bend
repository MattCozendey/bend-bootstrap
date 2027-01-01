# X2: all dispatches of a run
# ===========================
#
# The invariant of lanes_loop.bend for the module with lanes, and a step of it from named premises. A place of the run is one of three:
#   first   the module that every program starts with (Wait.shader), with one lane, as long as the driver says that the other one is not ready. Its state: lanesorder, lanesslice
#   boots   one lane between the last call of a turn and the first call of the next one, or at the start: lanes_boots.bend of lanesorder. The word says how far it is with the host
#   works   all lanes at work for a turn: N.State of lanes_now.bend, with what the first lane asks the host for
# A step is a dispatch (Dispatch.law) and what the host does after it (Host.law): lanes_x2_step.bend. Each is a law for all three places here; the texts that the other tracks prove are in lanes_x2_laws.bend.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Sn
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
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
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../../../Compiler/Naive/turns.bend as Nw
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
import ./lanes_solo.bend as So
import ./lanes_first.bend as Fi
import ./lanes_solo_first.bend as Fst
import ./lanes_solo_on.bend as Son
import ./lanes_solo_host.bend as Sh
import ../../Machine/proofs/host/may.bend as May
import ./lanes_offer_real.bend as Of
import ../../Machine/proofs/wait.bend as Wa
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/once.bend as Oe
import ./lanes_four.bend as R
import ./lanes_loop.bend as Lo
import ./lanes_host_starts.bend as Hs
import ./lanes_linked_prog.bend as Lp
import ./lanes_done_steps.bend as Dn
import ./lanes_bound.bend as Bo
import ./lanes_x2_enough.bend as En
import ./lanes_rank.bend as Rk
import ./lanes_most_turns.bend as Tn
import ./lanes_went.bend as We
import ../../Model/proofs/up.bend as Up
import ./lanes_control_zero.bend as Ze

def Bs() -> Data:
  List<&2, T.Bytes()>

def Rounds() -> Data:
  List<&2, Sv.Spirv.Round>

def Grows() -> Data:
  List<&2, Maybe<&2, Nat>>

# What does not change in a run
# -----------------------------

# What the compiler made of the program. g: the program as the lanes run it, with its layout and its marks. b: at most so many steps of the host in a dispatch. parts, code: the two modules and the words of the code
type Made is Data:
  Made{g: N.Prog, b: Nat, parts: List<&2, Sv.Spirv.Part>, code: List<&2, U32>}

# run: the program in Flow, the input, the responses, and whether the driver is free of limits. pages, groups: the size of the driver, as Size of ../../spec.bend: one number of steps has to do for all drivers of a size. lim: the limit of the memory that the state of the lanes says (N.Turn has it in its Fix): none with a driver that has limits
type Fixed is Data:
  Fixed{run: R.Run, m: Made, pages: Word(64n), groups: Word(16n), lim: Gc.Lim}

def Made.g(m: Made) -> N.Prog:
  match m:
    case Made{g, _, _, _}:
      g

def Made.b(m: Made) -> Nat:
  match m:
    case Made{_, b, _, _}:
      b

def Made.parts(m: Made) -> List<&2, Sv.Spirv.Part>:
  match m:
    case Made{_, _, ps, _}:
      ps

def Made.code(m: Made) -> List<&2, U32>:
  match m:
    case Made{_, _, _, ws}:
      ws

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

def Fixed.run(z: Fixed) -> R.Run:
  match z:
    case Fixed{r, _, _, _, _}:
      r

def Fixed.m(z: Fixed) -> Made:
  match z:
    case Fixed{_, m, _, _, _}:
      m

def Fixed.g(z: Fixed) -> N.Prog:
  Made.g(Fixed.m(z))

def Fixed.b(z: Fixed) -> Nat:
  Made.b(Fixed.m(z))

# the most pages of a buffer
def Fixed.most(z: Fixed) -> U32:
  match z:
    case Fixed{_, _, pages, _, _}:
      Sv.Spirv.most(pages)

def Fixed.pages(z: Fixed) -> Word(64n):
  match z:
    case Fixed{_, _, pages, _, _}:
      pages

def Fixed.lim(z: Fixed) -> Gc.Lim:
  match z:
    case Fixed{_, _, _, _, lim}:
      lim

def Fix.of(q: Fs.Prog, y: Rt.Layout, lim: Gc.Lim, max: Nat) -> Ss.Fix:
  match q:
    case Fs.Prog{st, ps}:
      Ss.Fix{y, lim, max, st, ps}

def Fixed.x(+z: Fixed) -> Ss.Fix:
  Fix.of(Run.q(Fixed.run(z)), N.Prog.layout(Fixed.g(z)), Fixed.lim(z), U32.to_nat(Fixed.most(z)))

# how many lanes a dispatch has when the driver says nothing
def Fixed.groups(z: Fixed) -> U32:
  match z:
    case Fixed{_, _, _, k, _}:
      U32.inc(U32{Sd.Word.pad(16n, 16n, k)})

def Fixed.host(+z: Fixed) -> Sv.Spirv.Host:
  Sv.Spirv.Host{Made.parts(Fixed.m(z)), Fixed.groups(z), Fixed.most(z)}

def Fixed.blocks(z: Fixed) -> S.Blocks():
  N.Prog.blocks(Fixed.g(z))

# A place of the run
# ------------------

# Br.Says says how far the first lane is with the host. gives: the turn ended with y, and the host does not have it yet. wants: the host has it, or there was no turn yet, and the program asks for the input or the
# next response. has: it took that, and is on its way to the first call. k: so many steps of Br.Road are left. In the first module c is how many dispatches the whole rest takes if it stays there to the end. In works c: at most so many dispatches until the turn is over, when that is known
type Place is Data:
  Place.first{o: Br.Says, c: Maybe<&2, Nat>}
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
        case Place.first{o, _}:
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

# m is what Build/group.bend makes of the program q: Wait.shader and Group.shader, as the model takes them, and the code
def Built(+m: Made, +q: Fs.Prog) -> Data:
  Hp.Ex(Sv.Spirv.Part, a => Hp.Ex(Sv.Spirv.Part, b => Gc.And(Gc.And({Sv.Spirv.part(G.Wait.words()) == Some{a} : Maybe<&2, Sv.Spirv.Part>}, Gc.And({Sv.Spirv.part(G.Group.words()) == Some{b} : Maybe<&2, Sv.Spirv.Part>}, {Made.parts(m) == [a, b] : List<&2, Sv.Spirv.Part>})),
    Gc.And(Hs.Enough(Made.b(m)), Gc.And({N.Prog.layout(Made.g(m)) == Tune.layout() : Rt.Layout}, Lp.Linked(Made.g(m), Made.code(m), q))))))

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

# the program that the lanes run: that of the book, with its blocks joined (../../../../Compiler/Select/proofs/join_spec.bend). A run of the one says what a run of the other says (join_turns.bend)
def Joined(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Fs.Prog:
  Js.Prog.join(~Tune.limits(), R.Prog(n, ds, hs))

# the turn of k on j, which ends in p steps: at most l words live where a block ends, and the input asks for at most m words
def Live.turn(+p: Nat, +bs: S.Blocks(), +k: F.Fn(), +j: T.Bytes(), +l: Nat, +m: Nat) -> Data:
  Gc.And(Gc.Le(Fs.Turn.words(p, bs, k, j), l), Gc.Le(Fs.Input.room(j), m))

# the same for each turn that starts after one that ended with y. An answer that no turn takes does not count: it may have any size
def Live.next(rs: Bs(), y: Fs.Turn, +p: Nat, +bs: S.Blocks(), +l: Nat, +m: Nat) -> Data:
  match rs y:
    case Con{+x, rest} Fs.Turn.ask{_, +f}:
      Gc.And(Live.turn(p, bs, Some{f}, x, l, m), Live.next(rest, F.Turn(p, bs, Some{f}, x), p, bs, l, m))
    case _ _:
      Unit

# in each turn of the session at most l words live, and no block and no input asks for more than m
def Lives(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +l: Nat, +m: Nat) -> Data:
  Gc.And(Gc.Le(Fs.Blocks.room(Fs.Prog.blocks(q)), m), Hp.Ex(Nat, p => Hp.Ex(Sn.Session.Trace, tr => Gc.And({Fs.Flow.run(p, q, i, rs) == Nw.Trace.end(tr) : Nt.End},
    Gc.And(Live.turn(p, Fs.Prog.blocks(q), None{}, i, l, m), Live.next(rs, F.Turn(p, Fs.Prog.blocks(q), None{}, i), p, Fs.Prog.blocks(q), l, m))))))

# the limit that the state says: none with a driver that has limits. Else the memory is enough for it, and the program stays in it. Bounds has some words more, for the roots of a collection. 16 pages of the most stay free: pages that the program did not ask for may come, and then an open driver refuses a request that was counted before (`grows` of lanes_x2_reserve.bend)
def Limited(free: Bool, +lim: Gc.Lim, +q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +pages: Word(64n)) -> Data:
  match free:
    case True{}:
      Hp.Ex(Nat, l => Hp.Ex(Nat, m => Gc.And({lim == Rm.Bounds(l, m) : Gc.Lim}, Gc.And(Gc.And(Gc.Lim.grants(Tune.layout(), lim, U32.to_nat(Sv.Spirv.most(pages)), Nil{}), Bo.Leaves(lim, U32.to_nat(Sv.Spirv.most(pages)))), Lives(q, i, rs, l, m)))))
    case False{}:
      {lim == Gc.Lim.none{} : Gc.Lim}

# the program is what the compiler makes of a book that is not too large (is_ok), and a driver that is free has memory enough
def Source(r: R.Run, +pages: Word(64n), +lim: Gc.Lim) -> Data:
  match r:
    case R.Run{+q, +i, +rs, +free}:
      Hp.Ex(Nat, n => Hp.Ex(List<&2, Bk.Def>, ds => Hp.Ex(List<&2, Nt.Home>, hs => Gc.And(Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), Gc.And({Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, Gc.And({q == Joined(n, ds, hs) : Fs.Prog}, Gc.And(Ample.if(free, ds, i, rs, pages), Limited(free, lim, q, i, rs, pages))))))))

# what is true of the program, whatever the run is. Bodies.bytes.in of ../group.bend gives many lanes only to code whose largest function has at most 256 values, and a register has two words
def Made.fine(+m: Made, +q: Fs.Prog) -> Data:
  Gc.And({Fs.Prog.blocks(q) == N.Prog.blocks(Made.g(m)) : S.Blocks()}, Gc.And(Gc.Le(N.Prog.two(Made.g(m)), 512n), Built(m, q)))

def Fixed.source(z: Fixed) -> Data:
  match z:
    case Fixed{+r, _, +pages, _, +lim}:
      Source(r, pages, lim)

# what is true of the program and of the host in the whole run. An address has 32 bits, so a buffer has fewer than 2^16 pages
def Fixed.fine(+z: Fixed) -> Data:
  Gc.And(Made.fine(Fixed.m(z), Run.q(Fixed.run(z))), Gc.And(S.Yes(U32.is_lt(Fixed.most(z), 65536)), Fixed.source(z)))

# a driver that is free refuses no pages
def Grants(free: Bool, +gs: Grows()) -> Data:
  match free:
    case True{}:
      {Sv.Spirv.grants(gs) == True{} : Bool}
    case False{}:
      Unit

# The first module
# ----------------
#
# One lane runs the program there, as the machine of today does (../../Machine/proofs/wait.bend): m is what that machine has in the place of bs. The module asks for the other one after each eighth dispatch, and the driver may say
# each time that it is not ready. So First is a state at any point of the session, also behind the first call of a turn, and a run may stay in it to its end. It says two things: how the whole rest ends when the module
# never changes (Rest.one), and where the program is, for the change (Middle)

# what the machine of today does next: the next dispatch, or the host's answer to the last one
def One.next(said: Bool, +m: Mm.Buffers, +r: Md.Rest, +most: U32) -> Md.Cfg:
  match said:
    case True{}:
      Md.Next(m, r)
    case False{}:
      Md.Serve(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), r, most)

def One.fine(c: Md.Cfg, +z: Fixed) -> Type:
  match c:
    case Md.Cfg.on{_, _, _, _}:
      Unit
    case Md.Cfg.end{+o}:
      R.Good(Fixed.run(z), o)
    case Md.Cfg.bad{}:
      Empty

def Cfg.is_end(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.end{_}:
      True{}
    case _:
      False{}

# p turns are enough when c is known
def One.stops(c: Maybe<&2, Nat>, +p: Nat, +x: Md.Cfg, +most: U32) -> Data:
  match c:
    case Some{_}:
      {Cfg.is_end(Md.Steps(p, x, most)) == True{} : Bool}
    case None{}:
      Unit

# whatever the driver does from here on, that machine ends as Flow does, or is not at its end; with c it is at its end after p turns; and no turn writes a word of control that is not its own, so the count of the dispatches is right
# (Touches.are_fine of ../../Machine/proofs/wait.bend). The state does not say this: it follows from Way, as often as one wants (lanes_x2_rest.bend)
def Rest.one(+said: Bool, +c: Maybe<&2, Nat>, +p: Nat, +z: Fixed, +xs: Bs(), +qs: Bs(), +m: Mm.Buffers) -> Type:
  @+ts: Rounds() -> @+gs: Grows() -> Grants(Run.free(Fixed.run(z)), gs) ->
    (@+f: Nat -> One.fine(Md.Steps(f, One.next(said, m, Md.Rest{ts, gs, xs, qs}, Fixed.most(z)), Fixed.most(z)), z)) & One.stops(c, p, One.next(said, m, Md.Rest{ts, gs, xs, qs}, Fixed.most(z)), Fixed.most(z)) &
      (@+f: Nat -> {May.Steps.may(f, One.next(said, m, Md.Rest{ts, gs, xs, qs}, Fixed.most(z)), Fixed.most(z)) == True{} : Bool})

# What happened so far
# --------------------
#
# What the host is asked for. pages: x is its answer
type Asking is Data:
  Asking.none{}
  Asking.input{}
  Asking.said{}
  Asking.pages{x: Maybe<&2, Nat>}

# the status that says so
def Asking.status(k: Asking) -> U32:
  match k:
    case Asking.none{}:
      0
    case Asking.input{}:
      1
    case Asking.said{}:
      3
    case Asking.pages{_}:
      4

# A hop: a dispatch of 1 + t turns on the buffers m, where the machine ends with the variables ws; or the answer of the host to the buffers u, when it still had xs, and the requests were qs
type Hop is Data:
  Hop.ran{t: Nat, m: Mm.Buffers, ws: List<&2, U32>}
  Hop.host{k: Asking, u: Mm.Buffers, xs: Bs(), qs: Bs()}

def Hops() -> Data:
  List<&2, Hop>

# what the host has after an answer that the next dispatch follows
type Told is Data:
  Told{m: Mm.Buffers, xs: Bs(), qs: Bs()}

def Told.with(m: Maybe<&2, Mm.Buffers>, +xs: Bs(), +qs: Bs()) -> Maybe<&2, Told>:
  match m:
    case Some{+d}:
      Some{Told{d, xs, qs}}
    case None{}:
      None{}

def Told.input(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: T.Bytes(), +xs: Bs(), +qs: Bs()) -> Maybe<&2, Told>:
  match ok:
    case True{}:
      Told.with(Sv.Spirv.put(m, a, n, x), Bool.pick(Bs(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs)
    case False{}:
      None{}

def Told.ask(x: Maybe<&2, T.Bytes()>, +m: Mm.Buffers, +xs: Bs(), +qs: Bs()) -> Maybe<&2, Told>:
  match x:
    case Some{+y}:
      Some{Told{m, xs, Con{y, qs}}}
    case None{}:
      None{}

# the words 3 and 4 of control are a and n
def Answer(k: Asking, +m: Mm.Buffers, +a: U32, +n: U32, xs: Bs(), +qs: Bs(), +most: U32) -> Maybe<&2, Told>:
  match k xs:
    case Asking.none{} +ys:
      Some{Told{m, ys, qs}}
    case Asking.input{} Con{+x, +ys}:
      Told.input(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, ys, qs)
    case Asking.input{} Nil{}:
      None{}
    case Asking.said{} +ys:
      Told.ask(Sv.Spirv.said(m, a, n), m, ys, qs)
    case Asking.pages{+x} +ys:
      Told.with(Md.Granted(m, a, n, x, most), ys, qs)

def Served(+k: Asking, +u: Mm.Buffers, +xs: Bs(), +qs: Bs(), +most: U32) -> Maybe<&2, Told>:
  Answer(k, u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), xs, qs, most)

# the grows before the answer, when gs are those behind it
def Asking.grows(k: Asking, +gs: Grows()) -> Grows():
  match k:
    case Asking.none{}:
      gs
    case Asking.input{}:
      gs
    case Asking.said{}:
      gs
    case Asking.pages{+x}:
      Con{x, gs}

# the last hop comes first
def Way(hs: Hops(), said: Bool, +z: Fixed, +m: Mm.Buffers, +xs: Bs(), +qs: Bs()) -> Data:
  match hs said:
    case Nil{} True{}:
      Gc.And({m == Sv.Spirv.first(Made.code(Fixed.m(z))) : Mm.Buffers}, Gc.And({xs == Con{Run.i(Fixed.run(z)), Run.rs(Fixed.run(z))} : Bs()}, {qs == Nil{} : Bs()}))
    case Con{Hop.ran{+t, +m0, +ws}, +hs1} False{}:
      Gc.And(Way(hs1, True{}, z, m0, xs, qs), Gc.And({Sv.Spirv.control(m0, 1) == 0 : U32}, Oe.EndsIn(m0, t, ws, m)))
    case Con{Hop.host{+k, +u, +xs0, +qs0}, +hs1} True{}:
      Gc.And(Way(hs1, False{}, z, u, xs0, qs0), Gc.And(Grants(Run.free(Fixed.run(z)), Asking.grows(k, Nil{})), Gc.And({Sv.Spirv.control(u, 0) == Asking.status(k) : U32}, {Served(k, u, xs0, qs0, Fixed.most(z)) == Some{Told{m, xs, qs}} : Maybe<&2, Told>})))
    case _ _:
      {True{} == False{} : Bool}

# how many steps the machine took
def Way.steps(hs: Hops()) -> Nat:
  match hs:
    case Nil{}:
      0n
    case Con{Hop.ran{+t, +m, _}, hs1}:
      Nat.add(Way.steps(hs1), 1n+Oe.Long(m, t))
    case Con{Hop.host{_, _, _, _}, hs1}:
      Way.steps(hs1)

def Pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      k

# what is left of n behind f steps
def Less(f: Nat, n: Nat) -> Nat:
  match f:
    case 0n:
      n
    case 1n+g:
      Less(g, Pred(n))

# n turns are enough from the start on
def Fixed.enough(+z: Fixed, +c: Maybe<&2, Nat>, +n: Nat) -> Data:
  En.Enough(Run.free(Fixed.run(z)), c, Run.q(Fixed.run(z)), Run.i(Fixed.run(z)), Run.rs(Fixed.run(z)), Fixed.pages(z), n)

# the host has given control a slice for each lane: only then the first module asks for the other one
def Wide(+m: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(Wa.Has(m, G.Wait.wide(), x), {U32.is_eq(x, 0) == False{} : Bool}))

# what the host said to a question: whether the other module is ready. b: it is, and that module comes after the next dispatch
def Word.said(a: Bool, +b: Bool, +bs: Mm.Buffers) -> Data:
  match a:
    case True{}:
      Gc.Alt(Wa.Has(bs, 4, 0), Gc.And(Wa.Has(bs, 4, 1), {b == True{} : Bool}))
    case False{}:
      Unit

# after a dispatch: a question, or the other module comes next (b), or neither. The one that asks goes on itself (word 1)
def Word.next(+b: Bool, +bs: Mm.Buffers, +m: Mm.Buffers, +size: Nat) -> Data:
  Gc.Alt(Gc.And(Wa.Asked(bs, m, size), Gc.And(Wide(m), Wa.Has(bs, 1, 0))), Gc.And(Gc.And(Wa.Like(bs, m, size, Wa.Asks()), Wa.Has(bs, G.Wait.asked(), 0)), Gc.Alt(Wa.Has(bs, 1, 0), Gc.And(Wa.Has(bs, 1, 1), {b == True{} : Bool}))))

# the size of control: at least the 64 words of a question, and whole pages
def Whole.pages(+size: Nat) -> Data:
  Gc.And(Wa.Room(size), Up.Paged(Gr.U(size)))

# bs, without marks, against m. Before a dispatch the host has cleared the status and said how many turns come: n, less 1
def One.near(said: Bool, +b: Bool, +bs: Mm.Buffers, +m: Mm.Buffers) -> Data:
  match said:
    case True{}:
      Hp.Ex(Nat, size => Gc.And(Whole.pages(size), Hp.Ex(Nat, n => Hp.Ex(Bool, a => Gc.And(Wa.Start(bs, Md.Ready(m, n), size, a), Word.said(a, b, bs))))))
    case False{}:
      Hp.Ex(Nat, size => Gc.And(Whole.pages(size), Word.next(b, bs, m, size)))

# and in both the words behind the end of control are 0, so a longer control has 0 there
def One.like(+said: Bool, +b: Bool, +bs: Mm.Buffers, +m: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ze.Zeros(bs), Ze.Zeros(m)), One.near(said, b, bs, m))

# p turns and k steps are not more than c. Each dispatch takes one of both at least
def Under(c: Maybe<&2, Nat>, +p: Nat, +k: Nat) -> Data:
  match c:
    case Some{+a}:
      Lo.Le(Nat.add(p, k), a)
    case None{}:
      Unit

def Nonzero(+x: U32) -> Bool:
  Bool.not(U32.is_eq(x, 0))

# the status, and whether the words of a question stay (keep of lanes_boots.bend). Without an answer yet they stay when there is a question
def Kept.by(said: Bool, +keep: Bool, +v: Mm.Buffers) -> Data:
  match said:
    case True{}:
      S.Control.is(v, 0, 0)
    case False{}:
      {keep == Nonzero(Sv.Spirv.control(v, 0)) : Bool}

def Blank.if(start: Bool, +n: Nat, +lo: Nat, +m: Mm.Buffers) -> Data:
  match start:
    case True{}:
      Fi.Blank(n, lo, m)
    case False{}:
      Unit

# the words of control behind the machine of the first lane are 0, as many as there are. Control has one page from the start on, so all registers. start: before the first call of the first turn; later no lane begins without the slices, and nobody asks for these words
def Blanks(+start: Bool, +g: N.Prog, +m: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(m, 0) == Some{n} : Maybe<&2, U32>}, Gc.And(Gc.Le(128n, U32.to_nat(n)), Blank.if(start, U32.to_nat(n), Sl.Slice.links(N.Prog.two(g)), m))))

# control has a slice for each lane, the counts behind them, and nothing behind the machines
def Slices(+two: Nat, +m: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Hp.Ex(U32, n => Fi.Fine(m, two, n)), So.Sliced(two, m)), Fi.Behind(m, two))

# control has the slices of all lanes, and the words behind the machine of each are 0; or the driver refused the slices, and the program stays in the first module (so not b). Control has its first page then
def Unused(+b: Bool, +g: N.Prog, +m: Mm.Buffers) -> Data:
  Gc.Alt(Slices(N.Prog.two(g), m), Gc.And(Gc.And(S.Control.is(m, G.Wait.wide(), 0), {b == False{} : Bool}), Blanks(False{}, g, m)))

# the first lane goes on with the registers x. It finds them in control; or it is the first dispatch of all, where the word of the frame is 0 and the machine has its own first values (Machine.resume of ../../Machine/impl.bend): then the start of the dispatch gives x
def Wakes(said: Bool, +x: S.Cpu, +two: Nat, +m: Mm.Buffers) -> Data:
  match said:
    case True{}:
      Gc.Alt(S.Cpu.saved(x, m), Hp.Ex(U32, n => Gc.And(S.Control.is(m, 2, n), {Md.Load(m) == Some{Me.St{Fst.Vs(x, two, n), m}} : Maybe<&2, Me.St>})))
    case False{}:
      S.Cpu.saved(x, m)

# control has the slices of all lanes: as Body and Asked of lanes_solo_host.bend
def Ahead.way(said: Bool, +k: Nat, +d: Br.Driver, +o: Br.Says, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +xs: Bs(), +m: Mm.Buffers) -> Type:
  match said:
    case True{}:
      Sh.Body(k, o, d, g, q, s, 0, 0, 1n, xs, m)
    case False{}:
      Sh.Asked(k, d, o, g, q, s, 0, 1n, xs, m)

# control is as the program of one lane has it, and has no slices for all lanes yet
def Ahead.early(+said: Bool, +b: Bool, +k: Nat, +d: Br.Driver, +o: Br.Says, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +xs: Bs(), +m: Mm.Buffers) -> Type:
  Sigma<S.Cpu, x => Sigma<Bool, keep => Sigma<Bool, start => Gc.And(Gc.And(Gc.And(S.Control.is(m, G.Wait.wide(), 0), {b == False{} : Bool}), Gc.And(Wakes(said, x, N.Prog.two(g), m), Kept.by(said, keep, m))), Gc.And(Br.Kept(keep, m), Gc.And(So.Early.count(m), Blanks(start, g, m)))) & So.Early(k, start, d, g, q, s, keep, o, xs, x, m)>>>

# before the first call of the turn at s: the first lane is on a Way, or control has no slices for all lanes yet. Then the module does not change, and the host may never give them; when it does, a Way begins
def Ahead(+said: Bool, +b: Bool, +k: Nat, +z: Fixed, +o: Br.Says, +s: Fl.Step, +xs: Bs(), +m: Mm.Buffers) -> Type:
  Either<(Slices(N.Prog.two(Fixed.g(z)), m) & Ahead.way(said, k, Fixed.driver(z), o, Fixed.g(z), Fixed.x(z), s, xs, m)), Ahead.early(said, b, k, Fixed.driver(z), o, Fixed.g(z), Fixed.x(z), s, xs, m)>

# behind a call of the turn at s, as lanes_solo_on.bend has it: Waits when the host has answered, and Halts when a dispatch ended. No lane but the first one did anything: `first` of lanes_first.bend begins the module of many lanes here
def Behind(said: Bool, +b: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +m: Mm.Buffers) -> Data:
  match said:
    case True{}:
      Gc.And(Son.Waits(g, q, s, m), Unused(b, g, m))
    case False{}:
      Gc.And(Son.Halts(g, q, s, m, m), Unused(b, g, m))

def Middle(+said: Bool, +b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +z: Fixed, +o: Br.Says, +s: Fl.Step, +xs: Bs(), +m: Mm.Buffers) -> Type:
  Either<(Sigma<Nat, k => Under(c, p, k) & Ahead(said, b, k, z, o, s, xs, m)>), (Gc.And(Under(c, p, 0n), {o == Br.Says.has{} : Br.Says}) & Behind(said, b, Fixed.g(z), Fixed.x(z), s, m))>

# the code is that of the start: nobody writes buffer 3
def Coded(+z: Fixed, +bs: Mm.Buffers) -> Data:
  {Mm.Buffers.at(bs, 3) == Mm.Buffers.at(Sv.Spirv.first(Made.code(Fixed.m(z))), 3) : Maybe<&2, Mm.Buffer>}

# m as the first lane finds it: for the next dispatch the host clears the status, and writes how many turns come: n, less 1
def Opened(said: Bool, +m: Mm.Buffers, +n: Nat) -> Mm.Buffers:
  match said:
    case True{}:
      Md.Ready(m, n)
    case False{}:
      m

# how the first module came to m, and what is left of the n turns that are enough from the start on
def Came(+said: Bool, +c: Maybe<&2, Nat>, +n: Nat, +hs: Hops(), +z: Fixed, +xs: Bs(), +qs: Bs(), +m: Mm.Buffers) -> Data:
  Gc.And(Fixed.enough(z, c, n), Way(hs, said, z, m, xs, qs))

# THE STATE OF THE FIRST MODULE between two dispatches. said: the host has answered. c: with c the whole rest is done after Less(steps, n) turns, if it stays here. b: the module of many lanes comes next
def First(+said: Bool, +c: Maybe<&2, Nat>, +o: Br.Says, +z: Fixed, +s: Fl.Step, +xs: Bs(), +qs: Bs(), +bs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, m => Sigma<Bool, b => One.like(said, b, Mm.Buffers.settle(bs), m) & Coded(z, m) & Sigma<Nat, n => Sigma<Hops(), hs => Came(said, c, n, hs, z, xs, qs, m) &
    (@+t: Nat -> Middle(said, b, c, Less(Way.steps(hs), n), z, o, s, xs, Opened(said, m, t)))>>>>

# What a number of dispatches may depend on: the program, the most pages of a buffer, and how many words the code has. One number has to do for all drivers of a size, so nothing of their choices is here, and not how many lanes they start
type Size is Data:
  Size{g: N.Prog, x: Ss.Fix, most: U32, code: U32}

def Fixed.size(+z: Fixed) -> Size:
  Size{Fixed.g(z), Fixed.x(z), Fixed.most(z), U32.from_nat(List.length(&2, U32, Made.code(Fixed.m(z))))}

# the most steps of the machine that one call takes: Most of lanes_most_turns.bend, for a number of words that no buffer exceeds. It is one number for all programs
def Words.of(h: Hp.Ex(Nat, t => Tn.Big(t))) -> Nat:
  match h:
    case (+t, _):
      t

def Words.most() -> Nat:
  Words.of(Tn.big())

def Calls() -> Nat:
  Tn.Most(Words.most())

# at most n dispatches from here on until the turn is over, where a is what the lanes do. f: how far the first lane is in its call (N.Far), and Left says how many turns it has left
def Rank(+t: N.Turn, +a: S.All, +bs: Mm.Buffers, +n: Nat) -> Data:
  Hp.Ex(N.Far, f => Gc.And(N.Between.far(Some{f}, t, a, bs), Gc.And(We.Near(Calls(), f), Rk.Rank(t, We.Top(Calls()), a, We.Left(Calls(), f), bs, n))))

def Ranked(c: Maybe<&2, Nat>, +z: Fixed, +t: N.Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  match c:
    case Some{+n}:
      Rank(t, a, bs, n)
    case None{}:
      Unit

# how many dispatches a turn takes at most that ends in b steps of Flow
def Cap(+m: Size, +b: Nat) -> Nat:
  Rk.Cap(b, We.Top(Calls()))

# the number k of Br.Done.law, as a function. It counts the pages of the driver, and not if it is free
def Done.steps(m: Size, +s: Fl.Step, +v: Fl.Val, +xs: Bs()) -> Nat:
  match m:
    case Size{_, +x, +most, _}:
      Dn.Done.steps(x, Br.Driver{False{}, most}, v, xs)

# what the buffers have in the whole run: control has a slice for each lane that there can be, the code says how many registers there are, the memory and the arrays have whole pages, at most those of the driver, and the code is that of the start
def Sized(+z: Fixed, +bs: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, n => Gc.And({W.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, Gc.And({Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(Fixed.two(z))), N.Lanes.most()), U32.to_nat(n))))),
    Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(Fixed.two(z))} : Maybe<&2, U32>}, Gc.And(Gc.And(M.Whole(bs, 1), M.Whole(bs, 2)), Gc.And(Br.Pages.most(bs, Fixed.most(z)), Coded(z, bs)))))

def Turn.of(+z: Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{Fixed.g(z), Fixed.x(z), s, r, e, w}

def Pos.turn(+z: Fixed, w: Pos) -> N.Turn:
  match w:
    case Pos{_, _, _, _, _, _, _, s, _, _, odd, e, w0, _}:
      Turn.of(z, s, Bank(odd), e, w0)

# so many lanes may take part in a dispatch
def Lanes.fine(+w: Nat) -> Data:
  Gc.And(Gc.Le(1n, w), Gc.Le(w, N.Lanes.most()))

# the epoch may get one more, as Few of lanes_main.bend
def Pos.few(w: Pos) -> Data:
  match w:
    case Pos{_, _, _, _, _, _, _, _, _, _, _, e, w0, _}:
      Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), Lanes.fine(w0))

# which module runs next. After a dispatch of the first module One.like says it
def Place.control(p: Place, +said: Bool, +bs: Mm.Buffers) -> Data:
  match p said:
    case Place.first{_, _} True{}:
      S.Control.is(bs, 1, 0)
    case Place.first{_, _} False{}:
      Unit
    case Place.boots{_, _} _:
      S.Control.is(bs, 1, 1)
    case Place.works{_} _:
      S.Control.is(bs, 1, 1)

# the statuses of a turn at s that is not over. 5: it has no memory left, and the driver has limits. 6: it is stuck, and so is Flow
def Asked.by(+z: Fixed, +s: Fl.Step, +q: U32) -> Data:
  Gc.Alt({q == 0 : U32}, Gc.Alt({q == 4 : U32}, Gc.Alt(Gc.And({q == 5 : U32}, {Run.free(Fixed.run(z)) == False{} : Bool}), Gc.And({q == 6 : U32}, N.Stuck(Fixed.g(z), s)))))

# What the first lane left in control and in its slice for the host, once the dispatch is over and the turn at s is not: N.Question.now, and the status
def Asked(+z: Fixed, +s: Fl.Step, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Question.now(bs, Fixed.two(z)), Gc.And(Hp.Ex(U32, n => S.Control.is(bs, 4, n)), Hp.Ex(U32, q => Gc.And(S.Control.is(bs, 0, q), Asked.by(z, s, q)))))

# and what is true of these words when the next dispatch begins, or when one ended
def Asks(said: Bool, +z: Fixed, +s: Fl.Step, +bs: Mm.Buffers) -> Data:
  match said:
    case True{}:
      M.Answered(Fixed.two(z), bs)
    case False{}:
      Asked(z, s, bs)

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
    case Place.first{+o, +c}:
      Hp.Ex(Nat, a => Hp.Ex(Nat, r => Gc.And({c == Some{a} : Maybe<&2, Nat>}, Gc.And(Lo.Le(Nat.add(a, r), n), Rest.boots(o, xs, z, s, r)))))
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

# the buffers w that the host goes on with, for the status q: the same, or those with more pages
def Given(+q: U32, +bs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({q == 0 : U32}, {w == bs : Mm.Buffers}), Gc.And({q == 4 : U32}, {Sv.Spirv.grow(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), x, most) == Some{w} : Maybe<&2, Mm.Buffers>}))

def Turn.s(t: N.Turn) -> Fl.Step:
  match t:
    case N.Turn{_, _, s, _, _, _}:
      s

# HOW THE STATE CAME BEFORE A DISPATCH: u is what the last one left, with the same a, and the host of z answered. So a driver with all memory said no only to what is more than the most, and a run that needs no more than the limit has no end for want of memory (Memory.law of ./lanes_x2_laws.bend)
def Heard(said: Bool, +z: Fixed, +t: N.Turn, +a: S.All, +bs: Mm.Buffers) -> Data:
  match said:
    case False{}:
      Unit
    case True{}:
      Hp.Ex(Mm.Buffers, u => Hp.Ex(Maybe<&2, Nat>, x => Hp.Ex(Nat, n => Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(N.Between(t, a, Mm.Buffers.settle(u)), Asked(z, Turn.s(t), Mm.Buffers.settle(u))),
        Gc.And(Gc.And(Br.Driver.gives(Fixed.driver(z), x), Given(Sv.Spirv.control(u, 0), u, x, Fixed.most(z), v)), {bs == Mm.Buffers.settle(On.Fresh(v, n)) : Mm.Buffers}))))))

# the buffers as the state has them. Before a dispatch the host may have answered, and the first lane writes the count of the pages first of all (Started of ./lanes_now.bend)
def Opens.at(said: Bool, +z: Fixed, +bs: Mm.Buffers) -> Mm.Buffers:
  match said:
    case True{}:
      N.Started(Fixed.two(z), bs)
    case False{}:
      bs

# all lanes at work: N.State, and the rank of the same a
def Work(+said: Bool, +z: Fixed, +t: N.Turn, +bs: Mm.Buffers, +c: Maybe<&2, Nat>) -> Type:
  Sigma<S.All, a => N.Means(t, a) & Gc.And(Gc.And(N.Between(t, a, Opens.at(said, z, Mm.Buffers.settle(bs))), Ranked(c, z, t, a, Opens.at(said, z, Mm.Buffers.settle(bs)))), Heard(said, z, t, a, Mm.Buffers.settle(bs)))>

def Place.holds(p: Place, +said: Bool, +z: Fixed, +w: Pos, +bs: Mm.Buffers) -> Type:
  match p:
    case Place.first{+o, +c}:
      First(said, c, o, z, Pos.s(w), Pos.xs(w), Pos.qs(w), bs)
    case Place.boots{+o, +k}:
      Br.Boots(said, k, Fixed.driver(z), o, Pos.turn(z, w), Pos.xs(w), bs) & Sized(z, Mm.Buffers.settle(bs))
    case Place.works{+c}:
      Work(said, z, Pos.turn(z, w), bs, c) & Gc.And(Sized(z, Mm.Buffers.settle(bs)), Asks(said, z, Pos.s(w), Mm.Buffers.settle(bs)))

# WHAT HOLDS OF THE BUFFERS bs. said: the host has answered, and the next dispatch may begin. Else a dispatch just ended
def Held(+said: Bool, +z: Fixed, +w: Pos, +bs: Mm.Buffers) -> Type:
  Place.holds(Pos.at(w), said, z, w, bs) & Gc.And(Where(z, w), Gc.And(Fixed.fine(z), Gc.And(Gc.And(Pos.few(w), Place.control(Pos.at(w), said, Mm.Buffers.settle(bs))),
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

# or the first module goes on alone to the end, as the host has no memory for more lanes: then the proof for one lane may say all of it. It takes as many dispatches as are left
def Hosted.any(+z: Fixed, +w: Pos, +y: Sv.Spirv.Next) -> Type:
  Either<Hosted(z, w, y), Lo.Known(~Fixed, ~Pos, ~Left, ~Good, z, Fixed.host(z), Fixed.b(z), w, y)>

# LAW: the host after a dispatch, in each of the three places
def Host.law() -> Type:
  @+z: Fixed -> @+w: Pos -> @+order: List<&2, Nat> -> @+ts: Rounds() -> @+gs: Grows() -> @+ds: Mm.Buffers -> Grants(Run.free(Fixed.run(z)), gs) -> Held(False{}, z, w, Mm.Buffers.settle(ds)) -> Hosted.any(z, w, Serves(z, w, order, ts, gs, ds))
