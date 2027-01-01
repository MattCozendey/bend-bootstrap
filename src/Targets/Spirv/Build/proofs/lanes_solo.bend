# From the first module to the module of many lanes, before the first call
# =======================================================================
#
# A program with forks starts in Wait.shader of ../../Machine/group.bend, and the host changes the module after some dispatches, wherever the program is then. Has it made a call of this turn already, then the state is
# N.State (lanes_first.bend). Else it is Boots, and this file says why: Way is the Road (lanes_boots.bend) for both modules.
#   Way        at each step the turn is one of either module. After one of ../../Machine/impl.bend it is a Way again; after one of the lanes it is a Road, since no program goes back to the first module
#   switch     a Way, and only words that are 0 behind the machines, give Boots at the start of the first dispatch with many lanes
# A Way begins when control has a slice for each lane. Before that the start of the program asks for pages of control itself, which Way does not allow, and Wait.wide is still 0, so the module does not change.
# lanes_solo_host.bend: an answer of the host keeps a Way. lanes_solo_first.bend: a dispatch of the first module makes it shorter, or the first call comes. Open: that there is a Way once control has the slices.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_track.bend as Tk
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_control_zero.bend as Ze

# Between two steps
# -----------------

# As B.Near, but the words 46 to 49 may change: Wait.shader counts its dispatches there and keeps the words 4 and 5 while it asks, and no program reads them
def Near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>}, B.Same.size(v, u, 0)), Gc.And(Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1)))),
    Gc.And(Gc.And(S.Words.both(18n, v, 0, 16n, u, 0, 16n), Gc.And(S.Words.both(3n, v, 0, 35n, u, 0, 35n), Gc.And(S.Words.both(7n, v, 0, 39n, u, 0, 39n), S.Words.both(Nat.sub(Sl.Slice.links(two), 50n), v, 0, 50n, u, 0, 50n)))),
      Gc.And(Gc.And(B.Memory.pages(Unit, v, u), B.Pages.near(v, u, 38, 2)), Gc.And(Gc.And(S.Words.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n), u, 0, Nat.add(Sl.Slice.links(two), 96n)), {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Maybe<&2, U32>}),
        Gc.And(B.Memory.near(two, v, u), Gc.And({Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>})))))))

# The way
# -------

# the high half of an answer stays: no program of the link writes that register in the first module, so it is 0 from the start on
def Five(+u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {Me.Read(w, 0, 5) == Me.Read(u, 0, 5) : Maybe<&2, U32>}

def five(+u: Mm.Buffers, +w: Mm.Buffers, e: Five(u, w), h: S.Control.is(u, 5, 0)) -> S.Control.is(w, 5, 0):
  Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 5), Me.Read(u, 0, 5), Some{0}, e, h)

# a turn of the first module. It writes none of the words behind the machine
def Way.turn(-P: B.Later(), +two: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  @+i: U32 -> @+vs: B.Vars() -> B.Runs(vs, two, z, i) ->
    Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q =>
      Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, Gc.And(B.Ran(ws, two, y, i, q),
        Gc.And(S.Control.is(w, 0, q), Gc.And(S.Words.both(128n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), Gc.And(B.Count.zero(w), Five(u, w)))))) & P(Bool.not(U32.is_eq(q, 0)), o, xs, y, w)>>>>

# as B.Road.at. P: after an answer or a turn of the first module, R: after a turn of the lanes
def Way.at(-P: B.Later(), -R: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, q: Nat, o: B.Says) -> Type:
  match q o:
    case 0n B.Says.has{}:
      Either<B.Came(True{}, g, fx, s, z, u), (Way.turn(P, N.Prog.two(g), B.Says.has{}, xs, z, u) & B.Road.turn(R, N.Prog.two(g), B.Says.has{}, xs, z, u))>
    case 0n +o0:
      Way.turn(P, N.Prog.two(g), o0, xs, z, u) & B.Road.turn(R, N.Prog.two(g), o0, xs, z, u)
    case 1n B.Says.wants{}:
      B.Road.input(P, xs, z, u)
    case 2n B.Says.gives{Fs.Turn.halt{+out}}:
      B.Saying(u, out)
    case 3n B.Says.gives{Fs.Turn.ask{+req, _}}:
      B.Saying(u, req) & P(False{}, B.Says.wants{}, xs, z, B.Served(u))
    case 4n +o0:
      B.Road.pages(P, d, o0, xs, z, u)
    case 5n _:
      {B.Driver.free(d) == False{} : Bool}
    case 6n B.Says.gives{Fs.Turn.none{}}:
      Unit
    case 6n B.Says.has{}:
      N.Stuck(g, s)
    case _ _:
      Empty

# WITHIN k STEPS of either module, as B.Road
def Way(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match k:
    case 0n:
      Empty
    case 1n+p:
      S.Placed(z) & (@+u: Mm.Buffers -> Near(keep, N.Prog.two(g), v, u) -> Way.at(keep2 => o2 => ys => y => w => Way(p, d, g, fx, s, keep2, o2, ys, y, w), keep2 => o2 => ys => y => w => B.Road(p, d, g, fx, s, keep2, o2, ys, y, w), d, g, fx, s, xs, z, u, B.Status(u), o))

# Before control has the slices
# -----------------------------
#
# The start of a program with forks asks for pages of control too, and says in Wait.wide that it got them (Boot.out of ../group.bend). It goes on with any answer, and a program without forks does not ask. So the word may be 0 for ever: then
# the module never changes, and only turns of the first module come, also behind the first call. When the word is not 0, a Way begins.

# as B.Road.pages, but the pages may be for control (0) too
def Early.pages(-P: B.Later(), +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  @+x: Maybe<&2, Nat> -> B.Driver.gives(d, x) -> Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(S.Yes(U32.is_lt(a, 3)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, B.Driver.most(d)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & P(True{}, o, xs, z, B.Served(w))>>>

# The start of the program writes the register of the nursery three turns before that of the watched frames (Boot.out of ../group.bend). A dispatch may end between them, and only the first module comes next, which reads neither (found by rolecall)
def Early.count(+v: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, G.Reg.base(), 0), B.Count.zero(v))

# no word of control behind the machine of the first lane is written, to the end of control. So they are 0 when the lanes begin
def Behind.same(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(u, 0) == Some{n} : Maybe<&2, U32>}, S.Words.both(Nat.sub(U32.to_nat(n), Sl.Slice.links(two)), u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two))))

# as Way.turn
def Early.turn(-P: B.Later(), +two: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  @+i: U32 -> @+vs: B.Vars() -> B.Runs(vs, two, z, i) ->
    Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q =>
      Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, Gc.And(B.Ran(ws, two, y, i, q),
        Gc.And(S.Control.is(w, 0, q), Gc.And(Behind.same(two, u, w), Gc.And(Early.count(w), Five(u, w)))))) & P(Bool.not(U32.is_eq(q, 0)), o, xs, y, w)>>>>

# control has the slice of the first lane (Slice.pages of ../group.bend asks for it)
def Roomy(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, 0) == Some{n} : Maybe<&2, U32>}, Gc.Le(Sl.Slice.size(two), U32.to_nat(n))))

# the lane is at its first call, or some steps behind it: said of what it sees, its slice
def Early.came(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.And(Roomy(N.Prog.two(g), u), B.Memory(u)) & (@+w: Mm.Buffers -> S.View.of(u, 0n, N.Prog.two(g), w) -> B.Came(True{}, g, fx, s, z, w))

# as Way.at, but only the first module runs
def Early.at(-P: B.Later(), +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, q: Nat, o: B.Says) -> Type:
  match q o:
    case 0n B.Says.has{}:
      Either<Early.came(g, fx, s, z, u), Early.turn(P, N.Prog.two(g), B.Says.has{}, xs, z, u)>
    case 0n +o0:
      Early.turn(P, N.Prog.two(g), o0, xs, z, u)
    case 1n B.Says.wants{}:
      B.Road.input(P, xs, z, u)
    case 2n B.Says.gives{Fs.Turn.halt{+out}}:
      B.Saying(u, out)
    case 3n B.Says.gives{Fs.Turn.ask{+req, _}}:
      B.Saying(u, req) & P(False{}, B.Says.wants{}, xs, z, B.Served(u))
    case 4n +o0:
      Early.pages(P, d, o0, xs, z, u)
    case 5n _:
      {B.Driver.free(d) == False{} : Bool}
    case 6n B.Says.gives{Fs.Turn.none{}}:
      Unit
    case 6n B.Says.has{}:
      N.Stuck(g, s)
    case _ _:
      Empty

# control has a slice for each lane, and the counts behind them, as Fits of ./lanes_main.bend asks
def Sliced(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, 0) == Some{n} : Maybe<&2, U32>}, Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), N.Lanes.most()), U32.to_nat(n))))

# The program has got the pages for the lanes, so a Way begins: on what the first lane sees of v, its slice
def Begins(+k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  Gc.And(Gc.And(B.Count.zero(v), Sliced(N.Prog.two(g), v)), B.Memory(v)) & (@+w: Mm.Buffers -> S.View.of(v, 0n, N.Prog.two(g), w) -> Way(k, d, g, fx, s, keep, o, xs, z, w))

# only behind the start of the program control can get its slices: a program that went on without them never asks again
def Begins.if(start: Bool, +k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match start:
    case True{}:
      Begins(k, d, g, fx, s, keep, o, xs, z, v)
    case False{}:
      Empty

# Between two dispatches before the lanes begin. Only the first module runs then, and it does not ask in Wait.end: so the answer and the word 1 stay, and nothing comes behind the end of control or of the memory
def Early.near(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Type:
  Gc.And(Near(True{}, two, v, u), {Me.Read(v, 0, 1) == Me.Read(u, 0, 1) : Maybe<&2, U32>}) & ((Ze.Zeros(v) -> Ze.Zeros(u)) & (Ze.Whole(Mm.Buffers.at(v, 1)) -> Ze.Whole(Mm.Buffers.at(u, 1))))

# with the status 0 less stays: near.keep says it of any keep
def low.keep(+keep: Bool, -C: Data, h: Gc.Alt({True{} == False{} : Bool}, C)) -> Gc.Alt({keep == False{} : Bool}, C):
  match h:
    case Inl{e}:
      K.ft(Gc.Alt({keep == False{} : Bool}, C), e)
    case Inr{x}:
      Inr{x}

def near.keep(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: Near(True{}, two, v, u)) -> Near(keep, two, v, u):
  (a, (k, r)) = n
  (a, (low.keep(keep, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1))), k), r))

def early.near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: Early.near(two, v, u)) -> Near(keep, two, v, u):
  ((a, _), _) = n
  near.keep(keep, two, v, u, a)

# WITHIN k STEPS a Way begins, or the first module comes to the next first call with the word still 0, or the run ends. v: the buffers as they are, and not a slice of them: control may be shorter than one slice at the start of the program
def Early(k: Nat, +start: Bool, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match k:
    case 0n:
      Empty
    case 1n+p:
      Either<Begins.if(start, 1n+p, d, g, fx, s, keep, o, xs, z, v), (Gc.And(S.Control.is(v, G.Wait.wide(), 0), S.Placed(z)) & (@+u: Mm.Buffers -> Early.near(N.Prog.two(g), v, u) ->
        Early.at(keep2 => o2 => ys => y => w => Early(p, start, d, g, fx, s, keep2, o2, ys, y, w), d, g, fx, s, xs, z, u, B.Status(u), o)))>

# The start of the lanes
# ----------------------

# the words behind the machine that count for Root.quiet, and the one that is 0 before a question
def Blank(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(B.Root.quiet(two, 0, v), Gc.And(S.Link.is(v, two, G.At.asks(), 0), S.Link.is(v, two, G.At.short(), 0)))

# The first dispatch with many lanes comes next, and the program is k steps before its call. v: the slice of the first lane. r: the bank that the next dispatch reads, w: as if so many lanes had been in the last one. X1 asks for one: then r is 0, as all words are 0
def Solo(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, v => Sigma<S.Cpu, z => Sigma<Bool, keep => Gc.And(Gc.And(S.View.of(Mm.Buffers.settle(bs), 0n, N.Prog.two(g), v), Gc.And(S.Cpu.saved(z, v), S.Control.is(v, 0, 0))),
    Gc.And(Gc.And(Blank(v, N.Prog.two(g)), A.Rest(g, r, 0, w, Mm.Buffers.settle(bs))), Gc.And(S.Control.is(v, 5, 0), Gc.And(B.Memory(v), B.Count.zero(v))))) & Way(k, d, g, fx, s, keep, o, xs, z, v)>>>

# A Way is a Road
# ---------------

# some of the words
def part(n: Nat, +m: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +j: Nat, +le: Gc.Le(Nat.add(j, n), m), +w: S.Words.both(m, v, 0, i, u, 0, i)) -> S.Words.both(n, v, 0, Nat.add(i, j), u, 0, Nat.add(i, j)):
  match n le:
    case 0n _:
      Unit{}
    case 1n++p +le0:
      +l : Gc.Le(1n+Nat.add(j, p), m) = (%K.add.succ(j, p) : Gc.Le(_, m); le0)
      ((%Equal.sym(Nat, Nat.add(Nat.add(i, j), p), Nat.add(i, Nat.add(j, p)), K.add.assoc(i, j, p)) : {Me.Read(v, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : Maybe<&2, U32>};
        Bh.both.at(m, Nat.add(j, p), v, 0, i, u, K.le.lt(Nat.add(j, p), m, l), w)), part(p, m, v, u, i, j, K.lt.weak(Nat.add(j, p), m, K.le.lt(Nat.add(j, p), m, l)), w))

def pages(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: B.Memory.pages(B.Told.all(two, v), v, u)) -> B.Memory.pages(Unit, v, u):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{Tuple{+e, Inl{Tuple{+s, _}}}}:
      Inr{(e, Inl{(s, Unit{})})}
    case Inr{Tuple{+e, Inr{+o}}}:
      Inr{(e, Inr{o})}

# LEMMA: the lanes change less between two steps
def near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: B.Near(keep, two, v, u)) -> Near(keep, two, v, u):
  (a, (b, ((c1, (c2, +c3)), ((p1, p2), r)))) = n
  +m = Nat.sub(Sl.Slice.links(two), 39n)
  (a, (b, ((c1, (c2, (part(7n, m, v, u, 39n, 0n, {==}, c3), part(Nat.sub(Sl.Slice.links(two), 50n), m, v, u, 39n, 11n, K.le.refl(m), c3)))), ((pages(two, v, u, p1), p2), r))))

def Goes(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => v => Way(p, d, g, fx, s, keep, o, xs, z, v)

def At(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  Way.at(Goes(p, d, g, fx, s), Bh.Later(p, d, g, fx, s), d, g, fx, s, xs, z, u, q, o)

def To(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  B.Road.at(Bh.Later(p, d, g, fx, s), d, g, fx, s, xs, z, u, q, o)

# the steps after this one, as a list of what a step may need: a function is used once, so each case gets its own
def Next(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Type:
  @+keep: Bool -> @+o: B.Says -> @+xs: Md.Bytes() -> @+z: S.Cpu -> @+v: Mm.Buffers -> Way(p, d, g, fx, s, keep, o, xs, z, v) -> B.Road(p, d, g, fx, s, keep, o, xs, z, v)

def input.of(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +u: Mm.Buffers, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), r: Next(p, d, g, fx, s),
  h: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(B.Asked(u, a, n), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & Way(p, d, g, fx, s, True{}, B.Wants(x, n), B.Inputs(x, n, rest), z, B.Served(w))>>>) ->
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(B.Asked(u, a, n), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & B.Road(p, d, g, fx, s, True{}, B.Wants(x, n), B.Inputs(x, n, rest), z, B.Served(w))>>>:
  (+a, (+n, (+w, (y, f)))) = h
  (a, (n, (w, (y, r(True{})(B.Wants(x, n))(B.Inputs(x, n, rest))(z)(B.Served(w))(f)))))

def pages.of(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>, r: Next(p, d, g, fx, s),
  h: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(u, a)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, B.Driver.most(d)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & Way(p, d, g, fx, s, True{}, o, xs, z, B.Served(w))>>>) ->
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(u, a)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, B.Driver.most(d)) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w))) & B.Road(p, d, g, fx, s, True{}, o, xs, z, B.Served(w))>>>:
  (+a, (+n, (+w, (y, f)))) = h
  (a, (n, (w, (y, r(True{})(o)(xs)(z)(B.Served(w))(f)))))

def by.input(xs: Md.Bytes(), +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +u: Mm.Buffers, r: Next(p, d, g, fx, s), h: B.Road.input(Goes(p, d, g, fx, s), xs, z, u)) -> B.Road.input(Bh.Later(p, d, g, fx, s), xs, z, u):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} f:
      e => input.of(p, d, g, fx, s, z, u, x, rest, r, f(e))

def by.start(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: At(p, d, g, fx, s, xs, z, u, 0n, B.Says.has{})) -> To(p, d, g, fx, s, xs, z, u, 0n, B.Says.has{}):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{_, t}}:
      Inr{t}

def by.zero(o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: At(p, d, g, fx, s, xs, z, u, 0n, o)) -> To(p, d, g, fx, s, xs, z, u, 0n, o):
  match o h:
    case B.Says.has{} x:
      by.start(p, d, g, fx, s, xs, z, u, x)
    case B.Says.wants{} Tuple{_, t}:
      t
    case B.Says.gives{+y} Tuple{_, t}:
      t

def by.one(o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, r: Next(p, d, g, fx, s), h: At(p, d, g, fx, s, xs, z, u, 1n, o)) -> To(p, d, g, fx, s, xs, z, u, 1n, o):
  match o h:
    case B.Says.wants{} f:
      by.input(xs, p, d, g, fx, s, z, u, r, f)
    case B.Says.has{} no:
      no
    case B.Says.gives{+y} no:
      no

def by.three(o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, r: Next(p, d, g, fx, s), h: At(p, d, g, fx, s, xs, z, u, 3n, o)) -> To(p, d, g, fx, s, xs, z, u, 3n, o):
  match o h:
    case B.Says.gives{Fs.Turn.ask{+req, +f}} Tuple{y, w}:
      (y, r(False{})(B.Says.wants{})(xs)(z)(B.Served(u))(w))
    case B.Says.gives{Fs.Turn.halt{+out}} no:
      no
    case B.Says.gives{Fs.Turn.none{}} no:
      no
    case B.Says.gives{Fs.Turn.wrong{}} no:
      no
    case B.Says.gives{Fs.Turn.more{}} no:
      no
    case B.Says.wants{} no:
      no
    case B.Says.has{} no:
      no

def by.last(n: Nat, o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: At(p, d, g, fx, s, xs, z, u, 7n+n, o)) -> To(p, d, g, fx, s, xs, z, u, 7n+n, o):
  h

def by.same(o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: At(p, d, g, fx, s, xs, z, u, 2n, o)) -> To(p, d, g, fx, s, xs, z, u, 2n, o):
  match o h:
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y

def by.six(o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, h: At(p, d, g, fx, s, xs, z, u, 6n, o)) -> To(p, d, g, fx, s, xs, z, u, 6n, o):
  match o h:
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y

def at(q: Nat, +o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, r: Next(p, d, g, fx, s), h: At(p, d, g, fx, s, xs, z, u, q, o)) -> To(p, d, g, fx, s, xs, z, u, q, o):
  match q h:
    case 0n x:
      by.zero(o, p, d, g, fx, s, xs, z, u, x)
    case 1n x:
      by.one(o, p, d, g, fx, s, xs, z, u, r, x)
    case 2n x:
      by.same(o, p, d, g, fx, s, xs, z, u, x)
    case 3n x:
      by.three(o, p, d, g, fx, s, xs, z, u, r, x)
    case 4n f:
      +x => gv => pages.of(p, d, g, fx, s, o, xs, z, u, x, r, f(x)(gv))
    case 5n x:
      x
    case 6n x:
      by.six(o, p, d, g, fx, s, xs, z, u, x)
    case 7n++n x:
      by.last(n, o, p, d, g, fx, s, xs, z, u, x)

# LEMMA: each step of a Way with the lanes is one of a Road
def road(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, w: Way(k, d, g, fx, s, keep, o, xs, z, v)) -> B.Road(k, d, g, fx, s, keep, o, xs, z, v):
  match k w:
    case 0n no:
      no
    case 1n++p Tuple{t, f}:
      (t, +u => n => at(B.Status(u), o, p, d, g, fx, s, xs, z, u, +keep2 => +o2 => +ys => +y => +w2 => h => road(p, d, g, fx, s, keep2, o2, ys, y, w2, h), f(u)(near(keep, N.Prog.two(g), v, u, n))))

# LEMMA: before the first call the first module leaves Boots, with the epoch 0
def switch(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +xs: Md.Bytes(), +bs: Mm.Buffers, h: Solo(k, d, o, g, q, s, r, w, xs, bs)) -> B.Boots(True{}, k, d, o, N.Turn{g, q, s, r, 0, w}, xs, bs):
  (+v, (+z, (+keep, (((x, (c, st)), (((y, (a, b)), t), (five, (m, n)))), way)))) = h
  ((v, (z, ((x, (c, (y, (m, n)))), ((st, ((0, (a, Inl{{==}})), Inl{(0, (b, {==}))})), (keep, (Inr{five}, road(k, d, g, q, s, keep, o, xs, z, v, way))))))), A.rest.to(N.Turn{g, q, s, r, 0, w}, g, r, 0, w, Mm.Buffers.settle(bs), t))
