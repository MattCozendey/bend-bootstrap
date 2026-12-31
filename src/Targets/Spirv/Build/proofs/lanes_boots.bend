# The machine between the last call of a turn and the first call of the next one
# ==============================================================================
#
# N.State of lanes_now.bend says of the program that some turns ago it was at a call. At the start there is no call yet, and after the last one (Ss.Call.done) the program is at none any more: there the code of the
# runtime asks for pages, says the request, takes the response and makes the list of its bytes. Then the first lane has no entry, the mode is none and no other lane has work, but the lanes are dispatched all the
# same. This is the state then:
#   Road       within k steps the first lane says what the turn gives, when it has not yet, and comes to the first call of the next one, or the run ends. A step is a turn of the first lane, or an answer of the host
#   Boots      the state between two dispatches; Mid: after the first o lanes of one
#   Turn.law   a dispatch keeps Boots, or comes to N.State. Host.law: an answer keeps Boots, and what the host gets is what the turn gives. Done.law: after the last call N.State becomes Boots
#
# The Road goes forward, and N.Steps goes back to a call that was. Behind the start is nothing that Flow knows, and the first lane may still get pages that it asked for itself (At.short). So the Road is for each
# such change of the buffers. It also says that the dispatches come to an end: k gets less.
#
# Only with control for all lanes (On is 1). A program whose host has no pages for that never comes to this module: Wait.wide of ../../Machine/group.bend is 0 then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M

def Vars() -> Data:
  List<&2, U32>

# What may change behind the machine's back
# -----------------------------------------

# the word i of control says how many pages the buffer b has: as many as before, or more, and no more than there are
def Pages.near(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +b: U32) -> Data:
  Gc.Alt({Me.Read(v, 0, i) == Me.Read(u, 0, i) : Maybe<&2, U32>}, Hp.Ex(U32, x => Hp.Ex(U32, y => Hp.Ex(U32, n => Gc.And(S.Control.is(v, i, x), Gc.And(S.Control.is(u, i, y), Gc.And({W.Size(u, b) == Some{n} : Maybe<&2, U32>},
    Gc.And(Gc.Le(U32.to_nat(x), U32.to_nat(y)), Gc.Le(U32.to_nat(y), U32.to_nat(U32.shrn(n, 14n)))))))))))

# the buffer b has all that it had
def Grown(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  Gc.Alt({Mm.Buffers.at(v, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}, N.Longer(v, u, b))

# From the end of a turn to the start of the next one, in the slice of the first lane: v at the end, u at the start. The same are the status, the registers, the frames, the program, the four words of the
# collector in bulk, and all that the memory and the arrays had. The words 34 and 38 are the pages that both have. keep: a question of the program is open, or its answer is not read yet. Then the words of
# the question or of the answer stay too, and the high half of the answer is 0: Owner.end of ../../Machine/group.bend writes these words else
def Near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>}, Gc.And(Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), S.Control.is(u, 5, 0))),
    Gc.And(Gc.And(S.Words.both(18n, v, 0, 16n, u, 0, 16n), Gc.And(S.Words.both(3n, v, 0, 35n, u, 0, 35n), S.Words.both(Nat.sub(Sl.Slice.links(two), 39n), v, 0, 39n, u, 0, 39n))),
      Gc.And(Gc.And(Pages.near(v, u, 34, 1), Pages.near(v, u, 38, 2)), Gc.And(S.Words.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n), u, 0, Nat.add(Sl.Slice.links(two), 96n)),
        Gc.And(Grown(v, u, 1), Gc.And(Grown(v, u, 2), {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>})))))))

# The first lane writes how many frames it watches into the memory at the start of each dispatch, once it has registers (Top of ../../Machine/group.bend): that is 0, and the word is 0 already
def Count.zero(+v: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, G.Reg.start(), 0), Hp.Ex(U32, b => Gc.And(S.Control.is(v, G.Reg.base(), b), {Me.Read(v, 1, U32.sub(U32.shrn(b, 2n), 1920)) == Some{0} : Maybe<&2, U32>})))

# A turn of the first lane
# ------------------------

# the own variable i of the lane has the value x: those come after the ones of the machine
def Own.is(+more: Vars(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, more, i, Ma.Vars.count()) == Some{x} : Maybe<&2, U32>}

# the own variables of the first lane between two of these turns: no entry, no frame that it waits for, no work of its own, and the mode none
def Idle(+two: Nat, +more: Vars()) -> Data:
  Gc.And(Gc.And(Own.is(more, G.Me(), 0), Gc.And(Own.is(more, G.On(), 1), Gc.And(Own.is(more, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(Own.is(more, G.Mode(), G.Mode.none()), Own.is(more, G.Stage(), 0))))),
    Gc.And(Gc.And(Own.is(more, G.Ent(), 0), Gc.And(Own.is(more, G.Fc(), 0), Gc.And(Own.is(more, G.Ripe(), 0), Gc.And(Own.is(more, G.Aged(), 0), Own.is(more, G.Spec(), 0))))),
      Gc.And(Gc.And(Own.is(more, G.Goes(), 0), Gc.And(Own.is(more, G.Again(), 0), Gc.And(Own.is(more, G.Join(), 0), Gc.And(Own.is(more, G.Late.var(), 0), Own.is(more, G.Fail(), 0))))),
        Gc.And(Gc.And(Own.is(more, G.Aside(), 0), Own.is(more, G.Wish(), 0)), Gc.Alt(Own.is(more, G.Watch(), 0), Own.is(more, G.Watch(), 4294967295))))))

def Full(+xs: Vars(), +n: U32) -> Data:
  {List.length(&2, U32, xs) == U32.to_nat(n) : Nat}

# the variables of the machine in a dispatch: it runs, and has i turns more after this one
def Runs(+vs: Vars(), +two: Nat, +z: S.Cpu, +i: U32) -> Data:
  Gc.And(Full(vs, Ma.Vars.count()), Gc.And(S.Vars.cpu(vs, z), Gc.And(S.Vars.has(vs, Ma.Two(), Gr.U(two)), Gc.And(S.Vars.has(vs, Ma.Run(), 1), S.Vars.has(vs, Ma.Left(), i)))))

# and after a turn that left the status q: it runs on when q is 0 and there is a turn more
def Ran(+ws: Vars(), +two: Nat, +z: S.Cpu, +i: U32, +q: U32) -> Data:
  Gc.And(Full(ws, Ma.Vars.count()), Gc.And(S.Vars.cpu(ws, z), Gc.And(S.Vars.has(ws, Ma.Two(), Gr.U(two)),
    Gc.Alt(Gc.And(S.Yes(U32.is_eq(q, 0) && U32.is_lt(0, i)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(i, 1)))), Gc.And(S.Yes(Bool.not(U32.is_eq(q, 0) && U32.is_lt(0, i))), S.Vars.has(ws, Ma.Run(), 0))))))

# The word At.asks is 0 before a turn. After it the word says which buffer is to grow, when that is the question
def Asks.open(+two: Nat, +u: Mm.Buffers, +q: U32) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(u, two, G.At.asks(), x), Gc.Alt({x == 0 : U32}, Gc.And(S.Yes(U32.is_lt(x, 3)), Gc.And({q == 4 : U32}, S.Control.is(u, 3, x))))))

# such a turn writes none of the words behind the machine but the four of the collector in bulk, and At.asks
def Links.stay(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  +o = Sl.Slice.links(two)
  Gc.And(S.Words.both(96n, v, 0, o, u, 0, o), Gc.And(S.Words.both(23n, v, 0, Nat.add(o, 100n), u, 0, Nat.add(o, 100n)), S.Words.both(4n, v, 0, Nat.add(o, 124n), u, 0, Nat.add(o, 124n))))

# The call
# --------

def One(+m: List<&2, Nt.Wd>, +x: S.Space) -> S.Cells:
  S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}

# the first lane is at a call of the turn that starts at s, in the memory of one lane
def Arrives(g: N.Prog, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match g:
    case N.Prog{+bs, +n, +y, +top, +two, +ms}:
      Sigma<Ss.Call, c => S.Comes(bs, s, Ss.Call.step(bs, c)) & {Ss.Call.is_good(c) == True{} : Bool} & S.Control.is(v, 0, 0) & Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(S.Space, x =>
        Gc.And(N.Prog.calls(N.Prog{bs, n, y, top, two, ms}, 0n, c, z, v, One(m, x), x), Gc.And(S.Cells.fine(y, One(m, x)), N.Spaces.order([S.Lane{0n, x}], y)))))>

# The road
# --------

# what the turn that ended gives, as long as the host does not have it
def Says() -> Data:
  Maybe<&2, Fs.Turn>

# o: as in Says; the input that the host still has, the registers and the buffers, after some more steps. keep: as in Near
def Later() -> Type:
  Bool -> Says() -> Md.Bytes() -> S.Cpu -> Mm.Buffers -> Type

def Asked(+v: Mm.Buffers, +a: U32, +n: U32) -> Data:
  Gc.And(S.Control.is(v, 3, a), S.Control.is(v, 4, n))

# the status is 0 again
def Served(+u: Mm.Buffers) -> Mm.Buffers:
  Sv.Spirv.with_control(u, 0, 0)

# the input that the host still has after it gave x for n bytes
def Inputs(+x: List<&2, Word(8n)>, +n: U32, +xs: Md.Bytes()) -> Md.Bytes():
  Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs)

# the next step is a turn: in each dispatch, with each number of turns that is left, the first lane does the same
def Road.turn(-P: Later(), +two: Nat, +o: Says(), +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  @+i: U32 -> @+vs: Vars() -> @+more: Vars() -> Runs(vs, two, z, i) -> Idle(two, more) -> S.Link.is(u, two, G.At.asks(), 0) ->
    Sigma<Vars(), ws => Sigma<Vars(), ys => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q =>
      Gc.And({Me.Code.run(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, more), u) == Some{Me.St{List.append(&2, U32, ws, ys), w}} : Maybe<&2, Me.St>}, Gc.And(Ran(ws, two, y, i, q), Gc.And(Idle(two, ys),
        Gc.And(S.Control.is(w, 0, q), Gc.And(Links.stay(two, u, w), Gc.And(Asks.open(two, w, q), Count.zero(w))))))) & P(Bool.not(U32.is_eq(q, 0)), o, xs, y, w)>>>>>

# the next step is the host's answer with the input
def Road.input(-P: Later(), xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == True{} : Bool} -> Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
        Gc.And(Asked(u, a, n), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Count.zero(w))) & P(True{}, None{}, Inputs(x, n, rest), z, Served(w))>>>

# the next step is the host's answer with pages, or without them, for the memory (1) or the arrays (2). x: what the driver gives, most: the most pages that the host allows
def Road.pages(-P: Later(), +o: Says(), +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  @+x: Maybe<&2, Nat> -> @+most: U32 -> S.Yes(U32.is_lt(most, 65536)) -> Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, most) == Some{w} : Maybe<&2, Mm.Buffers>}, Count.zero(w))) & P(True{}, o, xs, z, Served(w))>>>

# the question is these bytes
def Saying(+u: Mm.Buffers, +x: List<&2, Word(8n)>) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, n => Gc.And(Asked(u, a, n), {Sv.Spirv.said(u, a, n) == Some{x} : Maybe<&2, List<&2, Word(8n)>>})))

def Status(+u: Mm.Buffers) -> Nat:
  U32.to_nat(Sv.Spirv.control(u, 0))

# q: the status. It fits what the turn gives. The run may always end for want of memory (5)
def Road.at(-P: Later(), +g: N.Prog, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, q: Nat, o: Says()) -> Type:
  match q o:
    case 0n None{}:
      Either<Arrives(g, s, z, u), Road.turn(P, N.Prog.two(g), None{}, xs, z, u)>
    case 0n Some{+y}:
      Road.turn(P, N.Prog.two(g), Some{y}, xs, z, u)
    case 1n None{}:
      Road.input(P, xs, z, u)
    case 2n Some{Fs.Turn.halt{+out}}:
      Saying(u, out)
    case 3n Some{Fs.Turn.ask{+req, _}}:
      Saying(u, req) & P(False{}, None{}, xs, z, Served(u))
    case 4n +o0:
      Road.pages(P, o0, xs, z, u)
    case 5n _:
      Unit
    case 6n Some{Fs.Turn.none{}}:
      Unit
    case _ _:
      Empty

# WITHIN k STEPS, from the registers z and the buffers v, whatever changes between two of them. s: where the next turn starts
def Road(k: Nat, +g: N.Prog, +s: Fl.Step, +keep: Bool, +o: Says(), +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match k:
    case 0n:
      Empty
    case 1n+p:
      @+u: Mm.Buffers -> Near(keep, N.Prog.two(g), v, u) -> Road.at(keep2 => o2 => ys => y => w => Road(p, g, s, keep2, o2, ys, y, w), g, s, xs, z, u, Status(u), o)

# The state
# ---------

# the memory has whole pages, fewer than 2^16
def Memory(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Maybe<&2, U32>}, Up.Paged(n)))

# The words of the first lane for itself: no work, no entries, no parked place, the mode none, and the epoch e
def Root.quiet(+two: Nat, +e: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 20, 0), Gc.And(S.Link.is(v, two, 21, 0), Gc.And(S.Link.is(v, two, 22, 0), Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0)))))),
    Gc.And(Gc.And(S.Link.is(v, two, G.At.park(), 0), Gc.And(S.Link.is(v, two, G.At.mode(), G.Mode.none()), Gc.And(S.Link.is(v, two, G.At.epoch(), e), S.Yes(U32.is_lt(e, 4294967294))))),
      Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), S.Yes(U32.is_lt(c, 4))))))

# the word 4 says how many pages the buffer b has: the answer of the host
def Pages.said(+v: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(U32, p => Gc.And(S.Control.is(v, 4, p), {W.Size(v, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}))

# where the answer goes that the first lane waits for: the host has given it, or it is asked for
def Asks.said(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.asks(), x), Gc.Alt({x == 0 : U32}, Gc.And(S.Yes(U32.is_lt(x, 3)), Pages.said(v, x)))))

# The first lane asked for more memory for itself, at the end of a dispatch in which the program asked for nothing (Owner.end)
def Own.asks(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, G.At.short(), 2), Gc.And(S.Control.is(v, 0, 4), Hp.Ex(U32, n => Asked(v, 1, n))))

def Short.is(+two: Nat, +v: Mm.Buffers, +open: Bool) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.short(), x), {U32.is_eq(x, 2) == open : Bool}))

# the high half of an answer is 0
def Kept(+keep: Bool, +v: Mm.Buffers) -> Data:
  Gc.Alt({keep == False{} : Bool}, S.Control.is(v, 5, 0))

# The first lane, at most k steps before the call. said: whether the host has answered. Else the status is that of the program, or the first lane has asked for itself
def Root.now(said: Bool, +k: Nat, +g: N.Prog, +s: Fl.Step, +o: Says(), +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match said:
    case True{}:
      Gc.And(S.Control.is(v, 0, 0), Gc.And(Asks.said(N.Prog.two(g), v), Gc.Alt(Short.is(N.Prog.two(g), v, False{}), Pages.said(v, 1)))) & Sigma<Bool, keep => Kept(keep, v) & Road(k, g, s, keep, o, xs, z, v)>
    case False{}:
      Either<(Gc.And(Short.is(N.Prog.two(g), v, False{}), Hp.Ex(U32, q => Gc.And(S.Control.is(v, 0, q), Gc.And(Kept(Bool.not(U32.is_eq(q, 0)), v), Asks.open(N.Prog.two(g), v, q))))) & Road(k, g, s, Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0)), o, xs, z, v)),
        (Gc.And(Own.asks(N.Prog.two(g), v), S.Link.is(v, N.Prog.two(g), G.At.asks(), 0)) & Road(k, g, s, False{}, o, xs, z, Served(v)))>

def Root(+said: Bool, +k: Nat, +g: N.Prog, +s: Fl.Step, +e: U32, +o: Says(), +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, v => Sigma<S.Cpu, z => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), Gc.And(S.Cpu.saved(z, v), Gc.And(Root.quiet(N.Prog.two(g), e, v), Gc.And(Memory(v), Count.zero(v))))) & Root.now(said, k, g, s, o, xs, z, v)>>

# the other lanes after the first o: none has work, or shows anything. All slices are in the first 2^30 words
def Others(+g: N.Prog, +r: U32, +e: U32, +o: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Nm.fits(Nu.n30(), Nat.mul(N.Lanes.most(), Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, Gc.Le(o, N.Lanes.most())), Gc.And(N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), g, e, o, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0), N.Boards.quiet(o, bs, N.Prog.two(g), r, e)))

# BETWEEN TWO DISPATCHES, before the first call of the turn that starts at the step of t, which is at most k steps away. o: what the turn before it gives, when the host does not have it yet. xs: the input and the
# responses that the host still has
def Boots(+said: Bool, +k: Nat, +o: Says(), t: N.Turn, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  match t:
    case N.Turn{+g, _, +s, +r, +e, +w}:
      Root(said, k, g, s, e, o, xs, Mm.Buffers.settle(bs)) & Gc.And(Others(g, r, e, w, Mm.Buffers.settle(bs)), Gc.And(N.Firsts(Mm.Buffers.settle(bs), N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(Mm.Buffers.settle(bs), N.Prog.two(g), r, w, w)))

# after the first l lanes of a dispatch, l at least 1, when the call did not come in it. w0: how many lanes the last dispatch had
def Mid(+k: Nat, +o: Says(), t: N.Turn, +xs: Md.Bytes(), +l: Nat, +w0: Nat, +bs: Mm.Buffers) -> Type:
  match t:
    case N.Turn{+g, _, +s, +r, +e, +w}:
      Root(False{}, k, g, s, e, o, xs, bs) & Gc.And(Others(g, r, e, l, bs), Gc.And(Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, 0, 0, 0, 0), N.Boards.quiet(w0, bs, N.Prog.two(g), N.Other(r), e)),
        Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, l, w))))

# The laws
# --------

# A DISPATCH KEEPS THE STATE, with fewer steps to go, or the call came in it. As M.X1.law
def Turn.law() -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+k: Nat -> @+o: Says() -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> @+ls: Od.Lanes() -> @+c: Ln.Code -> @+r: Nat -> @+order: List<&2, Nat> ->
    M.Right(t) -> Boots(True{}, k, o, M.Turn.last(t, w0), xs, bs) -> M.Few(M.Turn.two(t), Mm.Buffers.settle(bs)) -> M.Fits(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs)) -> M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)) ->
      Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) &
        Either<(Sigma<Nat, j => S.Yes(Nat.is_lt(j, k)) & Boots(False{}, j, o, t, xs, u)>), (Sigma<U32, e => N.State(M.Turn.next(t, e), u)>)>>

# what the host does with the status q, as Serve of ../../Machine/proofs/host/model.bend: the buffers for the next dispatch but for its turns, the end of the run, or what the specs do not define
type Served.to is Data:
  Served.on{o: Says(), xs: Md.Bytes(), bs: Mm.Buffers}
  Served.end{}
  Served.bad{}

def Host.on(m: Maybe<&2, Mm.Buffers>, +o: Says(), +xs: Md.Bytes()) -> Served.to:
  match m:
    case Some{+w}:
      Served.on{o, xs, Served(w)}
    case None{}:
      Served.bad{}

def Host.input(+bs: Mm.Buffers, +a: U32, +n: U32, +o: Says(), xs: Md.Bytes()) -> Served.to:
  match xs:
    case Nil{}:
      Served.end{}
    case Con{+x, +rest}:
      Bool.pick(Served.to, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), Host.on(Sv.Spirv.put(bs, a, n, x), o, Inputs(x, n, rest)), Served.end{})

# x: what the driver gives, most: the most pages
def Host.does(q: Nat, +bs: Mm.Buffers, +o: Says(), +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32) -> Served.to:
  match q:
    case 0n:
      Served.on{o, xs, bs}
    case 1n:
      Host.input(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), o, xs)
    case 3n:
      Served.on{None{}, xs, Served(bs)}
    case 4n:
      Host.on(Sv.Spirv.grow(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), x, most), o, xs)
    case 2n:
      Served.end{}
    case 5n:
      Served.end{}
    case 6n:
      Served.end{}
    case _:
      Served.bad{}

def Host.keeps(h: Served.to, +k: Nat, +t: N.Turn) -> Type:
  match h:
    case Served.on{+o, +xs, +bs}:
      Sigma<Nat, j => Gc.Le(j, k) & Boots(True{}, j, o, t, xs, bs)>
    case Served.end{}:
      Unit
    case Served.bad{}:
      Empty

def Host.said(+bs: Mm.Buffers) -> Maybe<&2, List<&2, Word(8n)>>:
  Sv.Spirv.said(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4))

# what the host gets with the status q is what the turn gives. y: the bytes that it reads. It asks for the input only when the host has all that the turn before gave
def Host.fits(q: Nat, o: Says(), +y: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  match q o:
    case 0n _:
      Unit
    case 1n None{}:
      Unit
    case 2n Some{Fs.Turn.halt{out}}:
      {y == Some{out} : Maybe<&2, List<&2, Word(8n)>>}
    case 3n Some{Fs.Turn.ask{req, _}}:
      {y == Some{req} : Maybe<&2, List<&2, Word(8n)>>}
    case 4n _:
      Unit
    case 5n _:
      Unit
    case 6n Some{Fs.Turn.none{}}:
      Unit
    case _ _:
      Empty

# AN ANSWER KEEPS THE STATE, whatever the driver gives. The host allows fewer than 2^16 pages, as addresses have 32 bits
def Host.law() -> Type:
  @+t: N.Turn -> @+k: Nat -> @+o: Says() -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> @+x: Maybe<&2, Nat> -> @+most: U32 -> S.Yes(U32.is_lt(most, 65536)) ->
    Boots(False{}, k, o, t, xs, bs) -> Host.fits(Status(bs), o, Host.said(bs)) & Host.keeps(Host.does(Status(bs), bs, o, xs, x, most), k, t)

# where the next turn starts, when the turn y ended and the host has xs
def Start.next(y: Fs.Turn, xs: Md.Bytes(), s: Fl.Step) -> Fl.Step:
  match y xs:
    case Fs.Turn.ask{_, f} Con{i, _}:
      Fl.Step.next{Fs.Turn.start(Some{f}, i)}
    case _ _:
      s

def Turn.starts(t: N.Turn, +y: Fs.Turn, +xs: Md.Bytes()) -> N.Turn:
  match t:
    case N.Turn{g, q, s, r, e, w}:
      N.Turn{g, q, Start.next(y, xs, s), r, e, w}

# AFTER THE LAST CALL of a turn, which ended with the value v, whatever input the host has
def Done.law() -> Type:
  @+t: N.Turn -> @+v: Fl.Val -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> M.Right(t) -> N.Means(t, N.Alone(Ss.Call.done{v})) -> N.Works.now(t, N.Alone(Ss.Call.done{v}), Mm.Buffers.settle(bs)) ->
    S.Link.is(Mm.Buffers.settle(bs), M.Turn.two(t), G.At.mode(), G.Mode.none()) -> Sigma<Nat, k => Boots(False{}, k, Some{Fs.Step.turn(Fl.Step.done{v})}, Turn.starts(t, Fs.Step.turn(Fl.Step.done{v}), xs), xs, bs)>
