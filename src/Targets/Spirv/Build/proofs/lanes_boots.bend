# The machine between the last call of a turn and the first call of the next one
# ==============================================================================
#
# N.State of lanes_now.bend says of the program that some turns ago it was at a call. At the start there is no call yet, and after the last one (Ss.Call.done) the program is at none any more: there the code of the
# runtime asks for pages, says the request, takes the response and makes the list of its bytes. Then the first lane has no entry, no lanes are asked for and no other lane has work, but the lanes are dispatched all the
# same. This is the state then:
#   Road       within k steps the first lane says what the turn gives, when it has not yet, and comes to the first call of the next one, or the run ends. A step is a turn of the first lane, or an answer of the host
#   Boots      the state between two dispatches; Mid: after the first o lanes of one
#   Turn.law   a dispatch keeps Boots, or comes to the state of all lanes (La.Ends). Host.law: an answer keeps Boots, and what the host gets is what the turn gives. Done.law: after the last call N.State becomes Boots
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
import ../../../../Compiler/Runtime/impl.bend as Rt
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
import ../../Machine/proofs/first_may.bend as Fm
import ../../Machine/proofs/together.bend as T
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../tuning.bend as Tn
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_over.bend as La
import ./lanes_offer_real.bend as Of
import ./lanes_sees.bend as Se
import ./lanes_track.bend as Tr
import ./lanes_unasked.bend as Qu

def Vars() -> Data:
  List<&2, U32>

# What may change behind the machine's back
# -----------------------------------------

# the buffer b has whole pages, fewer than 2^16
def Whole(+v: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, b) == Some{n} : Maybe<&2, U32>}, Up.Paged(n)))

# the buffer b is as long as before, or it has whole pages
def Sized(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  Gc.Alt({W.Size(u, b) == W.Size(v, b) : Maybe<&2, U32>}, Whole(u, b))

# the word i of control says how many pages the buffer b has: all that there are, fewer than 2^16
def Pages.all(+u: Mm.Buffers, +i: U32, +b: U32) -> Data:
  Hp.Ex(U32, y => Gc.And(S.Control.is(u, i, y), Gc.And(S.Yes(U32.is_lt(y, 65536)), {W.Size(u, b) == Some{U32.mul(y, 16384)} : Maybe<&2, U32>})))

# it says as many as before, or all that there are now
def Pages.near(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +b: U32) -> Data:
  Gc.Alt({Me.Read(v, 0, i) == Me.Read(u, 0, i) : Maybe<&2, U32>}, Pages.all(u, i, b))

def Same.size(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  {W.Size(u, b) == W.Size(v, b) : Maybe<&2, U32>}

def size.back(+v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +b: U32, e: Same.size(v, v2, b), n: Same.size(v2, u, b)) -> Same.size(v, u, b):
  Equal.trans(Maybe<&2, U32>, W.Size(u, b), W.Size(v2, b), W.Size(v, b), n, e)

# two slices of the first lane are as long as each other
def size.views(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, x: S.View.of(bs, 0n, two, v), y: S.View.of(ds, 0n, two, u)) -> Same.size(v, u, 0):
  (_, (a, _)) = x
  (_, (b, _)) = y
  Equal.trans(Maybe<&2, U32>, W.Size(u, 0), Some{Gr.U(Sl.Slice.size(two))}, W.Size(v, 0), b, Equal.sym(Maybe<&2, U32>, W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, a))

# the word 34 of v says more pages than the memory can have, p at most. No lane is at such a place (N.Counted of ./lanes_now.bend)
def Over(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, p => Hp.Ex(U32, n => Gc.And(Gc.And(S.Control.is(v, 34, x), S.Yes(U32.is_lt(p, x))), Gc.And(S.Yes(U32.is_lt(p, 65536)), Gc.And({W.Size(v, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(U32.to_nat(n), U32.to_nat(U32.mul(p, 16384)))))))))

# The word 34 of u says all pages of the memory, or it is as in v, and the memory has as many pages as in v, for the reason why
def Memory.pages(-why: Data, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(Pages.all(u, 34, 1), Gc.And({Me.Read(v, 0, 34) == Me.Read(u, 0, 34) : Maybe<&2, U32>}, Gc.Alt(Gc.And(Same.size(v, u, 1), why), Over(v))))

# whether the first lane asks for more memory for itself
def Short.is(+two: Nat, +v: Mm.Buffers, +open: Bool) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.short(), x), {U32.is_eq(x, 2) == open : Bool}))

# the start of a dispatch has no pages to write into the word 34 (Owner.start of ../../Machine/group.bend): the first lane did not ask for itself, or the answer is no more than the word says
def Told.all(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.Alt(Short.is(two, v, False{}), Hp.Ex(U32, x => Hp.Ex(U32, y => Gc.And(S.Control.is(v, 34, x), Gc.And(S.Control.is(v, 4, y), {U32.is_lt(x, y) == False{} : Bool})))))

# The word of the memory that says how many of its roots a collection may keep, two words before the base of the first lane. At the start of a dispatch it gets the number of the mode
def Spare.is(+v: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(U32, b => Gc.And(S.Control.is(v, G.Reg.base(), b), {i == U32.sub(U32.shrn(b, 2n), 2) : U32}))

# the number for the mode of v
def Spare.most(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, U32>) -> Data:
  Hp.Ex(U32, o => Gc.And(S.Link.is(v, two, G.At.mode(), o), {x == Some{U32.from_nat(Se.Cap.of(o))} : Maybe<&2, U32>}))

# the first n words of the memory are the same, but for that one
def Memory.words(n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt({Me.Read(v, 1, Gr.U(p)) == Me.Read(u, 1, Gr.U(p)) : Maybe<&2, U32>}, Gc.And(Spare.is(v, Gr.U(p)), Spare.most(two, v, Me.Read(u, 1, Gr.U(p))))), Memory.words(p, two, v, u))

# the memory has all that it had
def Memory.near(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt({Mm.Buffers.at(v, 1) == Mm.Buffers.at(u, 1) : Maybe<&2, Mm.Buffer>}, Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Maybe<&2, U32>}, Gc.And(Sized(v, u, 1), Memory.words(U32.to_nat(n), two, v, u)))))

# From the end of a turn to the start of the next one, in the slice of the first lane: v at the end, u at the start. The same are the size of control, the status, the mode, the registers, the frames, the program, the arrays, the four
# words of the collector in bulk, and all that the memory had, but for one word (Spare.is). The words 34 and 38 are the pages that both have. keep: a question of the program is open, or its answer is not read yet. Then the words of
# the question or of the answer stay too, and the high half of the answer is 0: Owner.end of ../../Machine/group.bend writes these words else
def Near(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>}, Same.size(v, u, 0)), Gc.And(Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), Same.size(v, u, 1)))),
    Gc.And(Gc.And(S.Words.both(18n, v, 0, 16n, u, 0, 16n), Gc.And(S.Words.both(3n, v, 0, 35n, u, 0, 35n), S.Words.both(Nat.sub(Sl.Slice.links(two), 39n), v, 0, 39n, u, 0, 39n))),
      Gc.And(Gc.And(Memory.pages(Told.all(two, v), v, u), Pages.near(v, u, 38, 2)), Gc.And(Gc.And(S.Words.both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n), u, 0, Nat.add(Sl.Slice.links(two), 96n)), {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Maybe<&2, U32>}),
        Gc.And(Memory.near(two, v, u), Gc.And({Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>})))))))

# The first lane writes how many frames it watches into the memory at the start of each dispatch, once it has registers (Top of ../../Machine/group.bend): that is 0, and the word is 0 already. The register of
# its watched frames is the one of the start: so with whole pages both words that Top writes are there. The arrays have their first word then too: the program asks for it before it has registers, and the start of each dispatch reads it (simfacts)
def Count.zero(+v: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, G.Reg.start(), 0), Gc.And(S.Control.is(v, G.Reg.base(), G.Start.bytes()), Gc.And({Me.Read(v, 1, 128) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, x => {Me.Read(v, 2, 0) == Some{x} : Maybe<&2, U32>}))))

# A turn of the first lane
# ------------------------

# the own variable i of the lane has the value x: those come after the ones of the machine
def Own.is(+more: Vars(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, more, i, Ma.Vars.count()) == Some{x} : Maybe<&2, U32>}

# the mode of the first lane: it has not seen yet which forks are there, or it knows that there are none
def Calm.mode(+m: U32) -> Data:
  Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32})

# In the mode new a dispatch begins with 2 in Late.var, when the first lane has registers: then it looks for forks at its next jump with a frame, when it has a turn more. Top ran right behind it: nothing is ready, and it watches no frame
def Looks(+m: U32, +more: Vars()) -> Data:
  Gc.And({m == G.Mode.new() : U32}, Gc.And(Own.is(more, G.Late.var(), 2), Gc.And(Own.is(more, G.Ready(), 0), Gc.And(Own.is(more, G.Phase(), 0), Own.is(more, G.Watch(), 4294967295)))))

# the own variables of the first lane between two of these turns: no entry, no frame that it waits for, no work of its own, and the mode m. It knows how many lanes there are: each jump asks for that
def Idle(+two: Nat, +m: U32, +more: Vars()) -> Data:
  Gc.And(Gc.And(Own.is(more, G.Me(), 0), Gc.And(Own.is(more, G.On(), 1), Gc.And(Own.is(more, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(Own.is(more, G.Mode(), m), Own.is(more, G.Stage(), 0))))),
    Gc.And(Gc.And(Own.is(more, G.Ent(), 0), Gc.And(Own.is(more, G.Fc(), 0), Gc.And(Own.is(more, G.Ripe(), 0), Own.is(more, G.Aged(), 0)))),
      Gc.And(Gc.And(Own.is(more, G.Goes(), 0), Gc.And(Own.is(more, G.Again(), 0), Gc.And(Own.is(more, G.Join(), 0), Gc.And(Gc.Alt(Own.is(more, G.Late.var(), 0), Looks(m, more)), Own.is(more, G.Fail(), 0))))),
        Gc.And(Gc.And(Own.is(more, G.Aside(), 0), Gc.And(Own.is(more, G.Wish(), 0), Own.is(more, G.Early.var(), 0))), Gc.And(Gc.Alt(Own.is(more, G.Watch(), 0), Own.is(more, G.Watch(), 4294967295)), Hp.Ex(U32, w => Own.is(more, G.Vars(), w)))))))

def Full(+xs: Vars(), +n: U32) -> Data:
  {List.length(&2, U32, xs) == U32.to_nat(n) : Nat}

# the variables of the machine in a dispatch: it runs, and has i turns more after this one
def Runs(+vs: Vars(), +two: Nat, +z: S.Cpu, +i: U32) -> Data:
  Gc.And(Full(vs, Ma.Vars.count()), Gc.And(S.Vars.cpu(vs, z), Gc.And(S.Vars.has(vs, Ma.Two(), Gr.U(two)), Gc.And(S.Vars.has(vs, Ma.Run(), 1), S.Vars.has(vs, Ma.Left(), i)))))

# and after a turn that left the status q: when the machine runs on, q is 0 and there was a turn more. It may also stop with the status 0, and the next dispatch goes on
def Ran(+ws: Vars(), +two: Nat, +z: S.Cpu, +i: U32, +q: U32) -> Data:
  Gc.And(Full(ws, Ma.Vars.count()), Gc.And(S.Vars.cpu(ws, z), Gc.And(S.Vars.has(ws, Ma.Two(), Gr.U(two)),
    Gc.Alt(Gc.And(S.Yes(U32.is_eq(q, 0) && U32.is_lt(0, i)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(i, 1)))), S.Vars.has(ws, Ma.Run(), 0)))))

# The word At.asks is 0 before a turn. After it the word says which buffer is to grow, when the question is for pages
def Asks.open(+two: Nat, +u: Mm.Buffers, +q: U32) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(u, two, G.At.asks(), x), Gc.Alt(Gc.And({x == 0 : U32}, {U32.is_eq(q, 4) == False{} : Bool}), Gc.And(Gc.Alt({x == 1 : U32}, {x == 2 : U32}), Gc.And({q == 4 : U32}, S.Control.is(u, 3, x))))))

# only the host writes the words 1 and 2 of control: how many slices there are, and how many turns a dispatch has
def Host.stay(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  S.Words.both(2n, v, 0, 1n, u, 0, 1n)

# such a turn writes none of the words behind the machine but the four of the collector in bulk, and At.asks
def Links.stay(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  +o = Sl.Slice.links(two)
  Gc.And(S.Words.both(96n, v, 0, o, u, 0, o), Gc.And(S.Words.both(23n, v, 0, Nat.add(o, 100n), u, 0, Nat.add(o, 100n)), S.Words.both(4n, v, 0, Nat.add(o, 124n), u, 0, Nat.add(o, 124n))))

# The call
# --------

def One(+m: List<&2, Nt.Wd>, +x: S.Space) -> S.Cells:
  S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}

# The word of the cap is the one that the first lane writes in the mode of now: in the memory m of its call, and in the buffers. No turn of the first module writes it, or the mode
def Spare.at(+y: Rt.Layout, +two: Nat, +m: List<&2, Nt.Wd>, +x: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, o => Gc.And(S.Link.is(v, two, G.At.mode(), o), Gc.And(N.Spare.kept(y, m, o), {Me.Read(v, 1, Se.Cap.at(x)) == Some{U32.from_nat(Se.Cap.of(o))} : Maybe<&2, U32>})))

# the first lane is at a call of the turn that starts at s, in the memory of one lane
def Arrives(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match g:
    case N.Prog{+bs, +n, +y, +top, +two, +ms}:
      Sigma<Ss.Call, c => S.Comes(bs, s, Ss.Call.step(bs, c)) & Of.Held(S.Call.frames(c), None{}, bs, s) & S.Call.suits(bs, c) & S.Control.is(v, 0, 0) & Gc.And(N.Scan.none(v, two), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(S.Space, x => Hp.Ex(Nt.Wd, w =>
        Gc.And(N.Prog.calls(N.Prog{bs, n, y, top, two, ms}, 0n, c, w, z, v, One(m, x), x), Gc.And(Gc.And(S.Cells.fine(y, One(m, x)), Gc.And(N.Cells.real(y, v, One(m, x)), Se.Cells.told(n, ms, v, One(m, x)))), Gc.And(Gc.And(N.Spaces.order([S.Lane{0n, x}], y), Gc.And(N.Room.now(m, x, 0n), Spare.at(y, two, m, x, v))),
          Gc.And(N.Spaces.pages([S.Lane{0n, x}], y), Gc.And(N.Root.limits([S.Lane{0n, x}], y, fx, None{}), N.Rested(y, None{}, 0n, 0, x))))))))))>

# The link does not say that the machine is at the call for the first time: for each schedule there is some way to a call, and that of another schedule may end before the place where the lane is by now (rolecall). So the road says that the
# lane was at a call some steps ago, or none. Two answers of the host do not follow each other: what is written between two turns is one. plain: the first module. There each step of a way is one turn, and the way ends at the call itself, so only an answer of the host may come between
def Act.fine(a: Tr.Act, plain: Bool, host: Bool) -> Bool:
  match a:
    case Tr.Act.turn{}:
      Bool.not(plain)
    case Tr.Act.bulk{_, _}:
      Bool.not(plain)
    case Tr.Act.host{_}:
      Bool.not(host)

def Act.hosts(a: Tr.Act) -> Bool:
  match a:
    case Tr.Act.host{_}:
      True{}
    case _:
      False{}

# host: the step before was an answer
def Acts.fine(as: Tr.Acts(), +plain: Bool, host: Bool) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{+a, rest}:
      Act.fine(a, plain, host) && Acts.fine(rest, plain, Act.hosts(a))

# r: the steps since then. Where the host writes something on this way, it is a step of a walk, or no turn reads it (Next of ./lanes_unasked.bend)
#
# The word 34 says no more pages than there are (N.Counted): the state at the call says nothing of that word, and after the dispatch N.Loaded does. And the program has its registers (Regs.there), as Tops.stay below says of the turns before the call
def Regs.there(+v: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(S.Control.is(v, G.Reg.start(), a), {U32.is_eq(a, 0) == False{} : Bool}))

# While the word 34 may be old, the first lane has not found that it is short in this turn: At.short is not 1, or the word 34 is the number of pages
def Short.exact(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Gc.And(S.Link.is(v, two, G.At.short(), p), Gc.Alt({U32.is_eq(p, 1) == False{} : Bool}, N.Pages.exact(v))))

# In the first module no lane wants memory for the others, so behind a call, where the program has asked nothing, the host gives none: no turn reads what it writes there
def Mute(plain: Bool, +two: Nat, +v0: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match plain:
    case True{}:
      Qu.Rides(two, v0, v)
    case False{}:
      Unit

# The word 5 is the high half of an answer. The module of many lanes writes another number there when a dispatch ends with no question open (Owner.end of ../../Machine/group.bend), and the next dispatch finds it. No turn reads it before the
# host answers, and then it is 0. e: the buffers of the way, v: what the lane has. Nothing else may differ
def Fives(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => S.View.of(v, 0n, two, Sv.Spirv.with_control(e, 5, x)))

# the way goes to e
def Came(+plain: Bool, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Type:
  Gc.And(S.Control.is(v, 0, 0), Gc.And(N.Counted(v), Gc.And(Regs.there(v), Short.exact(N.Prog.two(g), v)))) & Sigma<S.Cpu, z0 => Sigma<Mm.Buffers, v0 => Gc.And(S.Placed(z0), Hp.Ex(Mm.Buffers, e => Gc.And(Fives(N.Prog.two(g), e, v), Hp.Ex(Tr.Acts(), r => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And({Acts.fine(r, plain, False{}) == True{} : Bool}, Mute(plain, N.Prog.two(g), v0, e)), Qu.Track(r, N.Prog.two(g), z0, v0, z, e, hs))))))) & Arrives(g, fx, s, z0, v0)>>

# The road
# --------

# What is between the program and its host: the host does not have yet what the turn that ended gives; or it has it, and the program wants the next input; or the program has that
type Says is Data:
  Says.gives{y: Fs.Turn}
  Says.wants{}
  Says.has{}

# What the driver is like: it gives at most so many pages. free: it never refuses a request up to them, and the run never ends for want of memory. Done.law is for a driver that is not free. For a free one it is true only with
# enough memory: that is a law of its own, with the same state
type Driver is Data:
  Driver{free: Bool, most: U32}

def Driver.most(d: Driver) -> U32:
  match d:
    case Driver{_, most}:
      most

def Driver.free(d: Driver) -> Bool:
  match d:
    case Driver{free, _}:
      free

# the answer x for a request for pages is one of this driver
def Driver.gives(+d: Driver, +x: Maybe<&2, Nat>) -> Data:
  Gc.Alt({Driver.free(d) == False{} : Bool}, S.Yes(Maybe.is_some(&2, Nat, x)))

# o: as in Says, the input that the host still has, the registers and the buffers, after some more steps. keep: as in Near
def Later() -> Type:
  Bool -> Says -> Md.Bytes() -> S.Cpu -> Mm.Buffers -> Type

def Asked(+v: Mm.Buffers, +a: U32, +n: U32) -> Data:
  Gc.And(S.Control.is(v, 3, a), S.Control.is(v, 4, n))

# the status is 0 again
def Served(+u: Mm.Buffers) -> Mm.Buffers:
  Sv.Spirv.with_control(u, 0, 0)

# the input that the host still has after it gave x for n bytes
def Inputs(+x: List<&2, Word(8n)>, +n: U32, +xs: Md.Bytes()) -> Md.Bytes():
  Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs)

# n bytes were too few: then the program asks for the same input again
def Wants(+x: List<&2, Word(8n)>, +n: U32) -> Says:
  Bool.pick(Says, Sv.Spirv.is_short(x, n), Says.wants{}, Says.has{})

# What L.Works of ./lanes_lane.bend asks of the first lane at the call, and what is not in Idle. When the program has its input, it has had registers for a long time: it asks for the input after it has set them. So Top of
# ../../Machine/group.bend ran when the dispatch began, and no turn of this kind changes what it gave. Flat.stay: the lane knows that there are arrays, or it wrote none
def Own.same(+more: Vars(), +ys: Vars(), +i: U32) -> Data:
  {Me.At(U32, ys, i, Ma.Vars.count()) == Me.At(U32, more, i, Ma.Vars.count()) : Maybe<&2, U32>}

def Flat.stay(+more: Vars(), +v: Mm.Buffers, +ys: Vars(), +u: Mm.Buffers) -> Data:
  Gc.Alt(Own.is(ys, G.Flat(), 1), Gc.And(Own.same(more, ys, G.Flat()), {Me.Read(u, 2, 0) == Me.Read(v, 2, 0) : Maybe<&2, U32>}))

def Tops.stay(o: Says, +more: Vars(), +v: Mm.Buffers, +ys: Vars(), +u: Mm.Buffers) -> Data:
  match o:
    case Says.has{}:
      Gc.And(Regs.there(v), Gc.And(Gc.And(Own.same(more, ys, G.Ready()), Gc.And(Own.same(more, ys, G.Allowed()), Own.same(more, ys, G.Phase()))),
        Gc.And(Gc.And(Own.same(more, ys, G.Piece()), Own.same(more, ys, G.Watch())), Flat.stay(more, v, ys, u))))
    case _:
      Unit

# of control, such a code touches only what the first lane may while the others have no work (../../Machine/proofs/first_may.bend)
def Touching(+two: Nat, +c: Sh.Code, +vs: Vars(), +u: Mm.Buffers) -> Data:
  S.Yes(Fm.Touches.may(two, T.Code.touches(c, 0, 0, 0, vs, u)))

# a turn of the first lane, with the variables vs and more: it leaves what it should, and P goes on from there
def Turned(-P: Later(), +two: Nat, +m: U32, +o: Says, +xs: Md.Bytes(), +i: U32, +vs: Vars(), +more: Vars(), +u: Mm.Buffers) -> Type:
  Sigma<Vars(), ws => Sigma<Vars(), ys => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q =>
    Gc.And(Gc.And({Me.Code.run(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, more), u) == Some{Me.St{List.append(&2, U32, ws, ys), w}} : Maybe<&2, Me.St>}, Touching(two, G.Group.turn(), List.append(&2, U32, vs, more), u)), Gc.And(Ran(ws, two, y, i, q), Gc.And(Idle(two, m, ys),
      Gc.And(S.Control.is(w, 0, q), Gc.And(Links.stay(two, u, w), Gc.And(Asks.open(two, w, q), Gc.And(Count.zero(w), Gc.And(Host.stay(u, w), Tops.stay(o, more, u, ys, w))))))))) & P(Bool.not(U32.is_eq(q, 0)), o, xs, y, w)>>>>>

# such a walk writes the mode, and none of the other words behind the machine but the four of the collector in bulk
def Links.look(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  +o = Sl.Slice.links(two)
  Gc.And(Gc.And(S.Words.both(49n, v, 0, o, u, 0, o), Gc.And(S.Link.is(u, two, G.At.mode(), G.Mode.none()), S.Words.both(46n, v, 0, Nat.add(o, 50n), u, 0, Nat.add(o, 50n)))), Gc.And(S.Words.both(24n, v, 0, Nat.add(o, 100n), u, 0, Nat.add(o, 100n)), S.Words.both(4n, v, 0, Nat.add(o, 124n), u, 0, Nat.add(o, 124n))))

# The first lane looks for forks: the jump, which begins the walk (Learn of ../../Machine/group.bend) and does nothing else, then one pass of the walk, as no frame is there but the bottom one. After that the mode is none, the
# lane is where it was, and does the same jump again. ls, bs: after the jump. ws, ys, w: after the walk
def Looked(-P: Later(), +two: Nat, +o: Says, +xs: Md.Bytes(), +z: S.Cpu, +i: U32, +vs: Vars(), +more: Vars(), +u: Mm.Buffers) -> Type:
  Sigma<Vars(), ls => Sigma<Mm.Buffers, bs => Sigma<Vars(), ws => Sigma<Vars(), ys => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(Gc.And({Me.Code.run(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, more), u) == Some{Me.St{ls, bs}} : Maybe<&2, Me.St>}, Touching(two, G.Group.turn(), List.append(&2, U32, vs, more), u)), Gc.And(S.Vars.has(ls, Ma.Run(), 1), S.Vars.has(ls, G.Stage(), 12))),
      Gc.And(Gc.And({Me.Code.run(G.Learn.pass(), 0, 0, 0, ls, bs) == Some{Me.St{List.append(&2, U32, ws, ys), w}} : Maybe<&2, Me.St>}, Touching(two, G.Learn.pass(), ls, bs)), Gc.And(Runs(ws, two, z, U32.sub(i, 1)), Gc.And(Idle(two, G.Mode.none(), ys), Gc.And(Links.look(two, u, w), Gc.And(Count.zero(w), Gc.And(Host.stay(u, w), Tops.stay(o, more, u, ys, w)))))))) &
      Turned(P, two, G.Mode.none(), o, xs, U32.sub(i, 1), ws, ys, w)>>>>>

# the next step is a turn: in each dispatch, with each number of turns that is left and in both modes, the first lane does the same. It waits for no answer, and it has no checkpoint: with one it goes back there (Asked of ../../Machine/group.bend) in place of the end 5
def Road.turn(-P: Later(), +two: Nat, +o: Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  @+i: U32 -> @+m: U32 -> @+vs: Vars() -> @+more: Vars() -> Calm.mode(m) -> Runs(vs, two, z, i) -> Idle(two, m, more) -> Gc.And(S.Link.is(u, two, G.At.asks(), 0), S.Link.is(u, two, G.At.ground(), 0)) ->
    Either<Turned(P, two, m, o, xs, i, vs, more, u), (Gc.And(S.Yes(U32.is_lt(0, i)), Looks(m, more)) & Looked(P, two, o, xs, z, i, vs, more, u))>

# the next step is the host's answer with the input
def Road.input(-P: Later(), xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == True{} : Bool} -> Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
        Gc.And(Asked(u, a, n), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : Maybe<&2, Mm.Buffers>}, Count.zero(w))) & P(True{}, Wants(x, n), Inputs(x, n, rest), z, Served(w))>>>

# the next step is the host's answer with pages, or without them, for the memory (1) or the arrays (2), which has whole pages. x: what the driver gives
def Road.pages(-P: Later(), +d: Driver, +o: Says, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers) -> Type:
  @+x: Maybe<&2, Nat> -> Driver.gives(d, x) -> Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), Whole(u, a)), Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, Driver.most(d)) == Some{w} : Maybe<&2, Mm.Buffers>}, Count.zero(w))) & P(True{}, o, xs, z, Served(w))>>>

# the question is these bytes
def Saying(+u: Mm.Buffers, +x: List<&2, Word(8n)>) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, n => Gc.And(Asked(u, a, n), {Sv.Spirv.said(u, a, n) == Some{x} : Maybe<&2, List<&2, Word(8n)>>})))

def Status(+u: Mm.Buffers) -> Nat:
  U32.to_nat(Sv.Spirv.control(u, 0))

# q: the status. It fits what the turn gives. The run may end for want of memory (5), but not with a free driver
def Road.at(-P: Later(), +d: Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +z: S.Cpu, +u: Mm.Buffers, q: Nat, o: Says) -> Type:
  match q o:
    case 0n Says.has{}:
      Either<Came(True{}, g, fx, s, z, u), Road.turn(P, N.Prog.two(g), Says.has{}, xs, z, u)>
    case 0n +o0:
      Road.turn(P, N.Prog.two(g), o0, xs, z, u)
    case 1n Says.wants{}:
      Road.input(P, xs, z, u)
    case 2n Says.gives{Fs.Turn.halt{+out}}:
      Saying(u, out)
    case 3n Says.gives{Fs.Turn.ask{+req, _}}:
      Saying(u, req) & P(False{}, Says.wants{}, xs, z, Served(u))
    case 4n +o0:
      Road.pages(P, d, o0, xs, z, u)
    case 5n _:
      {Driver.free(d) == False{} : Bool}
    case 6n Says.gives{Fs.Turn.none{}}:
      Unit
    case 6n Says.has{}:
      N.Stuck(g, s)
    case _ _:
      Empty

# WITHIN k STEPS, from the registers z and the buffers v, whatever changes between two of them. s: where the next turn starts
def Road(k: Nat, +d: Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match k:
    case 0n:
      Empty
    case 1n+p:
      S.Placed(z) & (@+u: Mm.Buffers -> Near(keep, N.Prog.two(g), v, u) -> Road.at(keep2 => o2 => ys => y => w => Road(p, d, g, fx, s, keep2, o2, ys, y, w), d, g, fx, s, xs, z, u, Status(u), o))

# The state
# ---------

# the memory has whole pages, fewer than 2^16
def Memory(+v: Mm.Buffers) -> Data:
  Whole(v, 1)

# The words of the first lane for itself: no work, no entries, no parked place, nothing to say (At.echo, which the start of a dispatch would write into the memory), no checkpoint, nothing heard of pieces, one of the two modes, and the epoch e
def Root.quiet(+two: Nat, +e: U32, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 20, 0), Gc.And(S.Link.is(v, two, 21, 0), Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0))))),
    Gc.And(Gc.And(Gc.And(S.Link.is(v, two, G.At.park(), 0), S.Link.is(v, two, G.At.echo(), 0)), Gc.And(Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), Calm.mode(m))), Gc.And(S.Link.is(v, two, G.At.epoch(), e), S.Yes(U32.is_lt(e, N.Epoch.end()))))),
      Gc.And(Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), S.Yes(U32.is_lt(c, 4)))), Gc.And(S.Link.is(v, two, G.At.ground(), 0), Gc.And(S.Link.is(v, two, G.At.hole(), 0), Gc.And(S.Link.is(v, two, G.At.last(), 0), Gc.And(S.Link.is(v, two, G.At.used(), 0), Gc.And(S.Link.is(v, two, G.At.away.now(), 0), N.Less.now(v, two)))))))))

# the word 4 says how many pages the buffer b has, fewer than 2^16: the answer of the host
def Pages.said(+v: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(U32, p => Gc.And(S.Control.is(v, 4, p), Gc.And(S.Yes(U32.is_lt(p, 65536)), {W.Size(v, b) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>})))

# where the answer goes that the first lane waits for: the host has given it, or it is asked for
def Asks.said(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.asks(), x), Gc.Alt({x == 0 : U32}, Gc.And(S.Yes(U32.is_lt(x, 3)), Pages.said(v, x)))))

# The first lane asked for more memory for itself, at the end of a dispatch in which the program asked for nothing (Owner.end)
def Own.asks(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, G.At.short(), 2), Gc.And(S.Control.is(v, 0, 4), Gc.And(S.Control.is(v, 5, 0), Hp.Ex(U32, n => Asked(v, 1, n)))))

# the high half of an answer is 0
def Kept(+keep: Bool, +v: Mm.Buffers) -> Data:
  Gc.Alt({keep == False{} : Bool}, S.Control.is(v, 5, 0))

# The first lane, at most k steps before the call. said: whether the host has answered. Else the status is that of the program, or the first lane has asked for itself
def Root.now(said: Bool, +k: Nat, +d: Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  match said:
    case True{}:
      Gc.And(S.Control.is(v, 0, 0), Gc.And(Asks.said(N.Prog.two(g), v), Gc.Alt(Short.is(N.Prog.two(g), v, False{}), Pages.said(v, 1)))) & Sigma<Bool, keep => Kept(keep, v) & Road(k, d, g, fx, s, keep, o, xs, z, v)>
    case False{}:
      Either<(Gc.And(Short.is(N.Prog.two(g), v, False{}), Hp.Ex(U32, q => Gc.And(S.Control.is(v, 0, q), Gc.And(Kept(Bool.not(U32.is_eq(q, 0)), v), Asks.open(N.Prog.two(g), v, q))))) & Road(k, d, g, fx, s, Bool.not(U32.is_eq(Sv.Spirv.control(v, 0), 0)), o, xs, z, v)),
        (Gc.And(Own.asks(N.Prog.two(g), v), S.Link.is(v, N.Prog.two(g), G.At.asks(), 0)) & Road(k, d, g, fx, s, False{}, o, xs, z, Served(v)))>

def Root(+said: Bool, +k: Nat, +d: Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +e: U32, +o: Says, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, v => Sigma<S.Cpu, z => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), Gc.And(S.Cpu.saved(z, v), Gc.And(Root.quiet(N.Prog.two(g), e, v), Gc.And(Memory(v), Count.zero(v))))) & Root.now(said, k, d, g, fx, s, o, xs, z, v)>>

# the other lanes after the first o: none has work, or shows anything. All slices are in the first 2^30 words
def Others(+t: N.Turn, +g: N.Prog, +r: U32, +e: U32, +o: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Nm.fits(Nu.n30(), Nat.mul(N.Lanes.most(), Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, Gc.Le(o, N.Lanes.most())), Gc.And(N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0), N.Boards.quiet(o, bs, N.Prog.two(g), r, e)))

# BETWEEN TWO DISPATCHES, before the first call of the turn that starts at the step of t, which is at most k steps away. o: what is between the program and its host. xs: the input and the
# responses that the host still has
def Boots(+said: Bool, +k: Nat, +d: Driver, +o: Says, t: N.Turn, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Root(said, k, d, g, q, s, e, o, xs, Mm.Buffers.settle(bs)) & Gc.And(Others(N.Turn{g, q, s, r, e, w}, g, r, e, w, Mm.Buffers.settle(bs)), Gc.And(N.Firsts(Mm.Buffers.settle(bs), N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(Mm.Buffers.settle(bs), N.Prog.two(g), r, w, w)))

# after the first l lanes of a dispatch, l at least 1, when the call did not come in it. w0: how many lanes the last dispatch had
def Mid(+k: Nat, +d: Driver, +o: Says, t: N.Turn, +xs: Md.Bytes(), +l: Nat, +w0: Nat, +bs: Mm.Buffers) -> Type:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Root(False{}, k, d, g, q, s, e, o, xs, bs) & Gc.And(Others(N.Turn{g, q, s, r, e, w}, g, r, e, l, bs), Gc.And(Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, 0, 0, 0, 0), N.Boards.quiet(w0, bs, N.Prog.two(g), N.Other(r), e)),
        Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, l, w))))

# The laws
# --------

# no buffer is longer or shorter
def Sizes(+bs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And({W.Size(u, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Gc.And({W.Size(u, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, Gc.And({W.Size(u, 2) == W.Size(bs, 2) : Maybe<&2, U32>}, {W.Size(u, 3) == W.Size(bs, 3) : Maybe<&2, U32>})))

# the memory and the arrays have at most so many pages
def Pages.most(+v: Mm.Buffers, +most: U32) -> Data:
  Hp.Ex(U32, n => Hp.Ex(U32, m => Gc.And(Gc.And({W.Size(v, 1) == Some{n} : Maybe<&2, U32>}, {W.Size(v, 2) == Some{m} : Maybe<&2, U32>}), Gc.And(Gc.Le(U32.to_nat(U32.div(n, 16384)), U32.to_nat(most)), Gc.Le(U32.to_nat(U32.div(m, 16384)), U32.to_nat(most))))))

# buffer 3 has the program g with the table that the way back reads, by the layout of the target, and how many words two frames have (the word 4, which a dispatch reads). As N.Loaded, without the words that the run writes
def Code.there(g: N.Prog, +q: Ss.Fix, +bs: Mm.Buffers) -> Data:
  match g:
    case N.Prog{+ps, +n, +y, +top, +two, +ms}:
      Gc.And(Pr.Loaded(q, ps, n, y, top, two, ms, bs), Gc.And(Gc.And(Hp.Ex(U32, tb => N.Back.table(n, tb, bs)), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}), Gc.And({y == Tn.layout() : Rt.Layout}, Ss.Fix.fine(q))))

def Code.of(t: N.Turn, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, _, _, _, _}:
      Code.there(g, q, bs)

# A DISPATCH KEEPS THE STATE, with fewer steps to go, or the call came in it, and then the turn may even be over (La.Ends). As M.X1.law. No buffer gets longer in it, and no lane writes the word 1, which names the module (LAW module of ../../Machine/proofs/flow_rest.bend)
def Turn.law() -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+k: Nat -> @+h: Driver -> @+o: Says -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> @+ls: Od.Lanes() -> @+c: Ln.Code -> @+r: Nat -> @+order: List<&2, Nat> ->
    M.Right(t) -> Gc.Le(1n, w0) -> Boots(True{}, k, h, o, M.Turn.last(t, w0), xs, bs) -> M.Few(M.Turn.two(t), Mm.Buffers.settle(bs)) -> Code.of(t, Mm.Buffers.settle(bs)) -> M.Fits(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs)) -> M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)) ->
      Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & Sizes(bs, u) & {Me.Read(u, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>} & N.Question.words(Mm.Buffers.settle(u), M.Turn.two(t)) &
        Either<(Sigma<Nat, j => S.Yes(Nat.is_lt(j, k)) & Boots(False{}, j, h, o, t, xs, u)>), (N.Question.now(Mm.Buffers.settle(u), M.Turn.two(t)) & Sigma<U32, e => {o == Says.has{} : Says} & La.Ends(M.Turn.next(t, e), u)>)>>

# What the host does with the status q, as Serve of ../../Machine/proofs/host/model.bend: the buffers for the next dispatch, the end of the run, or what the specs do not define
type Served.to is Data:
  Served.on{o: Says, xs: Md.Bytes(), bs: Mm.Buffers}
  Served.end{}
  Served.bad{}

# the next dispatch has 1 + n turns. As Fresh of ../../Machine/proofs/host/one.bend
def Fresh(+w: Mm.Buffers, +n: Nat) -> Mm.Buffers:
  Sv.Spirv.with_control(Served(w), 2, U32.from_nat(n))

def Host.on(m: Maybe<&2, Mm.Buffers>, +o: Says, +xs: Md.Bytes(), +n: Nat) -> Served.to:
  match m:
    case Some{+w}:
      Served.on{o, xs, Fresh(w, n)}
    case None{}:
      Served.bad{}

def Host.input(+bs: Mm.Buffers, +a: U32, +n: U32, xs: Md.Bytes(), +i: Nat) -> Served.to:
  match xs:
    case Nil{}:
      Served.end{}
    case Con{+x, +rest}:
      Bool.pick(Served.to, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), Host.on(Sv.Spirv.put(bs, a, n, x), Wants(x, n), Inputs(x, n, rest), i), Served.end{})

# x: what the driver gives, most: the most pages, n: how many turns the next dispatch has after the first one
def Host.does(q: Nat, +bs: Mm.Buffers, +o: Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +n: Nat) -> Served.to:
  match q:
    case 0n:
      Served.on{o, xs, Fresh(bs, n)}
    case 1n:
      Host.input(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), xs, n)
    case 3n:
      Served.on{Says.wants{}, xs, Fresh(bs, n)}
    case 4n:
      Host.on(Sv.Spirv.grow(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), x, most), o, xs, n)
    case 2n:
      Served.end{}
    case 5n:
      Served.end{}
    case 6n:
      Served.end{}
    case _:
      Served.bad{}

def Host.keeps(h: Served.to, +k: Nat, +d: Driver, +t: N.Turn) -> Type:
  match h:
    case Served.on{+o, +xs, +bs}:
      Sigma<Nat, j => Gc.Le(j, k) & Boots(True{}, j, d, o, t, xs, bs)>
    case Served.end{}:
      Unit
    case Served.bad{}:
      Empty

def Host.said(+bs: Mm.Buffers) -> Maybe<&2, List<&2, Word(8n)>>:
  Sv.Spirv.said(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4))

# What the host gets with the status q is what the turn gives. y: the bytes that it reads. It asks for the input only when the host has all that the turn before gave, and it does not have it yet. A run does not
# end for want of memory with a free driver
def Host.fits(q: Nat, o: Says, +d: Driver, +g: N.Prog, +s: Fl.Step, +y: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  match q o:
    case 0n _:
      Unit
    case 1n Says.wants{}:
      Unit
    case 2n Says.gives{Fs.Turn.halt{out}}:
      {y == Some{out} : Maybe<&2, List<&2, Word(8n)>>}
    case 3n Says.gives{Fs.Turn.ask{req, _}}:
      {y == Some{req} : Maybe<&2, List<&2, Word(8n)>>}
    case 4n _:
      Unit
    case 5n _:
      {Driver.free(d) == False{} : Bool}
    case 6n Says.gives{Fs.Turn.none{}}:
      Unit
    case 6n Says.has{}:
      N.Stuck(g, s)
    case _ _:
      Empty

def Host.told(t: N.Turn, +q: Nat, +o: Says, +d: Driver, +y: Maybe<&2, List<&2, Word(8n)>>) -> Data:
  match t:
    case N.Turn{+g, _, +s, _, _, _}:
      Host.fits(q, o, d, g, s, y)

# AN ANSWER KEEPS THE STATE, for each driver. The host allows fewer than 2^16 pages, as addresses have 32 bits
def Host.law() -> Type:
  @+t: N.Turn -> @+k: Nat -> @+d: Driver -> @+o: Says -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> @+x: Maybe<&2, Nat> -> @+n: Nat -> S.Yes(U32.is_lt(Driver.most(d), 65536)) -> Driver.gives(d, x) ->
    Boots(False{}, k, d, o, t, xs, bs) -> Host.told(t, Status(bs), o, d, Host.said(bs)) & Host.keeps(Host.does(Status(bs), bs, o, xs, x, Driver.most(d), n), k, d, t)

# where the next turn starts, when the turn y ended and the host has xs
def Start.next(y: Fs.Turn, xs: Md.Bytes(), s: Fl.Step) -> Fl.Step:
  match y xs:
    case Fs.Turn.ask{_, f} Con{i, _}:
      Fl.Step.next{Fs.Turn.start(Some{f}, i)}
    case _ _:
      s

# AFTER THE LAST CALL of a turn, which ended with the value v, whatever input the host has, for a driver that may refuse. The number of steps is one for all buffers with at most the pages of the driver, all epochs and all numbers of lanes
def Done.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+d: Driver -> @+v: Fl.Val -> @+xs: Md.Bytes() -> {Driver.free(d) == False{} : Bool} -> Sigma<Nat, k => @+r: U32 -> @+e: U32 -> @+w: Nat -> @+bs: Mm.Buffers -> M.Right(N.Turn{g, q, s, r, e, w}) -> N.Means(N.Turn{g, q, s, r, e, w}, N.Alone(Ss.Call.done{v}, None{})) ->
    N.Works.now(N.Turn{g, q, s, r, e, w}, N.Alone(Ss.Call.done{v}, None{}), Mm.Buffers.settle(bs)) -> Pages.most(Mm.Buffers.settle(bs), Driver.most(d)) ->
      Boots(False{}, k, d, Says.gives{Fs.Step.turn(Fl.Step.done{v})}, N.Turn{g, q, Start.next(Fs.Step.turn(Fl.Step.done{v}), xs, s), r, e, w}, xs, bs)>
