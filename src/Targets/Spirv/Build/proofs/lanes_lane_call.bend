# The lane is at the start of a call, in the middle of a pass
# ===========================================================
#
# A jump to a function that is known is one pass, and the pass may do more: the first lane stops the others (Halt), or it gets ready for the pieces (Pieces.want), or the lane shows its cells and offers its calls (Show). All three
# begin where Op.code of ./lanes_lane.bend is done, in Jumps of ../../Machine/group.bend, whatever jump it was. This is the one text of that state, so a jump is proven once, and each of the three once.
#
#   Behind      the state behind Op.code, from the state x in which the pass begins
#   Called      what is so there. IF NOTHING MORE CAME IN THIS PASS (Quiet.code), the lane would save the state Open, and its own task would be at the start of a call, as Start.now says it (Task.start of ./lanes_next_call.bend). It is said in this
#               way, since behind Op.code the next place is in the variable Next only, and the old one is in Pc still
#   Behind.law  each jump that ends a call gives it. After a collection the lane is not at a new call: that jump (Deed.collected) is not of this law
#   Halts.law, Wants.law, Shows.law     what may come then

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ../../Link/proofs/rel.bend as Lr
import ./lanes_all.bend as Al
import ./lanes_next_call.bend as Nc
import ./lanes_sees.bend as Se
import ./lanes_lane.bend as L

# The code
# --------

# what comes for a function that is known
def Due.code() -> Sh.Code:
  G.When(G.V(G.Goes()), Sh.Code.if{G.Due(), G.Halt(G.V(G.KF())), G.When(G.Soon(), Sh.Code.if{G.Bare(), G.Pieces.want(G.V(G.KF())), Sh.Code.if{G.Roomy(), G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Ma.Let(G.Ripe(), G.V(G.Ent()), G.Tops()))), G.Short(), Ma.End()}, Ma.End()}), Ma.End()})

def Clear.code() -> Sh.Code:
  Ma.Let(G.Goes(), G.K(0), Ma.End())

# the end of each turn: the lane looks at its last frame again, when something changed, and goes to the next place
def Tail.code() -> Sh.Code:
  G.Seq(G.Top.late(), Ma.Tested(Ma.Let(Ma.Pc(), G.V(Ma.Next()), Sh.Code.if{G.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End()), Ma.Let(Ma.Run(), G.K(0), Ma.End()), Ma.End()})))

# the rest of the pass
def After.code() -> Sh.Code:
  G.Seq(Due.code(), G.Seq(Clear.code(), Tail.code()))

# and without what may come
def Quiet.code() -> Sh.Code:
  G.Seq(Clear.code(), Tail.code())

# these are the parts of Jumps
def jumps() -> {G.Jumps() == Ma.Let(G.Taken(), G.K(0), Ma.Let(G.Goes(), G.K(0), G.Seq(G.When(G.Safe(), G.Before()), G.Seq(G.When(Ma.Eq(G.Changed(), G.K(0)), G.Seq(Sh.Code.if{G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}),
  Sh.Code.if{L.Op.exp(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, Ma.End()}, Due.code())), Clear.code())))) : Sh.Code}:
  {==}

# The state behind the operation
# ------------------------------

# the operation as the lane has it, for the three that go on in another function
def Marked(+n: U32, +x: Me.St) -> Me.St:
  Bool.pick(Me.St, L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), L.From(L.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x),
    Bool.pick(Me.St, L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x), L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)))

def Keyed(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Before.code(), n, x), x)

def Op.done(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Op.code(), n, x), x)

# x: where the pass begins
def Jumped(+n: U32, +x: Me.St) -> Me.St:
  Marked(n, L.From(L.Does(L.Fetch.code(), n, x), x))

def Behind(+n: U32, +x: Me.St) -> Me.St:
  Op.done(n, Keyed(n, Jumped(n, x)))

# the pass comes there with a function that is known: `on` of L.Deed.after
def Known.fn(+n: U32, +z: Me.St) -> Bool:
  L.Is(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, z)

def Comes(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.V(G.Goes()), n, Jumped(n, x)) && L.Is(G.Safe(), n, Jumped(n, x)) && Known.fn(n, Behind(n, x))

# the jump goes back from a collection
def Collects(+n: U32, +x: Me.St) -> Bool:
  L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920))), n, Jumped(n, x))

# The state of the lanes there
# ----------------------------

# as L.Open.on and L.Open.off, for the cells cs
def On.with(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(L.Body(N.Turn{g, q, s, r, e, w}, l, a, cs, bs, m, p, k, c), Gc.And(Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), L.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)), N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs)),
          Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, w))))))))

def Off.with(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, bs, p, k, c), Gc.And(Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), L.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)), N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs)),
          Gc.And(L.Either.lane(l, L.Root.new(g, q, e, a, bs), Gc.And(N.Root.new(g, q, r, e, a, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0)))),
            Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Banks.now(bs, N.Prog.two(g), r, l, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), 4294967294)))))))))))

# the function that the lane goes on in is that of the call
def Place(g: N.Prog, +e: Ss.Call, +z: Me.St) -> Data:
  Hp.Ex(U32, at => Gc.And(L.Var(z, G.KF(), at), Lr.Place.at(N.Prog.nums(g), Ss.Call.fn(e), at)))

# Task.start of ./lanes_next_call.bend, where the memory that the lane sees is the memory of now, and its shown cells are those of now: the jump has just been made. For Halt this counts: the checkpoint and the shown cells are said of the memory of cs
def Start.now(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Nc.At.start(g, l, own, e, es, xs, cs, s, S.Cells.mem(cs), Se.Cells.shown(cs), k, x, u, v))))))))))))

def start(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, h: Start.now(g, ep, said, cs, bs, l, own, e, es)) -> Nc.Task.start(g, ep, said, cs, bs, l, own, e, es):
  (re, (+v, (vo, (ek, (ow, (+s, (sp, (+xs, (+k, (+x, (+u, at))))))))))) = h
  (re, (v, (vo, (ek, (ow, (s, (sp, (xs, (S.Cells.mem(cs), (Se.Cells.shown(cs), (k, (x, (u, at)))))))))))))

# the own task of the lane is at the start of the call e, in the cells cs. u: the buffers with what the lane saves
def Starts(t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +z: Me.St) -> Data:
  match t:
    case N.Turn{+g, _, _, _, +ep, _}:
      Hp.Ex(List<&2, S.Task>, xs => Hp.Ex(List<&2, S.Task>, ys => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, e => Hp.Ex(List<&2, S.Entry>, es =>
        Gc.And({N.All.tasks(a) == Al.Tasks.at(xs, Nc.Runs(l, own, e, es), ys) : List<&2, S.Task>}, Gc.And(Place(g, e, z), Start.now(g, ep, S.Said.ids(N.All.said(a)), cs, u, l, own, e, es))))))))

def Opens(+t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +z: Me.St) -> Data:
  Gc.And(L.Open(t, l, w0, a, u), Hp.Ex(S.Cells, cs => Gc.And(Gc.Alt(On.with(t, l, w0, a, u, cs), Off.with(t, l, w0, a, u, cs)), Starts(t, l, a, cs, u, z))))

# the variables of the lane there
def Lane.vars(+h: L.Here, +z: Me.St) -> Data:
  Gc.And(Gc.And(L.Known(h, z), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), z)), Gc.And(L.Wants(L.Here.l(h), L.Here.two(h), z), Gc.And(L.Var(z, G.Stage(), 0), Gc.And(L.Var(z, Ma.Run(), 1), Gc.And(L.Var(z, G.Fail(), 0), Gc.And(L.Var(z, G.Taken(), 0), L.Learns(z)))))))

# THE STATE BEHIND THE OPERATION
def Called(+h: L.Here, +z: Me.St) -> Type:
  Lane.vars(h, z) & Sigma<&2, &1, Me.St, y => {L.Does(Quiet.code(), L.Here.n(h), z) == Some{y} : Maybe<&2, Me.St>} & Sigma<&2, &1, Me.St, w => {L.Does(L.Save.code(), L.Here.n(h), y) == Some{w} : Maybe<&2, Me.St>} &
    Sigma<&2, &1, S.All, b => Sigma<&2, &1, Nat, i => N.Means(L.Here.t(h), b) & Gc.And({C.St.bs(y) == C.St.bs(z) : Mm.Buffers}, Gc.And(Opens(L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w), z), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)),
      Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(w)), Gc.And(We.Since(L.Here.t(h), L.Here.most(h), b, i, C.St.bs(w)), L.Went.now(True{}, L.Here.t(h), L.Here.l(h), L.Here.a(h), L.Here.j(h), L.Here.bs(h), b, i, C.St.bs(w)))))))>>>>

# The laws
# --------

def Bound(+h: L.Here) -> Data:
  Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h)))

# LAW, open, of the owners of the jumps: calls, notes, skips, joins, pops, last. The pass goes on from the state Behind, and this state is Called
def Behind.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Bound(h) -> L.Works(h, x) -> {Comes(L.Here.n(h), x) == True{} : Bool} -> {Collects(L.Here.n(h), x) == False{} : Bool} ->
    {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(After.code(), L.Here.n(h), Behind(L.Here.n(h), x)) : Maybe<&2, Me.St>} & Called(h, Behind(L.Here.n(h), x))

# the rest of the pass gives y
def Rest(+h: L.Here, +z: Me.St, +y: Me.St) -> Data:
  {L.Does(After.code(), L.Here.n(h), z) == Some{y} : Maybe<&2, Me.St>}

# LAW, open: the first lane stops the others, and is done with this dispatch
def Halts.law() -> Type:
  @+h: L.Here -> @+z: Me.St -> Bound(h) -> Called(h, z) -> {Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == True{} : Bool} -> Sigma<&2, &1, Me.St, y => Rest(h, z, y) & L.Over(h, y)>

# LAW, open: the first lane gets ready to make the pieces, or asks for the memory for them
def Wants.law() -> Type:
  @+h: L.Here -> @+z: Me.St -> Bound(h) -> Called(h, z) -> {Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool} -> {L.Is(G.Soon(), L.Here.n(h), z) && L.Is(G.Bare(), L.Here.n(h), z) == True{} : Bool} ->
    Sigma<&2, &1, Me.St, y => Rest(h, z, y) & L.Goal(h, y)>

# LAW, open: the lane shows its cells and offers its calls, or has no room for this
def Shows.law() -> Type:
  @+h: L.Here -> @+z: Me.St -> Bound(h) -> Called(h, z) -> {Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool} -> {L.Is(G.Soon(), L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Bare(), L.Here.n(h), z) == False{} : Bool} ->
    Sigma<&2, &1, Me.St, y => Rest(h, z, y) & L.Goal(h, y)>
