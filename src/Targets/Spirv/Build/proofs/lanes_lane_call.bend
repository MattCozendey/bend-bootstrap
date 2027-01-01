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
import ../../../../Shared/proofs/kit.bend as K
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
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_grown.bend as Gw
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
def On.with(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(L.Body.far(i, N.Turn{g, q, s, r, e, w}, l, a, cs, bs, m, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), Gc.And(L.Heard.now(l, bs, N.Prog.two(g), w, cs, m, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))),
          Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, w))))))))

def Off.with(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, bs, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), N.Old.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs))),
          Gc.And(L.Either.lane(l, L.Root.stood.far(i, g, q, e, a, cs, bs), Gc.And(N.Root.stood.far(i, g, q, r, e, a, cs, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0)))),
            Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Banks.now(bs, N.Prog.two(g), r, l, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())))))))))))

# the function that the lane goes on in is that of the call
def Place(g: N.Prog, +e: Ss.Call, +z: Me.St) -> Data:
  Hp.Ex(U32, at => Gc.And(L.Var(z, G.KF(), at), Lr.Place.at(N.Prog.nums(g), Ss.Call.fn(e), at)))

# Task.start of ./lanes_next_call.bend, where the lane sees the shown cells of now: the jump has just been made. m: the memory that it sees, where the cells of Open are as cs has them. Those of another lane are not: it wrote there since its call, and the state has them as they were then
def Start.now(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Gc.And(S.Records.at(es, cs), Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Hp.Ex(H.Mem(), m => Gc.And(N.Stay(Se.Open(cs), m, S.Cells.mem(cs)), Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, u, v))))))))))))))

def start(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, h: Start.now(g, ep, said, cs, bs, l, own, e, es)) -> Nc.Task.start(g, ep, said, cs, bs, l, own, e, es):
  (re, (+v, (vo, (ek, (ow, (+s, (sp, (+m, (_, (+xs, (+k, (+x, (+u, at))))))))))))) = h
  (re, (v, (vo, (ek, (ow, (s, (sp, (xs, (m, (Se.Cells.shown(cs), (k, (x, (u, at)))))))))))))

# the call e is not the end of the program: no jump goes there, as the turn of the program ends in the same pass
def Live(e: Ss.Call) -> Data:
  match e:
    case Ss.Call.done{_}:
      Empty
    case _:
      Unit

# the first lane has made a turn, so at the start of a call the number of its turns since then is 0, and it collects nothing (Nc.Far.next)
def Begun(l: Nat, i: Maybe<&2, N.Far>) -> Data:
  match l i:
    case 0n Some{+j}:
      {j == N.Far.on{0n, False{}} : N.Far}
    case _ _:
      Unit

def begun(l: Nat, +i: N.Far) -> Begun(l, Some{Nc.Far.next(l, i)}):
  match l:
    case 0n:
      {==}
    case 1n+_:
      Unit{}

# the own task of the lane is at the start of the call e, in the cells cs. i: the number of the first lane. u: the buffers with what the lane saves
def Starts(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +z: Me.St) -> Data:
  match t:
    case N.Turn{+g, _, _, _, +ep, _}:
      Hp.Ex(List<&2, S.Task>, xs => Hp.Ex(List<&2, S.Task>, ys => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, e => Hp.Ex(List<&2, S.Entry>, es =>
        Gc.And({N.All.tasks(a) == Al.Tasks.at(xs, Nc.Runs(l, own, e, es), ys) : List<&2, S.Task>}, Gc.And(Place(g, e, z), Gc.And(Gc.And(Live(e), Begun(l, i)), Start.now(g, ep, S.Said.ids(N.All.said(a)), cs, u, l, own, e, es)))))))))

def Opens(+i: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +z: Me.St) -> Data:
  Gc.And(L.Open.far(i, t, l, w0, a, u), Hp.Ex(S.Cells, cs => Gc.And(Gc.Alt(On.with(i, t, l, w0, a, u, cs), Off.with(i, t, l, w0, a, u, cs)), Starts(i, t, l, a, cs, u, z))))

# the variables of the lane there
def Lane.vars(+h: L.Here, +z: Me.St) -> Data:
  Gc.And(Gc.And(L.Known(h, z), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), z)), Gc.And(L.Wants(L.Here.l(h), L.Here.two(h), z), Gc.And(L.Var(z, G.Stage(), 0), Gc.And(L.Var(z, Ma.Run(), 1), Gc.And(L.Var(z, G.Fail(), 0), Gc.And(L.Var(z, G.Taken(), 0), Gc.And(L.Learns(z),
    Gc.And(N.Lane.link(C.St.bs(z), L.Here.two(h), L.Here.l(h), G.At.epoch(), L.Turn.e(L.Here.t(h))), Gc.And(L.Stops(L.Here.l(h), L.Turn.e(L.Here.t(h))), Gc.And(L.Sound(L.Here.n(h), z), L.Alone(L.Here.l(h), L.Here.two(h), C.St.bs(z))))))))))))

# The frame that the lane watches, and its phase, are those of the last entry when the pass is over. Either Top looks at them at the end of this pass (Again); or it has looked at them just now; or the jump left them, and they are
# those of some passes ago, as L.Watches says it. y: that state, x: where this pass begins, c: what comes behind z in it
def Same.four(+y: Me.St, +z: Me.St) -> Data:
  Gc.And(L.Same.var(y, z, G.Ent()), Gc.And(L.Same.var(y, z, G.Fc()), Gc.And(L.Same.var(y, z, G.Watch()), L.Same.var(y, z, G.Phase()))))

def Runs.test(+n: U32, +x: Me.St) -> Data:
  Hp.Ex(U32, a => Gc.And({Me.Exp.eval(Pa.Test(), n, C.St.vs(x), C.St.bs(x)) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool}))

def Since.then(+c: Sh.Code, +n: U32, +z: Me.St) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Me.St, y => Hp.Ex(Me.St, x => Gc.And(L.Passes(j, n, y, x), Gc.And(Runs.test(n, x), Gc.And({L.Run(Pa.Pass(), n, x) == L.Does(c, n, z) : Maybe<&2, Me.St>}, Gc.And(L.Stays(G.Top(), n, y), Same.four(y, z))))))))

# in the third case the phase must be the word that the slice has now, as L.Knows wants it
def Looks.by(+c: Sh.Code, +n: U32, +z: Me.St) -> Data:
  Gc.Alt(L.Var(z, G.Again(), 1), Gc.And(L.Var(z, G.Again(), 0), Gc.Alt(L.Stays(G.Top(), n, z), Gc.And(Since.then(c, n, z), L.Stays(L.Phase.code(), n, z)))))

def Looks(+n: U32, +z: Me.St) -> Data:
  Looks.by(After.code(), n, z)

# from y to x, and from x to z
def same.var(+y: Me.St, +x: Me.St, +z: Me.St, +i: U32, p: L.Same.var(y, x, i), q: L.Same.var(x, z, i)) -> L.Same.var(y, z, i):
  match p q:
    case Tuple{+a, Tuple{+ya, +xa}} Tuple{+b, Tuple{+xb, +zb}}:
      (a, (ya, (%Equal.sym(U32, a, b, K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, C.St.vs(x), i, 0), Some{b}, Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(x), i, 0), Some{a}, xa), xb))) : L.Var(z, i, _); zb)))

def same.four(+y: Me.St, +x: Me.St, +z: Me.St, p: Same.four(y, x), q: Same.four(x, z)) -> Same.four(y, z):
  match p q:
    case Tuple{a1, Tuple{a2, Tuple{a3, a4}}} Tuple{b1, Tuple{b2, Tuple{b3, b4}}}:
      (same.var(y, x, z, G.Ent(), a1, b1), (same.var(y, x, z, G.Fc(), a2, b2), (same.var(y, x, z, G.Watch(), a3, b3), same.var(y, x, z, G.Phase(), a4, b4))))

def looks.of(+n: U32, +x: Me.St, +z: Me.St, +run: L.Var(x, Ma.Run(), 1), w: L.Watches(n, x), +e: {L.Run(Pa.Pass(), n, x) == L.Does(After.code(), n, z) : Maybe<&2, Me.St>}, +a: L.Var(z, G.Again(), 0), +s: Same.four(x, z), +p: L.Stays(L.Phase.code(), n, z)) -> Looks(n, z):
  match w:
    case (+j, (+y, (ps, (st, f)))):
      Inr{(a, Inr{((j, (y, (x, (ps, ((1, (run, {==})), (e, (st, same.four(y, x, z, f, s)))))))), p)})}

# FOR A JUMP THAT CHANGES NO ENTRY
def looks(+h: L.Here, +x: Me.St, +z: Me.St, w: L.Works(h, x), +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(After.code(), L.Here.n(h), z) : Maybe<&2, Me.St>}, +a: L.Var(z, G.Again(), 0), +s: Same.four(x, z), +p: L.Stays(L.Phase.code(), L.Here.n(h), z)) -> Looks(L.Here.n(h), z):
  match w:
    case ((_, (+run, (_, (w, _)))), _):
      looks.of(L.Here.n(h), x, z, run, w, e, a, s, p)

# THE JUMP WRITES INTO THE WORDS OF THE CALL. The function at f takes n of them, and the frame begins at p. Behind them a stop writes where the lane goes on (Collect of ../../Machine/group.bend)
def Aimed(+z: Me.St, +i: Nat) -> Data:
  Hp.Ex(U32, f => Hp.Ex(U32, p => Hp.Ex(U32, n => Hp.Ex(U32, y => Gc.And(Gc.And(L.Var(z, G.KF(), f), L.Var(z, Ma.Fp(), p)), Gc.And(Gc.And({Me.Read(C.St.bs(z), 3, f) == Some{n} : Maybe<&2, U32>}, L.Var(z, Ma.Many.var(), y)), Gc.Le(Nat.add(Nat.double(U32.to_nat(y)), i), Nat.double(Nat.add(U32.to_nat(p), U32.to_nat(n))))))))))

# the operation is no test (number 0 to 5). Behind a test the end of the pass writes Next again (Tested of ../../Machine/impl.bend), and a stop would lose the place of its collection (../../../../../handover/worker/halts_at_false.txt)
def Untested(+z: Me.St) -> Data:
  Hp.Ex(U32, c => Gc.And(L.Var(z, Ma.Code(), c), {U32.is_lt(U32.and(c, 127), 6) == False{} : Bool}))

# where the end of the pass writes the values of the jump (Given of ../../Machine/impl.bend): one or two of them, in the frames of the lane
def Slot(+two: Nat, +z: Me.St) -> Data:
  Gc.And(Untested(z), Hp.Ex(U32, a => Hp.Ex(U32, b => Hp.Ex(Nat, i => Gc.And(Gc.And(L.Var(z, Ma.To(), a), L.Var(z, Ma.PD(), b)), Gc.And({Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{Gr.U(i)} : Maybe<&2, U32>}, Gc.And(Gc.Le(64n, i),
    Gc.And(Gc.Alt(Gc.And(L.Var(z, Ma.Many.var(), 1), Gc.Le(2n+i, Sl.Slice.links(two))), Gc.And(L.Var(z, Ma.Many.var(), 2), Gc.Le(4n+i, Sl.Slice.links(two)))), Aimed(z, i)))))))))

# a lane watches at most 24 frames
def Few(+z: Me.St) -> Data:
  Hp.Ex(Nat, e => Gc.And(L.Var(z, G.Ent(), Gr.U(e)), Gc.Le(e, 24n)))

# a first lane that has the program at hand came here by a step of it, or by one pass fewer
def Called.first(+h: L.Here, +b: S.All, +u: Mm.Buffers) -> Data:
  L.Either.lane(L.Here.l(h), We.When.runs(b, We.Goes(L.Here.t(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), b, u), u)), Unit)

# what the turn has done up to here
def Called.moved(+h: L.Here, +b: S.All, +i: N.Far, +u: Mm.Buffers) -> Type:
  Gw.Grown(L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), b, We.Left(L.Here.most(h), i), u) & Called.first(h, b, u)

# The state behind the operation, when c comes in this pass
def Called.by(+c: Sh.Code, +h: L.Here, +z: Me.St) -> Type:
  Gc.And(Gc.And(Lane.vars(h, z), L.Busy(h, z)), Gc.And(Looks.by(c, L.Here.n(h), z), Gc.And(Slot(L.Here.two(h), z), Few(z)))) & Sigma<&2, &1, Me.St, y => {L.Does(Quiet.code(), L.Here.n(h), z) == Some{y} : Maybe<&2, Me.St>} & Sigma<&2, &1, Me.St, w => {L.Does(L.Save.code(), L.Here.n(h), y) == Some{w} : Maybe<&2, Me.St>} &
    Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Called.moved(h, b, i, C.St.bs(w)) &
      Gc.And(Opens(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w), z), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)),
      Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(w)), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(True{}, L.Here.l(h), i)), L.Went.now(True{}, L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), b, C.St.bs(w)), We.Left(L.Here.most(h), i), C.St.bs(w))))))>>>>

# THE STATE BEHIND THE OPERATION
def Called(+h: L.Here, +z: Me.St) -> Type:
  Called.by(After.code(), h, z)

# The laws
# --------

def Bound(+h: L.Here) -> Data:
  Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h)))

# LAW, open, of the owners of the jumps: calls, notes, skips, joins, pops, last. The pass goes on from the state Behind, and this state is Called
def Behind.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Bound(h) -> L.Works(h, x) -> {Comes(L.Here.n(h), x) == True{} : Bool} -> {Collects(L.Here.n(h), x) == False{} : Bool} ->
    {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(After.code(), L.Here.n(h), Behind(L.Here.n(h), x)) : Maybe<&2, Me.St>} & Called(h, Behind(L.Here.n(h), x)) & M.Knows(L.Here.t(h))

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
  @+h: L.Here -> @+z: Me.St -> Bound(h) -> Called(h, z) -> M.Knows(L.Here.t(h)) -> {Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool} -> {L.Is(G.Soon(), L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Bare(), L.Here.n(h), z) == False{} : Bool} ->
    Sigma<&2, &1, Me.St, y => Rest(h, z, y) & L.Goal(h, y)>
