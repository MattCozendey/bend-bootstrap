# A value for the frame of an offer: the law of this kind of turn
# ===============================================================
#
# L.Turn.law of ./lanes_lane.bend for the kind joins, from what is still open, each part by its name. The turn itself is ./lanes_value_turn.bend: the lane keeps its entries, and is in the frame of the last one.
#
# PREMISES, each a law of its own, with what gives it:
#   Own.law     the state has a task for the lane, and it is at a call, with an offer; the first lane then has work that is on    the lists of the state
#   Lens.law    the state, open at the task of the lane: with a new clause for it, it is whole again   Rest.law and Fill.law of wip/lanesproof
#   Comes.law   the variables and the place of the lane, the next turn of the plain machine, and the call to which it comes    Meets.law of ./lanes_meets.bend, and the memory of now
#   After.law   the lane saves its words, and the clause of its task holds with the next call          proven: after of ./lanes_joins_after.bend
#   Count.law   the turns that the first lane has left, and what it did                                ./lanes_went.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj
import ./lanes_turn_marked.bend as Tm
import ./lanes_control.bend as Co
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_return_run.bend as Rr
import ./lanes_turn_end.bend as Te
import ./lanes_pops_given.bend as Gi
import ./lanes_beside.bend as Bs
import ./lanes_note_run.bend as Nr
import ./lanes_pops_turn.bend as Pt
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/board_text.bend as Bt
import ../../../../Shared/proofs/double.bend as D
import ../../Link/proofs/frames.bend as Fm
import ./lanes_watch.bend as Wa
import ./lanes_popped.bend as P
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/word.bend as Wd
import ./lanes_joins_turn.bend as Jt
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm
import ./lanes_pops_quiet.bend as Qu
import ./lanes_plain_goto.bend as Pg
import ./lanes_value_turn.bend as Vt
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_stays.bend as Ls
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Shader/proofs/code.bend as C
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nx
import ./lanes_plain_value.bend as Pv
import ./lanes_ends_on.bend as Eo
import ./lanes_start_saved.bend as Ns
import ./lanes_mixed.bend as Mx
import ./lanes_sizes_on.bend as Sz
import ./lanes_own_law.bend as Ow

# The parts
# ---------

# where its slice begins
def At(+h: L.Here) -> U32:
  Ko.Start(L.Here.l(h), L.Here.two(h))

def Tn(+h: L.Here) -> Nw.Turn:
  L.Here.t(h)

def Book(+h: L.Here) -> Nw.Prog:
  Nx.Prog.of(L.Here.t(h))

def Runs(+h: L.Here, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> S.Task:
  Nx.Runs(L.Here.l(h), own, c, es)

def Joins(+h: L.Here, +x: Me.St) -> Data:
  {L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}

def Saves(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  {L.Does(L.Save.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}

# what the lane has in its variables, when it works
def Works(+h: L.Here, +x: Me.St) -> Data:
  Gc.And(L.Var(x, G.Stage(), 0), Gc.And(L.Var(x, Ma.Run(), 1), Gc.And(L.Knows(h, x), Gc.And(L.Watches(L.Here.n(h), x), L.Busy(h, x)))))

# what the turn sets
def Sets.on() -> List<&2, U32>:
  Pt.Turn.of(Jt.Mid())

# the state, open at the lane, with the number i of the first lane
def Opened(+h: L.Here, +i: Nw.Far, +a: S.All, +u: Mm.Buffers) -> Data:
  L.Open.far(Some{i}, Tn(h), L.Here.l(h), L.Here.w0(h), a, u)

# this number when the lane is at a new call
def Next(+h: L.Here, +i: Nw.Far) -> Nw.Far:
  Nx.Far.next(L.Here.l(h), i)

# what the lane did
def Seen(+h: L.Here, +a: S.All, +u: Mm.Buffers) -> S.All:
  We.Seen(L.Here.two(h), a, u)

def Left(+h: L.Here, +i: Nw.Far) -> Nat:
  We.Left(L.Here.most(h), i)

def Went(+h: L.Here, +b: S.All, +j: Nw.Far, +w: Mm.Buffers) -> Data:
  We.Went(Tn(h), L.Here.l(h), Seen(h, L.Here.a(h), L.Here.now(h)), Left(h, L.Here.j(h)), L.Here.now(h), Seen(h, b, w), Left(h, j), w)

def Went.now(moved: Bool, +h: L.Here, +b: S.All, +j: Nw.Far, +w: Mm.Buffers) -> Data:
  L.Went.now(moved, Tn(h), L.Here.l(h), Seen(h, L.Here.a(h), L.Here.now(h)), Left(h, L.Here.j(h)), L.Here.now(h), Seen(h, b, w), Left(h, j), w)

# from a, i and u to b and w, at a new call
def Stepped(+h: L.Here, +a: S.All, +i: Nw.Far, +u: Mm.Buffers, +b: S.All, +w: Mm.Buffers) -> Data:
  Gc.And(We.Near(L.Here.most(h), Next(h, i)), We.Step(Nat.is_eq(L.Here.l(h), 0n), Tn(h), Seen(h, a, u), Left(h, i), u, Seen(h, b, w), Left(h, Next(h, i)), w))

def Goes.now(+h: L.Here, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +t: S.Task) -> Data:
  Nw.Task.goes.far(Some{i}, Book(h), ep, said, cs, u, t)

# when the first lane is at a call with an offer, its work is on: it did not stop, and it is not on its way back
def First.on(+h: L.Here, +i: Nw.Far, +a: S.All, +u: Mm.Buffers) -> Data:
  Gc.Alt({Nat.is_eq(L.Here.l(h), 0n) == False{} : Bool}, L.Open.on.far(Some{i}, Tn(h), L.Here.l(h), L.Here.w0(h), a, u))

# LAW, open
def Own.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: Nw.Far -> Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))) -> Joins(h, x) -> Works(h, x) -> Saves(h, x, u) -> Opened(h, i, a, C.St.bs(u)) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(u)) ->
    Hp.Ex(List<&2, S.Task>, xs => Hp.Ex(List<&2, S.Task>, ys => Hp.Ex(List<&2, S.Said>, ss => Hp.Ex(Maybe<&2, Ss.Call>, ck => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, S.Entry>, es => Hp.Ex(S.Entry, z =>
      Gc.And({a == Nx.With(xs, Runs(h, own, c, List.append(&2, S.Entry, es, [z])), ys, ss, ck) : S.All}, First.on(h, i, a, C.St.bs(u)))))))))))

def holds() -> Own.law():
  +h => +x => +u => +a => +i => +hl => +dj => +wk => +rn => +op => +ft => Ow.own(Some{i}, h, x, u, a, hl, dj, wk, rn, op, ft)

# what the turn does on the view of the lane: it writes one value, in its frames
def Wrote(+h: L.Here, +x: Me.St, +y: Me.St) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Mm.Buffers, w => Hp.Ex(U32, alt => Hp.Ex(U32, e => Gc.And(Ko.Passed(L.Here.l(h), L.Here.two(h), C.St.vs(x), C.St.bs(x), C.St.vs(y), C.St.bs(y), v, w), Gc.And(Pt.Slot(v, L.Here.two(h), alt, e), Kn.Value(v, w, alt, e)))))))

# the state is whole again when the lane is at the start of the call e, with the cells cs2, and w has what it saved
def Whole(+h: L.Here, +x: Me.St, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> Type:
  @+y: Me.St -> @+w: Me.St -> @+e: Ss.Call -> @+cs2: S.Cells -> L.Pass(L.Here.n(h), x, y) -> Saves(h, y, w) -> Wrote(h, x, y) -> Hp.Ex(Maybe<&2, S.Frames()>, w => S.Call.enters(e, w)) -> Nx.Cells.next(L.Here.l(h), Nw.Prog.layout(Book(h)), cs, cs2) ->
    Nx.Task.start(Book(h), ep, said, cs2, C.St.bs(w), L.Here.l(h), own, e, es) -> Opened(h, Next(h, i), Nx.With(xs, Runs(h, own, e, es), ys, ss, ck), C.St.bs(w))

# LAW, open
def Lens.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+xs: List<&2, S.Task> -> @+ys: List<&2, S.Task> -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+z: S.Entry -> @+i: Nw.Far ->
    Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))) -> Works(h, x) -> Saves(h, x, u) -> Opened(h, i, Nx.With(xs, Runs(h, own, c, List.append(&2, S.Entry, es, [z])), ys, ss, ck), C.St.bs(u)) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(u)) ->
      First.on(h, i, Nx.With(xs, Runs(h, own, c, List.append(&2, S.Entry, es, [z])), ys, ss, ck), C.St.bs(u)) ->
      Sigma<&2, &1, U32, ep => Sigma<&2, &1, List<&2, Nat>, said => Sigma<&2, &1, S.Cells, cs => Gc.And(S.Cells.fine(Nw.Prog.layout(Book(h)), cs), Goes.now(h, i, ep, said, cs, C.St.bs(u), Runs(h, own, c, List.append(&2, S.Entry, es, [z])))) & Whole(h, x, i, ep, said, cs, own, List.append(&2, S.Entry, es, [z]), xs, ys, ss, ck)>>>

# Where the lane is
# -----------------

# w: how many lanes there are. ws0, v0: the plain machine after this turn. s, m: its space, and the memory of now; n: how many notes
def Began(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +w: U32, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space) -> Type:
  Vt.Lane(vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0) & (@+xs: List<&2, U32> -> Vt.Read(5n, L.Here.n(h), vs, v, xs, bs) -> Vt.Few(own, es, ns, vs, v, xs, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s)) & Ko.Banked(vs)

# the plain machine is at the start of the call e, k is the word of its frames. The cells are then those of now: the memory m, and the space s, whose registers moved when the call made cells
def Comes(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +e: Ss.Call) -> Data:
  Gc.And(Gc.And(Gc.And(Nw.Scan.none(v0, L.Here.two(h)), Se.Cap.now(L.Here.l(h), s, v0, L.Here.two(h))), Gc.And(Nw.Room.now(m, s, Nw.Task.count(own, es, ns)), S.Cells.fine(Nw.Prog.layout(Book(h)), Ns.Now(L.Here.l(h), cs, m, s)))),
    Gc.And(Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, z => Gc.And(S.Vars.cpu(ws0, z), Gc.And(Nw.Prog.calls(Book(h), L.Here.l(h), e, k, z, v0, S.Cells.with(cs, m), s),
    Nw.Watched.at(S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(ns))), m, S.Space.lay(s), Se.Cells.shown(cs), S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(e))))))),
    Gc.And(Nw.Stay(Se.Open(cs), m, S.Cells.mem(cs)), Gc.And(Nw.Noted.fine(ns, e, Nw.Entries.deep(es, S.Own.depth(own))), S.Call.enters(e, Nw.Frames.last(S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(ns))), None{}))))))

# the run from the call e is not wrong. A function: it is of M.Right, and can be used once
def Safe.of(t: Nw.Turn, +e: Ss.Call) -> Type:
  match t:
    case Nw.Turn{+g, +q, _, _, _, _}:
      Ss.Ends.wrong(q, Ss.Call.step(Nw.Prog.blocks(g), e)) -> Empty

def Safe(+h: L.Here, +e: Ss.Call) -> Type:
  Safe.of(Tn(h), e)

# LAW, open. The state goes on with the call e
def Comes.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+xs: List<&2, S.Task> -> @+ys: List<&2, S.Task> -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> @+i: Nw.Far ->
    M.Right(Tn(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))) -> Joins(h, x) -> Works(h, x) -> Saves(h, x, u) -> Gc.And(S.Cells.fine(Nw.Prog.layout(Book(h)), cs), Goes.now(h, i, ep, said, cs, C.St.bs(u), Runs(h, own, c, es))) -> Nw.Means(Tn(h), Nx.With(xs, Runs(h, own, c, es), ys, ss, ck)) ->
      Sigma<&2, &1, Mm.Buffers, v => Sigma<&2, &1, U32, w => Sigma<&2, &1, List<&2, U32>, ws0 => Sigma<&2, &1, Mm.Buffers, v0 => Sigma<&2, &1, List<&2, S.Noted>, ns => Sigma<&2, &1, List<&2, Nt.Wd>, m => Sigma<&2, &1, S.Space, s => Sigma<&2, &1, Ss.Call, e =>
        Began(h, own, es, cs, C.St.vs(x), C.St.bs(x), v, w, ws0, v0, ns, m, s) & Comes(h, own, es, cs, ws0, v0, ns, m, s, e) & Safe(h, e) & Nw.Means(Tn(h), Nx.With(xs, Runs(h, own, e, es), ys, ss, ck))>>>>>>>>

# After the turn
# --------------

# the turn on the view of the lane, and the plain machine after it
def Turned(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space) -> Data:
  Gc.And(Gc.And(V.Sees(vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h))), V.Sees(ws, w, ds, At(h), Sl.Slice.size(L.Here.two(h)))), Gc.And(Gc.And(J.Runs(Ma.Turn(), vs, v, ws0, v0), Vt.Read(5n, L.Here.n(h), vs, v, xs, bs)),
    Gc.And(J.Tracks(own, es, ns, False{}, True{}, ws, w, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s), Gc.And(Gc.And(J.Sets(vs, ws, Sets.on()), J.Writes(v, w, [Te.Spot(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), U32.add(Te.Spot(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), 1)], Nil{})),
      Gc.And(Pt.Still(vs, ws), Gc.And(Po.Zeroed(ws), Gc.And(Pv.Same.turn(ws0, v0, ws, w), Gc.And(Gc.Le(J.Offered(own, es), 8n), Vt.Slot(v, L.Here.two(h), xs)))))))))

# the cells of the state after the turn: the places of the others are as cs has them, which is not what m has there
def After(+h: L.Here, +cs: S.Cells, +m: List<&2, Nt.Wd>, +s: S.Space) -> S.Cells:
  Mx.Cells.mix(L.Here.l(h), Nw.Prog.layout(Book(h)), S.Cells.mem(cs), Ns.Now(L.Here.l(h), cs, m, s))

# LAW, open
def After.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+ep: U32 -> @+said: List<&2, Nat> -> @+cs: S.Cells -> @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @+ws0: List<&2, U32> -> @+v0: Mm.Buffers -> @+xs: List<&2, U32> ->
    @+ns: List<&2, S.Noted> -> @+m: List<&2, Nt.Wd> -> @+s: S.Space -> @+e: Ss.Call -> @+i: Nw.Far -> Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(u)) -> Nw.Loaded(Tn(h), C.St.bs(u)) -> Works(h, x) -> Saves(h, x, u) -> Gc.And(S.Cells.fine(Nw.Prog.layout(Book(h)), cs), Goes.now(h, i, ep, said, cs, C.St.bs(u), Runs(h, own, c, es))) ->
      Turned(h, own, es, cs, C.St.vs(x), C.St.bs(x), ws, ds, v, w, ws0, v0, xs, ns, m, s) -> Comes(h, own, es, cs, ws0, v0, ns, m, s, e) ->
        Hp.Ex(Me.St, z => Gc.And(Saves(h, Me.St{ws, ds}, z), Gc.And(Nx.Cells.next(L.Here.l(h), Nw.Prog.layout(Book(h)), cs, After(h, cs, m, s)), Nx.Task.start(Book(h), ep, said, After(h, cs, m, s), C.St.bs(z), L.Here.l(h), own, e, es))))

# LAW, open. i: the number of the first lane before the turn
def Count.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+y: Me.St -> @+u: Me.St -> @+w: Me.St -> @+xs: List<&2, S.Task> -> @+ys: List<&2, S.Task> -> @+ss: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+e: Ss.Call -> @+i: Nw.Far ->
    Safe(h, e) -> Joins(h, x) -> L.Pass(L.Here.n(h), x, y) -> Saves(h, x, u) -> Saves(h, y, w) -> Opened(h, i, Nx.With(xs, Runs(h, own, c, es), ys, ss, ck), C.St.bs(u)) -> Opened(h, Next(h, i), Nx.With(xs, Runs(h, own, e, es), ys, ss, ck), C.St.bs(w)) -> We.Near(L.Here.most(h), i) ->
      Stepped(h, Nx.With(xs, Runs(h, own, c, es), ys, ss, ck), i, C.St.bs(u), Nx.With(xs, Runs(h, own, e, es), ys, ss, ck), C.St.bs(w))

# What the lane has in its variables
# ----------------------------------

def failed(+h: L.Here, +x: Me.St, k: L.Knows(h, x)) -> L.Var(x, G.Fail(), 0):
  (_, (_, (_, (f, _)))) = k
  f

def tracked(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +hole: Bool, +enters: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, +s: S.Space, t: J.Tracks(own, es, ns, hole, enters, vs, v, n, ms, two, cs, s)) -> S.Vars.has(vs, G.Rel(), Ko.Rel(two)):
  match cs t:
    case S.Cells{_, _, _, _} Tuple{_, Tuple{Tuple{a, _}, _}}:
      a

# LEMMA
def after.knows(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +r: Le.Room(vs), +r2: Le.Room(ws), +f: Fn.Fits(Nat.add(Nat.mul(L.Here.l(h), Ko.Size(L.Here.two(h))), Ko.Size(L.Here.two(h)))), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +hb: Ko.Banked(vs), +lw: Pt.Long(ws), +c: Nat, +hc: Gc.Le(c, 24n), +he: S.Vars.has(vs, G.Ent(), Gr.U(c)), +la: S.Vars.has(vs, G.Late.var(), 0), +wo: Mm.Buffers, +so: V.Sees(ws, wo, ds, At(h), Ko.Size(L.Here.two(h))), +st: S.Control.is(wo, 0, 0), +zz: Po.Zeroed(ws), +pa: L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, ds}), +j: J.Sets(vs, ws, Sets.on()),
  wv: Works(h, Me.St{vs, bs}), wr: Wrote(h, Me.St{vs, bs}, Me.St{ws, ds})) -> Gc.And(L.Knows(h, Me.St{ws, ds}), Gc.And(L.Watches(L.Here.n(h), Me.St{ws, ds}), L.Busy(h, Me.St{ws, ds}))):
  match wv wr:
    case Tuple{_, Tuple{_, Tuple{+kn, Tuple{wa, bu}}}} Tuple{+v, Tuple{+w, Tuple{+alt, Tuple{+e, Tuple{+p, Tuple{+sl, +wt}}}}}}:
      +l = L.Here.l(h)
      +tw = L.Here.two(h)
      (Kn.knows(h, vs, bs, ws, ds, v, w, Sets.on(), r, r2, j, f, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), hr, hb, Kn.kept(l, tw, v, w, alt, e, sl, wt), Kn.asks(l, tw, vs, bs, ws, ds, v, w, alt, e, sl, wt, p), p, Eo.ends(h, vs, bs, ws, ds, v, w, alt, e, Sets.on(), c, hc, r, r2, lw, j, {==}, {==}, {==}, hr, he, la, Eo.status(tw, ws, wo, w, ds, At(h), so, Eo.after(l, tw, vs, bs, ws, ds, v, w, p), st), zz, (p, (sl, wt)), kn), kn),
        (Kn.watches(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, ds}, Sets.on(), r, j, ({==}, ({==}, ({==}, ({==}, Unit{})))), pa, wa), Eo.busy(l, tw, vs, bs, ws, ds, v, w, alt, e, (p, (sl, wt)), bu)))

# The law
# -------

def All(+h: L.Here, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> S.All:
  Nx.With(xs, Runs(h, own, c, es), ys, ss, ck)

# what is known of the state before the turn, but for its meaning, which can be used once
def Old(+h: L.Here, +a: S.All, +i: Nw.Far, +u: Mm.Buffers) -> Data:
  Gc.And(Opened(h, i, a, u), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), u), Gc.And(Bo.Sizes(L.Here.bs(h), u), Gc.And(We.Near(L.Here.most(h), i), Went.now(False{}, h, a, i, u)))))

def kept(moved: Bool, +h: L.Here, +b: S.All, +j: Nw.Far, +w: Mm.Buffers, k: Went(h, b, j, w)) -> Went.now(moved, h, b, j, w):
  match moved:
    case True{}:
      k
    case False{}:
      Inl{k}

# what is known after it
def New(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +j: Nw.Far) -> Data:
  Gc.And(L.Knows(h, y), Gc.And(Gc.And(L.Watches(L.Here.n(h), y), L.Busy(h, y)), Gc.And(Saves(h, y, z), Gc.And(Opened(h, j, b, C.St.bs(z)), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(z)), Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(z)),
    Gc.And(We.Near(L.Here.most(h), j), Went(h, b, j, C.St.bs(z)))))))))

def walked(moved: Bool, +l: Nat, +j: Nw.Far, w: L.Walked(True{}, l, j)) -> L.Walked(moved, l, j):
  match moved:
    case True{}:
      w
    case False{}:
      Unit{}

def saved(+moved: Bool, +h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +j: Nw.Far, +wk: L.Walked(True{}, L.Here.l(h), j), me: Nw.Means(Tn(h), b), n: New(h, y, z, b, j)) -> L.Saved(moved, h, y):
  match n:
    case Tuple{Tuple{kn, Tuple{lo, _}}, Tuple{_, Tuple{sv, Tuple{op, Tuple{fi, Tuple{sz, Tuple{sn, we}}}}}}}:
      ((kn, lo), (z, (sv, (b, (j, (me, (op, (fi, (sz, ((sn, walked(moved, L.Here.l(h), j, wk)), kept(moved, h, b, j, C.St.bs(z), we)))))))))))

def ran(+vs: List<&2, U32>, +ws: List<&2, U32>, +h1: S.Vars.has(vs, Ma.Run(), 1), +h2: S.Vars.has(ws, Ma.Run(), T.D(vs, Ma.Run()))) -> S.Vars.has(ws, Ma.Run(), 1):
  %Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Me.At(U32, vs, Ma.Run(), 0), Some{1}, h1) : S.Vars.has(ws, Ma.Run(), _)
  h2

def knows(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +j: Nw.Far, n: New(h, y, z, b, j)) -> L.Knows(h, y):
  (k, _) = n
  k

def watches(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +j: Nw.Far, n: New(h, y, z, b, j)) -> Gc.And(L.Watches(L.Here.n(h), y), L.Busy(h, y)):
  (_, (w, _)) = n
  w

def goal(+h: L.Here, +vs: List<&2, U32>, +ws: List<&2, U32>, +ds: Mm.Buffers, +z: Me.St, +b: S.All, +j: Nw.Far, +wk: L.Walked(True{}, L.Here.l(h), j), +st: S.Vars.has(ws, G.Stage(), 0), +h1: S.Vars.has(vs, Ma.Run(), 1), r: Pt.Still(vs, ws), me: Nw.Means(Tn(h), b), +n: New(h, Me.St{ws, ds}, z, b, j)) -> L.Goal(h, Me.St{ws, ds}):
  match r:
    case Inl{e}:
      Inr{(e, saved(True{}, h, Me.St{ws, ds}, z, b, j, wk, me, n))}
    case Inr{e}:
      Inl{((st, (ran(vs, ws, h1, e), (knows(h, Me.St{ws, ds}, z, b, j, n), watches(h, Me.St{ws, ds}, z, b, j, n)))), saved(False{}, h, Me.St{ws, ds}, z, b, j, wk, me, n))}

def fresh(+h: L.Here, +y: Me.St, +u: Me.St, +z: Me.St, +a: S.All, +b: S.All, +i: Nw.Far, k: Gc.And(L.Knows(h, y), Gc.And(L.Watches(L.Here.n(h), y), L.Busy(h, y))), sv: Saves(h, y, z), op: Opened(h, Next(h, i), b, C.St.bs(z)), f: Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(z)), Bo.Sizes(C.St.bs(u), C.St.bs(z))), old: Old(h, a, i, C.St.bs(u)),
  t: Stepped(h, a, i, C.St.bs(u), b, C.St.bs(z))) -> New(h, y, z, b, Next(h, i)):
  match k f old t:
    case Tuple{kn, wa} Tuple{fi, sz} Tuple{_, Tuple{_, Tuple{s0, Tuple{_, we}}}} Tuple{sn, st}:
      (kn, (wa, (sv, (op, (fi, (Nx.sizes(L.Here.bs(h), C.St.bs(u), C.St.bs(z), s0, sz), (sn, Nx.went(False{}, L.Here.l(h), Tn(h), Seen(h, L.Here.a(h), L.Here.now(h)), Left(h, L.Here.j(h)), L.Here.now(h), Seen(h, a, C.St.bs(u)), Left(h, i), C.St.bs(u), Seen(h, b, C.St.bs(z)), Left(h, Next(h, i)), C.St.bs(z), we, st))))))))

# the pass, and what is known of it. y: after it
def Passed(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space) -> Data:
  Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, ds => Hp.Ex(Mm.Buffers, w => Hp.Ex(List<&2, U32>, xs => Gc.And(L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, ds}), Gc.And(Wrote(h, Me.St{vs, bs}, Me.St{ws, ds}), Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)))))))

def pass(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +h1: S.Vars.has(vs, Ma.Run(), 1), +e: {L.Does(G.Group.pass(), L.Here.n(h), Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, ds}):
  ((1, (h1, {==})), e)

def passed.of(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +w: U32, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +ws: List<&2, U32>, +u: Mm.Buffers, +h1: S.Vars.has(vs, Ma.Run(), 1),
  la: Vt.Lane(vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0), +h8: Gc.Le(J.Offered(own, es), 8n), +rd: Vt.Read(5n, L.Here.n(h), vs, v, xs, bs), +sl: Vt.Slot(v, L.Here.two(h), xs), +tr: J.Tracks(own, es, ns, False{}, True{}, ws, u, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s), +js: J.Sets(vs, ws, Sets.on()),
  +wt: J.Writes(v, u, [Te.Spot(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), U32.add(Te.Spot(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), 1)], Nil{}), +at: Gc.And(Pt.Still(vs, ws), Gc.And(Po.Zeroed(ws), Gc.And(S.Vars.has(ws, Ma.Pc(), U32.add(T.D(xs, Ma.XL()), 1)), Gc.And(S.Vars.has(ws, Ma.Fp(), T.D(xs, Ma.Alt())), S.Vars.has(ws, Ma.Alt(), T.D(xs, Ma.Fp())))))),
  +gv: Pt.Gave(v, u, Nil{}, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())), +run: J.Runs(G.Group.pass(), vs, v, ws, u), e: V.Ended(G.Group.pass(), L.Here.n(h), vs, bs, ws, u, At(h), Sl.Slice.size(L.Here.two(h)))) -> Passed(h, own, es, cs, vs, bs, v, ws0, v0, ns, m, s):
  match la rd at e:
    case Tuple{Tuple{+l, +se}, Tuple{_, Tuple{+pl, _}}} Tuple{Tuple{+hd, +jx}, Tuple{+me, +su}} Tuple{+a1, Tuple{+a2, +a3}} Tuple{+ds, Tuple{+e1, +s2}}:
      +sm = {Pv.same.turn(vs, v, xs, ws0, v0, ws, u, Sets.on(), l, Pv.value(vs, v, xs, ws0, v0, L.Here.two(h), l, hd, jx, Vt.met.goto(5n, L.Here.n(h), vs, v, xs, bs, me), su, sl, pl), gv, js, {==}, {==}, a3) : Pv.Same.turn(ws0, v0, ws, u)}
      (ws, (ds, (u, (xs, (pass(h, vs, bs, ws, ds, h1, e1), ((v, (u, (T.D(xs, Ma.Alt()), (T.D(xs, Ma.PE()), (((se, s2), (run, e1)), (sl, wt)))))), ((se, s2), ((pl, ((hd, jx), (me, su))), (tr, ((js, wt), (a1, (a2, (sm, (h8, sl))))))))))))))

def sees(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: List<&2, U32>, +u0: Mm.Buffers, la: Vt.Lane(vs, v, bs, start, size, w, ws0, u0)) -> V.Sees(vs, v, bs, start, size):
  ((_, s), _) = la
  s

def slot(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +cs: S.Cells, +s: S.Space, p: Vt.Few(own, es, ns, vs, v, xs, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), cs, s)) -> Vt.Slot(v, L.Here.two(h), xs):
  (_, (_, a)) = p
  a

def eight(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +cs: S.Cells, +s: S.Space, p: Vt.Few(own, es, ns, vs, v, xs, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), cs, s)) -> Gc.Le(J.Offered(own, es), 8n):
  (_, (a, _)) = p
  a

def passed.run(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +w: U32, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +h0: S.Vars.has(vs, G.Stage(), 0), +h1: S.Vars.has(vs, Ma.Run(), 1),
  +la: Vt.Lane(vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0), +h8: Gc.Le(J.Offered(own, es), 8n), +rd: Vt.Read(5n, L.Here.n(h), vs, v, xs, bs), +sl: Vt.Slot(v, L.Here.two(h), xs),
  k: Pt.Closed(Jt.Mid(), own, es, ns, True{}, vs, v, Nil{}, T.D(xs, Ma.XL()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s)) -> Passed(h, own, es, cs, vs, bs, v, ws0, v0, ns, m, s):
  (+ws, k1) = k
  (+u, k2) = k1
  (+run, k3) = k2
  (+tr, k4) = k3
  (+js, k5) = k4
  (+wt, k6) = k5
  (+gv, +at) = k6
  +p = {Gt.skip(Ma.V(G.Stage()), Gt.Group.boards(), G.Group.turn(), 0, 0, vs, v, ws, u, h0, run) : J.Runs(G.Group.pass(), vs, v, ws, u)}
  passed.of(h, own, es, cs, vs, bs, v, w, ws0, v0, xs, ns, m, s, ws, u, h1, la, h8, rd, sl, tr, js, wt, at, gv, p,
    V.does(G.Group.pass(), L.Here.n(h), vs, v, bs, ws, u, At(h), Sl.Slice.size(L.Here.two(h)), Gt.pass.local(), sees(vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0, la), p))

def passed.read(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +w: U32, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +h0: S.Vars.has(vs, G.Stage(), 0), +h1: S.Vars.has(vs, Ma.Run(), 1),
  +la: Vt.Lane(vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0), pl: @+xs: List<&2, U32> -> Vt.Read(5n, L.Here.n(h), vs, v, xs, bs) -> Vt.Few(own, es, ns, vs, v, xs, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s),
  r: Hp.Ex(List<&2, U32>, xs => Vt.Read(5n, L.Here.n(h), vs, v, xs, bs))) -> Passed(h, own, es, cs, vs, bs, v, ws0, v0, ns, m, s):
  (+xs, +rd) = r
  +p = {pl(xs)(rd) : Vt.Few(own, es, ns, vs, v, xs, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s)}
  passed.run(h, own, es, cs, vs, bs, v, w, ws0, v0, xs, ns, m, s, h0, h1, la, eight(h, own, es, ns, vs, v, xs, S.Cells.with(cs, m), s, p), rd, slot(h, own, es, ns, vs, v, xs, S.Cells.with(cs, m), s, p),
    Vt.joins(own, es, ns, L.Here.n(h), vs, v, xs, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s, la, rd, p))

def Es(+es: List<&2, S.Entry>, +z: S.Entry) -> List<&2, S.Entry>:
  List.append(&2, S.Entry, es, [z])

def old.open(+h: L.Here, +a: S.All, +i: Nw.Far, +u: Mm.Buffers, o: Old(h, a, i, u)) -> Opened(h, i, a, u):
  (k, _) = o
  k

def old.loaded(+h: L.Here, +a: S.All, +i: Nw.Far, +u: Mm.Buffers, o: Old(h, a, i, u)) -> Nw.Loaded(Tn(h), u):
  ((_, (_, (_, l))), _) = o
  l

def old.fits(+h: L.Here, +a: S.All, +i: Nw.Far, +u: Mm.Buffers, o: Old(h, a, i, u)) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), u):
  (_, (k, _)) = o
  k

def old.since(+h: L.Here, +a: S.All, +i: Nw.Far, +u: Mm.Buffers, o: Old(h, a, i, u)) -> We.Near(L.Here.most(h), i):
  (_, (_, (_, (k, _)))) = o
  k

def runs(+h: L.Here, +x: Me.St, w: Works(h, x)) -> L.Var(x, Ma.Run(), 1):
  (_, (k, _)) = w
  k

def turned.sets(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> J.Sets(vs, ws, Sets.on()):
  (_, (_, (_, ((k, _), _)))) = t
  k

def turned.still(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> Pt.Still(vs, ws):
  (_, (_, (_, (_, (k, _))))) = t
  k

def turned.zeroed(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> Po.Zeroed(ws):
  (_, (_, (_, (_, (_, (k, _)))))) = t
  k

def turned.rel(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> S.Vars.has(ws, G.Rel(), Ko.Rel(L.Here.two(h))):
  (_, (_, (k, _))) = t
  tracked(own, es, ns, False{}, True{}, ws, w, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s, k)

def known.long(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, w: Works(h, Me.St{vs, bs})) -> Pt.Long(vs):
  (_, (_, (((_, (_, (_, (_, k)))), _), _))) = w
  Equal.trans(Nat, List.length(&2, U32, vs), List.length(&2, U32, M.Vars(L.Here.d(h))), Nat.add(U32.to_nat(G.Vars()), 2n), k, Sz.vars.long(L.Here.d(h)))

def knows.of(+h: L.Here, +x: Me.St, w: Works(h, x)) -> L.Knows(h, x):
  (_, (_, (k, _))) = w
  k

# j: the turns that the first lane has left after it
def ended(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +a: S.All, +b: S.All, +i: Nw.Far, +ws: List<&2, U32>, +ds: Mm.Buffers, +z: Me.St, +wv: Works(h, Me.St{vs, bs}), +old: Old(h, a, i, C.St.bs(u)), +pa: L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, ds}), +js: J.Sets(vs, ws, Sets.on()), +st: Pt.Still(vs, ws), +sv: Saves(h, Me.St{ws, ds}, z), +op: Opened(h, Next(h, i), b, C.St.bs(z)), me: Nw.Means(Tn(h), b),
  +f: Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), C.St.bs(z)), Bo.Sizes(C.St.bs(u), C.St.bs(z))), +k: Gc.And(L.Knows(h, Me.St{ws, ds}), Gc.And(L.Watches(L.Here.n(h), Me.St{ws, ds}), L.Busy(h, Me.St{ws, ds}))), t: Stepped(h, a, i, C.St.bs(u), b, C.St.bs(z))) -> L.Goes(h, Me.St{vs, bs}):
  +rv = {T.room(vs, known.long(h, vs, bs, wv)) : Le.Room(vs)}
  (0n, (Me.St{ws, ds}, ((Me.St{ws, ds}, (pa, {==})), goal(h, vs, ws, ds, z, b, Next(h, i), Nx.walked(L.Here.l(h), i), T.sets.stay(vs, ws, Sets.on(), G.Stage(), 0, rv, {==}, js, K.p2.fst(L.Var(Me.St{vs, bs}, G.Stage(), 0), Gc.And(L.Var(Me.St{vs, bs}, Ma.Run(), 1), Gc.And(L.Knows(h, Me.St{vs, bs}), Gc.And(L.Watches(L.Here.n(h), Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})))), wv)), runs(h, Me.St{vs, bs}, wv), st, me, fresh(h, Me.St{ws, ds}, u, z, a, b, i, k, sv, op, f, old, t)))))

# the lane saves its words, and all is said again
def end(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +e: Ss.Call, +ws: List<&2, U32>, +ds: Mm.Buffers, +z: Me.St, +cs2: S.Cells,
  +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))), +d: Joins(h, Me.St{vs, bs}), +wv: Works(h, Me.St{vs, bs}), +su: Saves(h, Me.St{vs, bs}, u), +old: Old(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u)), whole: Whole(h, Me.St{vs, bs}, i, ep, said, cs, own, es, xs, ys, ss, ck), +pa: L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, ds}), +wr: Wrote(h, Me.St{vs, bs}, Me.St{ws, ds}), +js: J.Sets(vs, ws, Sets.on()), +st: Pt.Still(vs, ws), +kk: Gc.And(L.Knows(h, Me.St{ws, ds}), Gc.And(L.Watches(L.Here.n(h), Me.St{ws, ds}), L.Busy(h, Me.St{ws, ds}))),
  +sv: Saves(h, Me.St{ws, ds}, z), +en: Hp.Ex(Maybe<&2, S.Frames()>, w => S.Call.enters(e, w)), +nx: Nx.Cells.next(L.Here.l(h), Nw.Prog.layout(Book(h)), cs, cs2), +ts: Nx.Task.start(Book(h), ep, said, cs2, C.St.bs(z), L.Here.l(h), own, e, es), sa: Safe(h, e), me: Nw.Means(Tn(h), All(h, xs, ys, ss, ck, own, e, es)), count: Count.law()) -> L.Goes(h, Me.St{vs, bs}):
  +op = {whole(Me.St{ws, ds})(z)(e)(cs2)(pa)(sv)(wr)(en)(nx)(ts) : Opened(h, Next(h, i), All(h, xs, ys, ss, ck, own, e, es), C.St.bs(z))}
  ended(h, vs, bs, u, All(h, xs, ys, ss, ck, own, c, es), All(h, xs, ys, ss, ck, own, e, es), i, ws, ds, z, wv, old, pa, js, st, sv, op, me, Sz.sizes(h, Me.St{vs, bs}, Me.St{ws, ds}, u, z, le, knows.of(h, Me.St{vs, bs}, wv), K.p2.fst(L.Knows(h, Me.St{ws, ds}), Gc.And(L.Watches(L.Here.n(h), Me.St{ws, ds}), L.Busy(h, Me.St{ws, ds})), kk), pa, su, sv, old.fits(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u), old)),
    kk, count(h)(Me.St{vs, bs})(Me.St{ws, ds})(u)(z)(xs)(ys)(ss)(ck)(own)(c)(es)(e)(i)(sa)(d)(pa)(su)(sv)(old.open(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u), old))(op)(old.since(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u), old)))

def entered(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +e: Ss.Call, k: Comes(h, own, es, cs, ws0, v0, ns, m, s, e)) -> Hp.Ex(Maybe<&2, S.Frames()>, w => S.Call.enters(e, w)):
  (_, (_, (_, (_, a)))) = k
  (Nw.Frames.last(S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(ns))), None{}), a)

def saves(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +e: Ss.Call, +ws: List<&2, U32>, +ds: Mm.Buffers, +cs2: S.Cells, +en: Hp.Ex(Maybe<&2, S.Frames()>, w => S.Call.enters(e, w)),
  +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))), +d: Joins(h, Me.St{vs, bs}), +wv: Works(h, Me.St{vs, bs}), +su: Saves(h, Me.St{vs, bs}, u), +old: Old(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u)), whole: Whole(h, Me.St{vs, bs}, i, ep, said, cs, own, es, xs, ys, ss, ck), +pa: L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, ds}), +wr: Wrote(h, Me.St{vs, bs}, Me.St{ws, ds}), +js: J.Sets(vs, ws, Sets.on()), +st: Pt.Still(vs, ws), +kk: Gc.And(L.Knows(h, Me.St{ws, ds}), Gc.And(L.Watches(L.Here.n(h), Me.St{ws, ds}), L.Busy(h, Me.St{ws, ds}))),
  k: Hp.Ex(Me.St, z => Gc.And(Saves(h, Me.St{ws, ds}, z), Gc.And(Nx.Cells.next(L.Here.l(h), Nw.Prog.layout(Book(h)), cs, cs2), Nx.Task.start(Book(h), ep, said, cs2, C.St.bs(z), L.Here.l(h), own, e, es)))), sa: Safe(h, e), me: Nw.Means(Tn(h), All(h, xs, ys, ss, ck, own, e, es)), count: Count.law()) -> L.Goes(h, Me.St{vs, bs}):
  (+z, (+sv, (+nx, +ts))) = k
  end(h, vs, bs, u, xs, ys, ss, ck, own, c, es, i, ep, said, cs, e, ws, ds, z, cs2, le, d, wv, su, old, whole, pa, wr, js, st, kk, sv, en, nx, ts, sa, me, count)

def ent.of(+vs: List<&2, U32>, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +v: Mm.Buffers, +two: Nat, h: Ns.Tracked(own, es, ns, vs, v, two)) -> S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, ns))):
  (_, ((a, _), _)) = h
  a

# the entries, which the turn does not change
def turned.ent(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +l: Pt.Long(vs), +js: J.Sets(vs, ws, Sets.on()), t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> S.Vars.has(vs, G.Ent(), Gr.U(J.Count(own, es, ns))):
  (_, (_, (k, _))) = t
  Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, G.Ent(), 0), Me.At(U32, ws, G.Ent(), 0), Some{Gr.U(J.Count(own, es, ns))}, Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Ent(), 0), Me.At(U32, vs, G.Ent(), 0), Pv.same.sets(vs, ws, Sets.on(), G.Ent(), T.room(vs, l), {==}, {==}, js)),
    ent.of(ws, own, es, ns, w, L.Here.two(h), Ns.tracked(own, es, ns, True{}, ws, w, Nw.Prog.nums(Book(h)), Nw.Prog.marks(Book(h)), L.Here.two(h), S.Cells.with(cs, m), s, k)))

def turned.late(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +l: Pt.Long(vs), t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> S.Vars.has(vs, G.Late.var(), 0):
  (_, ((_, ((_, +jx), (((((_, ((la, _), _)), _), _), _)))), _)) = t
  %Ns.known(xs, G.Late.var(), 0, la) : S.Vars.has(vs, G.Late.var(), _)
  Vt.kept(vs, xs, G.Late.var(), l, jx, {==}, {==})

def turned.sees(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> V.Sees(ws, w, ds, At(h), Sl.Slice.size(L.Here.two(h))):
  ((_, a), _) = t
  a

# no question is open: v0 is the view of the plain machine
def turned.calm(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +xs: List<&2, U32>, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +c: S.Control.is(v0, 0, 0), t: Turned(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, xs, ns, m, s)) -> S.Control.is(w, 0, 0):
  (_, (_, (_, (_, (_, (_, ((e, _), _))))))) = t
  %Equal.sym(Mm.Buffers, w, v0, e) : S.Control.is(_, 0, 0)
  c

def comes.calm(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +e: Ss.Call, k: Comes(h, own, es, cs, ws0, v0, ns, m, s, e)) -> S.Control.is(v0, 0, 0):
  (_, ((+k1, (+z, (_, (c, _)))), _)) = k
  Ns.calm(Book(h), L.Here.l(h), e, k1, z, v0, S.Cells.with(cs, m), s, c)

# a lane watches at most 24 frames
def few(+h: L.Here, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space, +e: Ss.Call, k: Comes(h, own, es, cs, ws0, v0, ns, m, s, e)) -> Gc.Le(J.Count(own, es, ns), 24n):
  ((_, ((_, (_, (_, (_, a)))), _)), _) = k
  a

def after(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +e: Ss.Call, +v: Mm.Buffers, +ws0: List<&2, U32>, +v0: Mm.Buffers, +ns: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +s: S.Space,
  +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))), +bk: Ko.Banked(vs), +d: Joins(h, Me.St{vs, bs}), +wv: Works(h, Me.St{vs, bs}), +su: Saves(h, Me.St{vs, bs}, u), +old: Old(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u)), whole: Whole(h, Me.St{vs, bs}, i, ep, said, cs, own, es, xs, ys, ss, ck), +go: Gc.And(S.Cells.fine(Nw.Prog.layout(Book(h)), cs), Goes.now(h, i, ep, said, cs, C.St.bs(u), Runs(h, own, c, es))), +cm: Comes(h, own, es, cs, ws0, v0, ns, m, s, e), sa: Safe(h, e), p: Passed(h, own, es, cs, vs, bs, v, ws0, v0, ns, m, s),
  me: Nw.Means(Tn(h), All(h, xs, ys, ss, ck, own, e, es)), save: After.law(), count: Count.law()) -> L.Goes(h, Me.St{vs, bs}):
  (+ws, (+ds, (+w, (+rs, (+pa, (+wr, +tu)))))) = p
  +lv = {known.long(h, vs, bs, wv) : Pt.Long(vs)}
  +js = {turned.sets(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, tu) : J.Sets(vs, ws, Sets.on())}
  +rv = {T.room(vs, lv) : Le.Room(vs)}
  +hr = {(%Ls.like(vs, ws, Sets.on(), rv, js)(G.Rel())({==}) : {_ == Some{Ko.Rel(L.Here.two(h))} : Maybe<&2, U32>}; turned.rel(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, tu)) : S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h)))}
  +kk = {after.knows(h, vs, bs, ws, ds, rv, T.room(ws, Jo.long.sets(vs, ws, Sets.on(), lv, js)), Sz.fits.of(L.Here.d(h), L.Here.two(h), M.Turn.w(Tn(h)), L.Here.l(h), C.St.bs(u), le, old.fits(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u), old)), hr, bk, Jo.long.sets(vs, ws, Sets.on(), lv, js), J.Count(own, es, ns), few(h, own, es, cs, ws0, v0, ns, m, s, e, cm), turned.ent(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, lv, js, tu), turned.late(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, lv, tu), w, turned.sees(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, tu), turned.calm(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, comes.calm(h, own, es, cs, ws0, v0, ns, m, s, e, cm), tu),
    turned.zeroed(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, tu), pa, js, wv, wr) : Gc.And(L.Knows(h, Me.St{ws, ds}), Gc.And(L.Watches(L.Here.n(h), Me.St{ws, ds}), L.Busy(h, Me.St{ws, ds})))}
  saves(h, vs, bs, u, xs, ys, ss, ck, own, c, es, i, ep, said, cs, e, ws, ds, After(h, cs, m, s), entered(h, own, es, cs, ws0, v0, ns, m, s, e, cm), le, d, wv, su, old, whole, pa, wr, js, turned.still(h, own, es, cs, vs, bs, ws, ds, v, w, ws0, v0, rs, ns, m, s, tu), kk,
    save(h)(Me.St{vs, bs})(u)(own)(c)(es)(ep)(said)(cs)(ws)(ds)(v)(w)(ws0)(v0)(rs)(ns)(m)(s)(e)(i)(le)(old.fits(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u), old))(old.loaded(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u), old))(wv)(su)(go)(tu)(cm), sa, me, count)

def comes(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Nw.Far, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells,
  +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))), +d: Joins(h, Me.St{vs, bs}), +wv: Works(h, Me.St{vs, bs}), +su: Saves(h, Me.St{vs, bs}, u), +old: Old(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u)), whole: Whole(h, Me.St{vs, bs}, i, ep, said, cs, own, es, xs, ys, ss, ck), +go: Gc.And(S.Cells.fine(Nw.Prog.layout(Book(h)), cs), Goes.now(h, i, ep, said, cs, C.St.bs(u), Runs(h, own, c, es))),
  k: Sigma<&2, &1, Mm.Buffers, v => Sigma<&2, &1, U32, w => Sigma<&2, &1, List<&2, U32>, ws0 => Sigma<&2, &1, Mm.Buffers, v0 => Sigma<&2, &1, List<&2, S.Noted>, ns => Sigma<&2, &1, List<&2, Nt.Wd>, m => Sigma<&2, &1, S.Space, s => Sigma<&2, &1, Ss.Call, e =>
    Began(h, own, es, cs, vs, bs, v, w, ws0, v0, ns, m, s) & Comes(h, own, es, cs, ws0, v0, ns, m, s, e) & Safe(h, e) & Nw.Means(Tn(h), All(h, xs, ys, ss, ck, own, e, es))>>>>>>>>, save: After.law(), count: Count.law()) -> L.Goes(h, Me.St{vs, bs}):
  (+v, k1) = k
  (+w, k3) = k1
  (+ws0, k4) = k3
  (+v0, k5) = k4
  (+ns, k6) = k5
  (+m, k7) = k6
  (+s, k8) = k7
  (+e, k10) = k8
  (bg, k11) = k10
  (+la, bh) = bg
  (pl, +bk) = bh
  (+cm, k12) = k11
  (sa, me) = k12
  after(h, vs, bs, u, xs, ys, ss, ck, own, c, es, i, ep, said, cs, e, v, ws0, v0, ns, m, s, le, bk, d, wv, su, old, whole, go, cm, sa,
    passed.read(h, own, es, cs, vs, bs, v, w, ws0, v0, ns, m, s, K.p2.fst(L.Var(Me.St{vs, bs}, G.Stage(), 0), Gc.And(L.Var(Me.St{vs, bs}, Ma.Run(), 1), Gc.And(L.Knows(h, Me.St{vs, bs}), Gc.And(L.Watches(L.Here.n(h), Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})))), wv), runs(h, Me.St{vs, bs}, wv), la, pl,
      Vt.read(5n, L.Here.n(h), vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0, la, Vd.joins(L.Here.n(h), Me.St{vs, bs}, Vt.long.of(vs, v, bs, At(h), Sl.Slice.size(L.Here.two(h)), w, ws0, v0, la), d))), me, save, count)

def opened(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Nw.Far, right: M.Right(Tn(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))),
  +d: Joins(h, Me.St{vs, bs}), +wv: Works(h, Me.St{vs, bs}), +su: Saves(h, Me.St{vs, bs}, u), +old: Old(h, All(h, xs, ys, ss, ck, own, c, es), i, C.St.bs(u)), me: Nw.Means(Tn(h), All(h, xs, ys, ss, ck, own, c, es)),
  k: Sigma<&2, &1, U32, ep => Sigma<&2, &1, List<&2, Nat>, said => Sigma<&2, &1, S.Cells, cs => Gc.And(S.Cells.fine(Nw.Prog.layout(Book(h)), cs), Goes.now(h, i, ep, said, cs, C.St.bs(u), Runs(h, own, c, es))) & Whole(h, Me.St{vs, bs}, i, ep, said, cs, own, es, xs, ys, ss, ck)>>>,
  come: Comes.law(), save: After.law(), count: Count.law()) -> L.Goes(h, Me.St{vs, bs}):
  (+ep, k1) = k
  (+said, k2) = k1
  (+cs, k3) = k2
  (+go, whole) = k3
  comes(h, vs, bs, u, xs, ys, ss, ck, own, c, es, i, ep, said, cs, le, d, wv, su, old, whole, go, come(h)(Me.St{vs, bs})(u)(xs)(ys)(ss)(ck)(own)(c)(es)(ep)(said)(cs)(i)(right)(le)(d)(wv)(su)(go)(me), save, count)

# the state has a task for the lane
def tasks(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +a: S.All, +i: Nw.Far, right: M.Right(Tn(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))), +d: Joins(h, Me.St{vs, bs}), +wv: Works(h, Me.St{vs, bs}), +su: Saves(h, Me.St{vs, bs}, u), +old: Old(h, a, i, C.St.bs(u)), me: Nw.Means(Tn(h), a),
  k: Hp.Ex(List<&2, S.Task>, xs => Hp.Ex(List<&2, S.Task>, ys => Hp.Ex(List<&2, S.Said>, ss => Hp.Ex(Maybe<&2, Ss.Call>, ck => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, S.Entry>, es => Hp.Ex(S.Entry, z => Gc.And({a == Nx.With(xs, Runs(h, own, c, List.append(&2, S.Entry, es, [z])), ys, ss, ck) : S.All}, First.on(h, i, a, C.St.bs(u))))))))))),
  lens: Lens.law(), come: Comes.law(), save: After.law(), count: Count.law()) -> L.Goes(h, Me.St{vs, bs}):
  (+xs, (+ys, (+ss, (+ck, (+own, (+c, (+es, (+z, (+q, +on))))))))) = k
  +o2 = {(%q : Old(h, _, i, C.St.bs(u)); old) : Old(h, All(h, xs, ys, ss, ck, own, c, Es(es, z)), i, C.St.bs(u))}
  opened(h, vs, bs, u, xs, ys, ss, ck, own, c, Es(es, z), i, right, le, d, wv, su, o2, (%q : Nw.Means(Tn(h), _); me),
    lens(h)(Me.St{vs, bs})(u)(xs)(ys)(ss)(ck)(own)(c)(es)(z)(i)(le)(wv)(su)(old.open(h, All(h, xs, ys, ss, ck, own, c, Es(es, z)), i, C.St.bs(u), o2))(old.fits(h, All(h, xs, ys, ss, ck, own, c, Es(es, z)), i, C.St.bs(u), o2))((%q : First.on(h, i, _, C.St.bs(u)); on)), come, save, count)

def state(+h: L.Here, +vs: List<&2, U32>, +bs: Mm.Buffers, right: M.Right(Tn(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))), +d: Joins(h, Me.St{vs, bs}), +wv: Works(h, Me.St{vs, bs}), k: L.Saved(False{}, h, Me.St{vs, bs}), owns: Own.law(), lens: Lens.law(), come: Comes.law(), save: After.law(), count: Count.law()) -> L.Goes(h, Me.St{vs, bs}):
  (_, k1) = k
  (+u, k2) = k1
  (+su, k3) = k2
  (+a, k4) = k3
  (+i, k5) = k4
  (me, k6) = k5
  (+o1, (+o2, (+o3, ((+o4, _), +o5)))) = k6
  +old = {(o1, (o2, (o3, (o4, o5)))) : Old(h, a, i, C.St.bs(u))}
  tasks(h, vs, bs, u, a, i, right, le, d, wv, su, old, me, owns(h)(Me.St{vs, bs})(u)(a)(i)(le)(d)(wv)(su)(old.open(h, a, i, C.St.bs(u), old))(old.fits(h, a, i, C.St.bs(u), old)), lens, come, save, count)

def turn(+h: L.Here, x: Me.St, right: M.Right(Tn(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(Tn(h))), +d: Joins(h, x), w: L.Works(h, x), owns: Own.law(), lens: Lens.law(), come: Comes.law(), save: After.law(), count: Count.law()) -> L.Goes(h, x):
  match x d w:
    case Me.St{+vs, +bs} +d0 Tuple{+wv, k}:
      state(h, vs, bs, right, le, d0, wv, k, owns, lens, come, save, count)

# LAW Turn.law of ./lanes_lane.bend for the kind joins, from the five parts
def joins(owns: Own.law(), lens: Lens.law(), come: Comes.law(), save: After.law(), count: Count.law()) -> L.Turn.law(L.Deed.joins{}):
  +h => +x => right => +le => _ => +d => w => turn(h, x, right, le, d, w, owns, lens, come, save, count)
