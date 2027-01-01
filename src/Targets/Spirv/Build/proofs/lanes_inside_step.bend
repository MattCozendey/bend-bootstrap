# From what a pass does to the state behind it
# ============================================
#
# Kind.law of ./lanes_stay_kind.bend from two laws on the pass alone. Each is told the whole state before it, with the cells and the task of the lane named, and gives what the pass did (Move and Halt of ./lanes_inside_open.bend).
#
#   Run.law     PREMISE: a lane in its task
#   Halt.law    PREMISE: the first lane in a stop
#   steps       Step.law from them. The first lane is never in the state off, for that has the next epoch; and in a stop no lane from 1 on works

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_bridge.bend as Br
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_told.bend as Rd
import ./lanes_rest_boards.bend as Rb
import ./lanes_lane_call.bend as Lc
import ./lanes_room_rest.bend as Rm
import ./lanes_lane_quiet.bend as Lq
import ./lanes_end_law.bend as El
import ../../Machine/proofs/lens.bend as Len
import ./lanes_end_ids.bend as Id
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_quits_saves.bend as Qs
import ./lanes_grows.bend as Gg9
import ./lanes_inside_law.bend as I
import ./lanes_stay_kind.bend as Sk
import ./lanes_next_opens.bend as Nx
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_count.bend as Co
import ./lanes_inside_find.bend as Fi
import ./lanes_inside_on.bend as On
import ./lanes_inside_off.bend as Of
import ./lanes_inside_rest.bend as Rs
import ./lanes_inside_open.bend as Op
import ./lanes_inside_busy.bend as Bu

def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Prog(t: N.Turn) -> N.Prog:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      g

def Fix(t: N.Turn) -> Ss.Fix:
  match t:
    case N.Turn{_, q, _, _, _, _}:
      q

# The laws on the pass
# --------------------

# the pass, and what is seen of it from outside. In u the lane has saved its words before it, in z behind it
def Past(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +y: Me.St, +z: Me.St) -> Data:
  Gc.And(Gc.And(L.Pass(L.Here.n(h), x, y), I.Behind(h, y)), Gc.And(I.Saves(h, y, z), Gc.And(Co.Same(L.Here.two(h), a, C.St.bs(u), C.St.bs(z)),
    Gc.And(We.Near(L.Here.most(h), I.Next(L.Here.l(h), i)), Co.Turns(L.Here.l(h), I.Left(h, i), I.Left(h, I.Next(L.Here.l(h), i)))))))

# the state before the pass, with its cells named
def Open(+h: L.Here, +a: S.All, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(L.Body.far(Some{i}, I.Tn(h), L.Here.l(h), a, cs, u, m, p, k, c), Al.Reads(I.Tn(h), L.Here.l(h), L.Here.w0(h), a, cs, u, m, p, k, c)))))),
    Lc.Off.with(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, u, cs))

def Ran(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Type:
  Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z => Gc.And(Past(h, x, u, a, i, y, z), Op.Move(Some{I.Next(L.Here.l(h), i)}, L.Here.l(h), own, c, es, Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), C.St.bs(z))) & On.Up(L.Here.l(h), C.St.bs(u), C.St.bs(z))>>

# LAW, open
def Run.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ts() -> @+ys: Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> I.Works(h, x) -> I.Saves(h, x, u) -> I.Old(h, a, i, C.St.bs(u)) ->
    Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)) -> Open(h, a, i, cs, C.St.bs(u)) -> {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : Ts()} -> N.Task.goes.far(Some{i}, Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es)) ->
      L.OneOf(N.Means(I.Tn(h), a) & Ran(h, x, u, a, i, cs, own, c, es), Sk.Goes(h, x, u, a, Some{cs}))

def Halted(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  Hp.Ex(Me.St, y => Hp.Ex(Me.St, z => Hp.Ex(Re.Spots(), ps => Gc.And(Past(h, x, u, a, i, y, z), Op.Halt(I.Next(0n, i), Prog(I.Tn(h)), Fix(I.Tn(h)), a, ps, C.St.bs(u), C.St.bs(z))))))

# LAW, open
def Halt.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> {L.Here.l(h) == 0n : Nat} -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> I.Works(h, x) -> I.Saves(h, x, u) -> I.Old(h, a, i, C.St.bs(u)) ->
    Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)) -> L.Open.stop.far(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, C.St.bs(u)) -> L.OneOf(N.Means(I.Tn(h), a) & Halted(h, x, u, a, i), Sk.Goes(h, x, u, a, None{}))

# The state behind the pass
# -------------------------

def Mst() -> Data:
  Maybe<&2, Me.St>

def H(+t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers) -> L.Here:
  L.Here{t, d, l, w0, most, b, j, b0}

# of some cells
def Fine(w: Sk.Cells(), +y: Rt.Layout) -> Data:
  match w:
    case Some{+cs}:
      Gc.And(S.Cells.fine(y, cs), Gc.And(N.Spaces.order(N.Cells.lanes(cs), y), N.Spaces.few(N.Cells.lanes(cs))))
    case None{}:
      Unit

# the state behind the pass, for the same cells w and the same tasks a
def Stays(+w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  Hp.Ex(Me.St, y => Hp.Ex(Me.St, z => Gc.And(Past(h, x, u, a, i, y, z), Gc.And(Gc.And(S.All.once(a), Fine(w, N.Prog.layout(Sk.Prog(h)))), Gc.And(I.Opened(h, I.Next(L.Here.l(h), i), a, C.St.bs(z)), Sk.With(w, h, I.Next(L.Here.l(h), i), a, C.St.bs(z)))))))

# the lane goes on in its call, or the pass is one of another owner
def Step(+w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Type:
  L.OneOf(N.Means(I.Tn(h), a) & Stays(w, h, x, u, a, i), Sk.Goes(h, x, u, a, w))

def turned(w: Sk.Cells(), +h: L.Here, +u: Mm.Buffers, f: Fine(w, N.Prog.layout(Sk.Prog(h)))) -> Sk.Turned(w, w, h, u):
  match w f:
    case Some{+cs} Tuple{+f, Tuple{+o, +k}}:
      Sk.moved(h, u, cs, cs, (Nil{}, (Nil{}, (Dr.cells(N.Prog.layout(Sk.Prog(h)), L.Here.l(h), cs, f, o, k), (Inl{{==}}, Gg9.grows.same(h, cs))))))
    case None{} _:
      Unit{}

def tasked(w: Sk.Cells(), +l: Nat, +ts: Ts()) -> Sk.Tasked(w, l, ts, ts):
  match w:
    case Some{_}:
      Inl{{==}}
    case None{}:
      Unit{}

def ends(+w: Sk.Cells(), +h: L.Here, +u: Me.St, +y: Me.St, +z: Me.St, +a: S.All, +j: N.Far, o: Sk.With(w, h, j, a, C.St.bs(z)), f: Fine(w, N.Prog.layout(Sk.Prog(h))), r: Gc.Alt(I.Works(h, y), L.Stopped(L.Here.n(h), y)), n: @+moved: Bool -> I.New(moved, h, y, z, a, j)) -> Sk.Ends(h, w, a, u, y, z, a, j):
  match r:
    case Inl{k}:
      (w, ((o, turned(w, h, C.St.bs(u), f)), Inl{((k, n(False{})), tasked(w, L.Here.l(h), N.All.tasks(a)))}))
    case Inr{k}:
      (w, ((o, turned(w, h, C.St.bs(u), f)), Inr{(k, n(True{}))}))

def goes(+w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, me: N.Means(I.Tn(h), a), +le: I.Wide(h), +wk: I.Works(h, x), +su: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), s: Stays(w, h, x, u, a, i)) -> Sk.Goes(h, x, u, a, w):
  (_, (+f0, _)) = old
  (+y, (+z, (((+pa, ((+k0, +k1), r)), (+sv, (+sm, (+ne, +tu)))), ((+on, +fi), (+op, +o))))) = s
  +f = {I.sizes(h, x, y, u, z, le, I.known.of(h, x, wk), k0, pa, su, sv, f0) : Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(I.Tn(h)), C.St.bs(z)), Bo.Sizes(C.St.bs(u), C.St.bs(z)))}
  (0n, (y, (z, (a, (I.Next(L.Here.l(h), i), (me, ((y, (pa, {==})), ends(w, h, u, y, z, a, I.Next(L.Here.l(h), i), o, fi, r, +moved => I.new(moved, h, y, u, z, a, i, (k0, k1), sv, op, on, sm, ne, tu, f, old)))))))))

def step(+w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +le: I.Wide(h), +wk: I.Works(h, x), +su: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), s: Step(w, h, x, u, a, i)) -> Sk.Goes(h, x, u, a, w):
  match s:
    case Inl{Tuple{me, k}}:
      goes(w, h, x, u, a, i, me, le, wk, su, old, k)
    case Inr{g}:
      g

def stays(+w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +y: Me.St, +z: Me.St, +on: S.All.once(a), fi: Fine(w, N.Prog.layout(Sk.Prog(h))), p: Past(h, x, u, a, i, y, z), op: Gc.And(I.Opened(h, I.Next(L.Here.l(h), i), a, C.St.bs(z)), Sk.With(w, h, I.Next(L.Here.l(h), i), a, C.St.bs(z)))) -> Stays(w, h, x, u, a, i):
  (y, (z, (p, ((on, fi), op))))

# what the state before the pass gives in each kind
def Fact(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(Gc.Le(wd, 64n), Gc.And(Gc.Le(w0, 64n), S.Yes(U32.is_lt(r, 2)))), Gc.And(Op.Quiet(l, u), Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, u)))

def close.on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells, h: Gc.And(L.Open.far(Some{I.Next(l, i)}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w), Lc.On.with(Some{I.Next(l, i)}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs))) ->
    Gc.And(L.Open.far(Some{I.Next(l, i)}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w), Nx.Open.with(I.Next(l, i), N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs)):
  (o, k) = h
  (o, Inl{k})

def close.off(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +n: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells, h: Gc.And(L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, a, w), Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, a, w, cs))) ->
    Gc.And(L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, a, w), Nx.Open.with(i, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, a, w, cs)):
  (o, k) = h
  (o, Inr{k})

def on.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +ts: Ts(), +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +cs: S.Cells, +xs: Ts(), +ys: Ts(), +own: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Es(), +m: U32, +p: U32, +k: U32, +c: U32, +on: S.All.once(S.All{ts, sd, ck}), +fi: Fine(Some{cs}, N.Prog.layout(g)),
  +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(l, own, cl, es), ys) : Ts()}, f: Fact(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u)), +body: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, sd, ck}, cs, C.St.bs(u), m, p, k, c), rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, cs, C.St.bs(u), m, p, k, c),
  ra: Ran(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i, cs, own, cl, es)) -> Stays(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  ((hw, (h0, hr)), (qu, re)) = f
  (+y, r1) = ra
  (+z, r2) = r1
  (r3, up) = r2
  (pa, +mv) = r3
  stays(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i, y, z, on, fi, pa, close.on(i, g, q, s, r, e, wd, l, w0, S.All{ts, sd, ck}, C.St.bs(z), cs, Op.on(i, g, q, s, r, e, wd, l, w0, ts, xs, ys, sd, ck, own, cl, es, cs, C.St.bs(u), C.St.bs(z), m, p, k, c, hw, h0, hr, eq, mv, up, qu, re, body, rd)))

# a lane from 1 on says no number, so it can name any
def numbers(+ix: N.Far, +j: Nat, g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +w: Mm.Buffers, h: N.Task.goes.far(Some{ix}, g, e, said, cs, w, Nc.Runs(1n+j, own, c, es))) -> N.Task.goes.far(None{}, g, e, said, cs, w, Nc.Runs(1n+j, own, c, es)):
  match g h:
    case N.Prog{_, _, _, _, _, _} h:
      h

def numbered(+ix: N.Far, +j: Nat, g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +w: Mm.Buffers, h: N.Task.goes.far(None{}, g, e, said, cs, w, Nc.Runs(1n+j, own, c, es))) -> N.Task.goes.far(Some{ix}, g, e, said, cs, w, Nc.Runs(1n+j, own, c, es)):
  match g h:
    case N.Prog{_, _, _, _, _, _} h:
      h

def moves(+ix: N.Far, +j: Nat, +g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, mv: Op.Move(Some{ix}, 1n+j, own, c, es, g, e, said, cs, u, w)) -> Op.Move(None{}, 1n+j, own, c, es, g, e, said, cs, u, w):
  (a, (b, (d, (f, go)))) = mv
  (a, (b, (d, (f, numbers(ix, j, g, own, c, es, e, said, cs, w, go)))))

def off.of(rule: Of.Still.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +n: Nat, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +t0: S.Task, +ts: Ts(), +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +cs: S.Cells, +xs: Ts(), +ys: Ts(), +own: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Es(), +on: S.All.once(S.All{Con{t0, ts}, sd, ck}), +fi: Fine(Some{cs}, N.Prog.layout(g)),
  +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(1n+n, own, cl, es), ys) : Ts()}, f: Fact(N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{Con{t0, ts}, sd, ck}, C.St.bs(u)), +of: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{Con{t0, ts}, sd, ck}, C.St.bs(u), cs),
  ra: Ran(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u, S.All{Con{t0, ts}, sd, ck}, i, cs, own, cl, es)) -> Stays(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u, S.All{Con{t0, ts}, sd, ck}, i):
  ((hw, (h0, hr)), (_, re)) = f
  (+y, r1) = ra
  (+z, r2) = r1
  (r3, _) = r2
  (pa, +mv) = r3
  stays(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u, S.All{Con{t0, ts}, sd, ck}, i, y, z, on, fi, pa, close.off(i, g, q, s, r, e, wd, n, w0, S.All{Con{t0, ts}, sd, ck}, C.St.bs(z), cs, Op.off(rule, i, g, q, s, r, e, wd, n, w0, t0, ts, xs, ys, sd, ck, own, cl, es, cs, C.St.bs(u), C.St.bs(z), hw, h0, hr, on, eq, moves(i, n, g, own, cl, es, e, S.Said.ids(sd), cs, C.St.bs(u), C.St.bs(z), mv), re, of)))

def alone(+a: S.All, h: Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => {a == N.Alone(c, ck) : S.All}))) -> S.All.once(a):
  match h:
    case Tuple{+c, Tuple{+ck, +e}}:
      %Equal.sym(S.All, a, N.Alone(c, ck), e) : S.All.once(_)
      ({==}, (Unit{}, ({==}, ({==}, {==}))))

def named(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, u)) -> Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => {a == N.Alone(c, ck) : S.All})):
  match h:
    case Tuple{Tuple{+c, Tuple{+ck, Tuple{e1, _}}}, _}:
      (c, (ck, e1))

def stop.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, f: Fact(N.Turn{g, q, s, r, e, wd}, 0n, w0, a, C.St.bs(u)), +st: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, C.St.bs(u)),
  ra: Halted(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x, u, a, i)) -> Stays(None{}, H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x, u, a, i):
  ((_, (h0, +hr)), (qu, re)) = f
  (+y, (+z, (+ps, (pa, mv)))) = ra
  stays(None{}, H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x, u, a, i, y, z, alone(a, named(i, g, q, s, r, e, wd, 0n, w0, a, C.St.bs(u), st)), Unit{}, pa, Op.stop(i, g, q, s, r, e, wd, w0, a, ps, C.St.bs(u), C.St.bs(z), h0, Rb.other(r, hr), mv, qu, re, st))

# a pass of one of the two laws
def pick(+w: Sk.Cells(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, -R: Type, f: R -> Stays(w, h, x, u, a, i), o: L.OneOf(N.Means(I.Tn(h), a) & R, Sk.Goes(h, x, u, a, w))) -> Step(w, h, x, u, a, i):
  match o:
    case Inl{Tuple{me, r}}:
      Inl{(me, f(r))}
    case Inr{g}:
      Inr{g}

# The three kinds
# ---------------

def once.on(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rm.Has(g, q, a, cs, u, m)) -> S.All.once(a):
  (_, (_, (_, (_, (on, _))))) = h
  on

def fine.on(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rm.Has(g, q, a, cs, u, m)) -> Fine(Some{cs}, N.Prog.layout(g)):
  (f, (_, (o, (w, _)))) = h
  (f, (o, w))

def fine.off(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Of.Has(g, a, cs, u)) -> Fine(Some{cs}, N.Prog.layout(g)):
  ((f, (_, (o, w))), _) = h
  (f, (o, w))

def once.off(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Of.Has(g, a, cs, u)) -> S.All.once(a):
  (_, (on, _)) = h
  on

def on.run(+q0: L.Deed, rule: Run.law(q0), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: Ts(), +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(l), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u)),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, sd, ck}, cs, C.St.bs(u), m, p, k, c), +rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, cs, C.St.bs(u), m, p, k, c), fo: Fi.Found(Some{i}, ts, l, g, e, S.Said.ids(sd), cs, C.St.bs(u))) -> Step(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  (+xs, (+ys, (+own, (+cl, (+es, (+eq, +go)))))) = fo
  +h = {H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0) : L.Here}
  +a = {S.All{ts, sd, ck} : S.All}
  pick(Some{cs}, h, x, u, a, i, Ran(h, x, u, a, i, cs, own, cl, es), ra => on.of(g, q, s, r, e, wd, d, l, w0, most, b, j, b0, x, u, ts, sd, ck, i, cs, xs, ys, own, cl, es, m, p, k, c, once.on(g, q, a, cs, C.St.bs(u), m, Rm.has(Some{i}, g, q, s, r, e, wd, l, a, cs, C.St.bs(u), m, p, k, c, body)), fine.on(g, q, a, cs, C.St.bs(u), m, Rm.has(Some{i}, g, q, s, r, e, wd, l, a, cs, C.St.bs(u), m, p, k, c, body)), eq, f, body, rd, ra),
    rule(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(cl)(es)(right)(me)(le)(bd)(dq)(wk)(su)(old)(to)(Inl{(m, (p, (k, (c, (body, rd)))))})(eq)(go))

def off.run(+q0: L.Deed, rule: Run.law(q0), st: Of.Still.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +n: Nat, +t0: S.Task, +ts: Ts(), +cs: S.Cells, right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, ts}, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(1n+n), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), S.All{Con{t0, ts}, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(1n+n, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{Con{t0, ts}, sd, ck}, C.St.bs(u)),
  +of: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{Con{t0, ts}, sd, ck}, C.St.bs(u), cs), fo: Fi.Found(None{}, ts, 1n+n, g, e, S.Said.ids(sd), cs, C.St.bs(u))) -> Step(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u, S.All{Con{t0, ts}, sd, ck}, i):
  (+xs, (+ys, (+own, (+cl, (+es, (+eq, +go)))))) = fo
  +h = {H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0) : L.Here}
  +a = {S.All{Con{t0, ts}, sd, ck} : S.All}
  +at = {Tl.Tasks.at(xs, Nc.Runs(1n+n, own, cl, es), ys) : Ts()}
  pick(Some{cs}, h, x, u, a, i, Ran(h, x, u, a, i, cs, own, cl, es), ra => off.of(st, g, q, s, r, e, wd, d, n, w0, most, b, j, b0, x, u, t0, ts, sd, ck, i, cs, xs, ys, own, cl, es, once.off(g, a, cs, C.St.bs(u), Of.has(Some{i}, g, q, s, r, e, wd, 1n+n, w0, a, C.St.bs(u), cs, of)), fine.off(g, a, cs, C.St.bs(u), Of.has(Some{i}, g, q, s, r, e, wd, 1n+n, w0, a, C.St.bs(u), cs, of)), eq, f, of, ra),
    rule(h)(x)(u)(a)(i)(cs)(Con{t0, xs})(ys)(own)(cl)(es)(right)(me)(le)(bd)(dq)(wk)(su)(old)(to)(Inr{of})(Equal.cong(Ts(), Ts(), +z => Con{t0, z}, ts, at, eq))(numbered(i, n, g, own, cl, es, e, S.Said.ids(sd), cs, C.St.bs(u), go)))

def stop.run(+q0: L.Deed, halt: Halt.law(q0), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +ts: Ts(), right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(0n), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(0n, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, 0n, w0, S.All{ts, sd, ck}, C.St.bs(u)), +st: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, S.All{ts, sd, ck}, C.St.bs(u))) -> Step(None{}, H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  +h = {H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0) : L.Here}
  +a = {S.All{ts, sd, ck} : S.All}
  pick(None{}, h, x, u, a, i, Halted(h, x, u, a, i), ra => stop.of(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, a, i, f, st, ra), halt(h)(x)(u)(a)(i)({==})(right)(me)(le)(bd)(dq)(wk)(su)(old)(to)(st))

# The first lane is not in the state off
def no.vars(+two: Nat, +b: Bool, +wd: Nat, +e: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +yv: List<&2, U32>, +yb: Mm.Buffers, +rn: {L.Does(L.Save.code(), Gr.U(0n), Me.St{vs, bs}) == Some{Me.St{yv, yb}} : Mst()}, ep: N.Lane.link(bs, two, 0n, G.At.epoch(), e), h: Gc.And(S.Link.is(yb, two, G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), v: Gc.And(Len.Enough(vs), El.Vars(0n, two, b, wd, vs, bs))) -> Empty:
  match v:
    case Tuple{_, Tuple{_, Tuple{+g0, Tuple{+fx, _}}}}:
      Ol.epoch.off(two, b, wd, e, vs, bs, yv, yb, g0, fx, rn, ep, h)

def no.bit(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: List<&2, U32>, +bs: Mm.Buffers, +yv: List<&2, U32>, +yb: Mm.Buffers, +ft: M.Fits(d, N.Prog.two(g), wd, yb), +rn: {L.Does(L.Save.code(), Gr.U(0n), Me.St{vs, bs}) == Some{Me.St{yv, yb}} : Mst()},
  +h: Gc.And(S.Link.is(yb, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), k: I.Works(H(N.Turn{g, q, s, Me.Bit(r), e, wd}, d, 0n, w0, most, b, j, b0), Me.St{vs, bs})) -> Empty:
  (_, (_, ((+kn, (+lo, (_, (_, (_, (_, (_, (+ep, _)))))))), _))) = k
  no.vars(N.Prog.two(g), Bool.not(r), wd, e, vs, bs, yv, yb, rn, ep, h, El.vars.of(d, 0n, N.Prog.two(g), r, wd, vs, bs, yv, yb, {==}, rn, ft, (kn, lo)))

def no.off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x, u),
  +h: Gc.And(S.Link.is(C.St.bs(u), N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), k: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x)) -> Empty:
  match x u ft su h k:
    case Me.St{+vs, +bs} Me.St{+yv, +yb} +ft +su +h k:
      no.bit(g, q, s, U32.is_eq(r, 1), e, wd, d, w0, most, b, j, b0, vs, bs, yv, yb, ft, su, h,
        (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : I.Works(H(N.Turn{g, q, s, _, e, wd}, d, 0n, w0, most, b, j, b0), Me.St{vs, bs}); k))

# The task in each kind
# ---------------------

def found.zero(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +a: S.All, +i: N.Far, +u: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +ft: M.Fits(d, N.Prog.two(g), wd, u), +to: Bu.Told(0n, N.Prog.two(g), u), +ce: N.Cells.real(N.Prog.layout(g), u, cs), h: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, a, cs, u, m, p, k, c)) -> Fi.Found(Some{i}, N.All.tasks(a), 0n, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match to h:
    case Tuple{_, fr} Tuple{ot, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{id, _}}, _}}}}}:
      +two = N.Prog.two(g)
      +sm = {Rd.small(two, Qs.room(d, two, wd, u, ft)) : Sw.Small(two)}
      Fi.first(Some{i}, g, q, s, r, e, wd, a, cs, u, p, k, c, sm, (Qs.At(0n, two, u), Qs.view(0n, two, u, {==}, Et.longs(d, two, wd, u, ft), sm)), Id.notes.some(N.Prog.layout(g), u, cs, El.whole(d, two, wd, u, ft), ce), fr, id, ot)

def others(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(i, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> N.Others.now.far(i, N.Turn{g, q, s, r, e, wd}, 1n+l, a, N.All.tasks(a), cs, u, p, k, c):
  (ot, _) = h
  ot

def real(+g: N.Prog, +q: Ss.Fix, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rm.Has(g, q, a, cs, u, m)) -> N.Cells.real(N.Prog.layout(g), u, cs):
  (_, (re, _)) = h
  re

def found.on(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +a: S.All, +i: N.Far, +u: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, u), +to: Bu.Told(l, N.Prog.two(g), u), +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e)), +h: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Fi.Found(Some{i}, N.All.tasks(a), l, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match l hl to ep h:
    case 0n _ +to _ +h:
      found.zero(g, q, s, r, e, wd, d, a, i, u, cs, m, p, k, c, ft, to, real(g, q, a, cs, u, m, Rm.has(Some{i}, g, q, s, r, e, wd, 0n, a, cs, u, m, p, k, c, h)), h)
    case 1n++n +hl +to +ep +h:
      Fi.on(Some{i}, g, q, s, r, e, wd, n, a, cs, u, p, k, c, hl, Rd.small(N.Prog.two(g), Qs.room(d, N.Prog.two(g), wd, u, ft)), ep, to, others(Some{i}, g, q, s, r, e, wd, 1n+n, a, cs, u, m, p, k, c, h))

def found.off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +n: Nat, +w0: Nat, +a: S.All, +i: N.Far, +u: Mm.Buffers, +cs: S.Cells, +hl: Gc.Le(2n+n, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, u), +to: Bu.Told(1n+n, N.Prog.two(g), u), +ep: N.Lane.link(u, N.Prog.two(g), 1n+n, G.At.epoch(), e), h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, a, u, cs)) -> Fi.Found(None{}, S.Tasks.rest(N.All.tasks(a)), 1n+n, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match h:
    case Tuple{+p, Tuple{+k, Tuple{+c, Tuple{ot, _}}}}:
      Fi.off(g, q, s, r, e, wd, n, a, cs, u, p, k, c, hl, Rd.small(N.Prog.two(g), Qs.room(d, N.Prog.two(g), wd, u, ft)), ep, to, ot)

# in a stop only the first lane works
def no.stop(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +n: Nat, +w0: Nat, +a: S.All, +i: N.Far, +u: Mm.Buffers, -G: Type, +hl: Gc.Le(2n+n, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, u), +to: Bu.Told(1n+n, N.Prog.two(g), u), +ep: N.Lane.link(u, N.Prog.two(g), 1n+n, G.At.epoch(), e), h: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, a, u)) -> G:
  match h:
    case Tuple{_, Tuple{la, _}}:
      Fi.stop(N.Turn{g, q, s, r, e, wd}, g, e, 2n+n, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, u, 0, 0, 0, n, G, hl, Rd.small(N.Prog.two(g), Qs.room(d, N.Prog.two(g), wd, u, ft)), ep, to, la)

def off.epoch(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: L.Open.off.far(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, u)) -> Gc.And(S.Link.is(u, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{ep, _}, Tuple{_, Tuple{lt, _}}}}}}}}}}:
      (ep, lt)

# Together
# --------

def off.none(+g: N.Prog, +e: U32, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, -G: Type, h: Fi.Found(None{}, Nil{}, 1n+n, g, e, said, cs, u)) -> G:
  (+xs, (+ys, (+own, (+cl, (+es, (+eq, _)))))) = h
  K.ff(G, Op.busy(Nil{}, xs, ys, 1n+n, own, cl, es, eq))

def off.at(+q0: L.Deed, rule: Run.law(q0), st: Of.Still.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +n: Nat, +ts: Ts(), +cs: S.Cells, right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(1n+n), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(1n+n, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{ts, sd, ck}, C.St.bs(u)),
  +of: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+n, w0, S.All{ts, sd, ck}, C.St.bs(u), cs), fo: Fi.Found(None{}, S.Tasks.rest(ts), 1n+n, g, e, S.Said.ids(sd), cs, C.St.bs(u))) -> Step(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  match ts me old of fo:
    case Nil{} _ _ _ fo:
      off.none(g, e, n, S.Said.ids(sd), cs, C.St.bs(u), Step(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u, S.All{Nil{}, sd, ck}, i), fo)
    case Con{+t0, +rest} me +old +of fo:
      off.run(q0, rule, st, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, n, t0, rest, cs, right, me, le, bd, dq, wk, su, old, to, f, of, fo)

def off.any(l: Nat, +q0: L.Deed, rule: Run.law(q0), st: Of.Still.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +ts: Ts(), right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(l), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)), +cs: S.Cells, +h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u), cs)) -> Step(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  match l le bd dq wk su old to f hl ep h:
    case 0n _ _ _ +wk +su _ _ _ _ _ +h:
      Empty.absurd(Step(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i), no.off(g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, hr, ft, su, off.epoch(Some{i}, g, q, s, r, e, wd, 0n, w0, S.All{ts, sd, ck}, C.St.bs(u), (cs, h)), wk))
    case 1n++n +le +bd +dq +wk +su +old +to +f +hl +ep +h:
      off.at(q0, rule, st, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, n, ts, cs, right, me, le, bd, dq, wk, su, old, to, f, h, found.off(g, q, s, r, e, wd, d, n, w0, S.All{ts, sd, ck}, i, C.St.bs(u), cs, hl, ft, to, ep, h))

def stop.any(l: Nat, +q0: L.Deed, halt: Halt.law(q0), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +ts: Ts(), right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(l), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)), +h: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u))) -> Step(None{}, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  match l le bd dq wk su old to f hl ep h:
    case 0n +le +bd +dq +wk +su +old +to +f _ _ +h:
      stop.run(q0, halt, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, ts, right, me, le, bd, dq, wk, su, old, to, f, h)
    case 1n++n _ _ _ _ _ _ +to _ +hl +ep +h:
      no.stop(g, q, s, r, e, wd, d, n, w0, S.All{ts, sd, ck}, i, C.St.bs(u), Step(None{}, H(N.Turn{g, q, s, r, e, wd}, d, 1n+n, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i), hl, ft, to, ep, h)

def on.any(+q0: L.Deed, rule: Run.law(q0), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: Ts(), right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(l), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)), +cs: S.Cells, h: Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u), cs)) -> Step(Some{cs}, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  match h:
    case Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+body, +rd}}}}}:
      on.run(q0, rule, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, cs, m, p, k, c, right, me, le, bd, dq, wk, su, old, to, f, body, rd, found.on(l, g, q, s, r, e, wd, d, S.All{ts, sd, ck}, i, C.St.bs(u), cs, m, p, k, c, hl, ft, to, ep, body))

def kinds(+q0: L.Deed, rule: Run.law(q0), halt: Halt.law(q0), st: Of.Still.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: Ts(), right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(l), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +f: Fact(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +ep: L.Either.lane(l, Unit, N.Lane.link(C.St.bs(u), N.Prog.two(g), l, G.At.epoch(), e)),
  w: Sk.Cells(), h: Sk.With(w, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), i, S.All{ts, sd, ck}, C.St.bs(u))) -> Step(w, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  match w h:
    case Some{+cs} Inl{o}:
      on.any(q0, rule, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, right, me, le, bd, dq, wk, su, old, to, f, hl, ft, hr, ep, cs, o)
    case Some{+cs} Inr{o}:
      off.any(l, q0, rule, st, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, ts, right, me, le, bd, dq, wk, su, old, to, f, hl, ft, hr, ep, cs, o)
    case None{} o:
      stop.any(l, q0, halt, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, ts, right, me, le, bd, dq, wk, su, old, to, f, hl, ft, hr, ep, o)

def quiet(l: Nat, +two: Nat, +u: Mm.Buffers, h: Bu.Told(l, two, u)) -> Op.Quiet(l, u):
  match l h:
    case 0n Tuple{a, _}:
      a
    case 1n+_ _:
      Unit{}

def bounds(+h: L.Here, +a: S.All, +i: N.Far, +u: Mm.Buffers, old: I.Old(h, a, i, u)) -> Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)):
  (op, _) = old
  Lq.open.facts(Some{i}, I.Tn(h), L.Here.l(h), L.Here.w0(h), a, u, op)

def all.told(+q0: L.Deed, rule: Run.law(q0), halt: Halt.law(q0), st: Of.Still.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +b: S.All, +j: N.Far, +b0: Mm.Buffers, +x: Me.St, +u: Me.St, +sd: Op.Said(), +ck: Op.Check(), +i: N.Far, +l: Nat, +ts: Ts(), right: M.Right(N.Turn{g, q, s, r, e, wd}), me: N.Means(N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}), +le: I.Wide(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +bd: L.Bounds(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0)), +dq: {L.Deed.of(Gr.U(l), x) == q0 : L.Deed}, +wk: I.Works(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x), +su: I.Saves(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u), +old: I.Old(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.All{ts, sd, ck}, i, C.St.bs(u)), +to: Bu.Told(l, N.Prog.two(g), C.St.bs(u)), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(u)), +hl: Gc.Le(1n+l, 64n), +hr: {U32.is_lt(r, 2) == True{} : Bool}, +hw: Gc.Le(wd, 64n), +w: Sk.Cells(), o: Sk.With(w, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), i, S.All{ts, sd, ck}, C.St.bs(u))) -> Step(w, H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), x, u, S.All{ts, sd, ck}, i):
  match old:
    case Tuple{Tuple{Tuple{+k0, +qu}, Tuple{+ep, Tuple{+h0, +lo}}}, +rest}:
      kinds(q0, rule, halt, st, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, right, me, le, bd, dq, wk, su, (((k0, qu), (ep, (h0, lo))), rest), to, ((hw, (h0, hr)), (quiet(l, N.Prog.two(g), C.St.bs(u), to), (qu, (ep, (h0, lo))))), hl, ft, hr, ep, w, o)

def fits(+h: L.Here, +a: S.All, +i: N.Far, +u: Mm.Buffers, old: I.Old(h, a, i, u)) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(I.Tn(h)), u):
  (_, (f, _)) = old
  f

def all.bound(+q0: L.Deed, rule: Run.law(q0), halt: Halt.law(q0), st: Of.Still.law(), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +le: I.Wide(h), +bd: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == q0 : L.Deed}, +wk: I.Works(h, x), +su: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)),
  +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(I.Tn(h)), C.St.bs(u)), +w: Sk.Cells(), o: Sk.With(w, h, i, a, C.St.bs(u))) -> Step(w, h, x, u, a, i):
  match h a right me le bd dq wk su old bo ft o:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j, +b0} S.All{+ts, +sd, +ck} right me +le +bd +dq +wk +su +old Tuple{+hr, +hw} +ft o:
      +hl = {K.le.trans(1n+l, wd, 64n, le, hw) : Gc.Le(1n+l, 64n)}
      all.told(q0, rule, halt, st, g, q, s, r, e, wd, d, w0, most, b, j, b0, x, u, sd, ck, i, l, ts, right, me, le, bd, dq, wk, su, old, Bu.told(H(N.Turn{g, q, s, r, e, wd}, d, l, w0, most, b, j, b0), S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, x, u, hl, hr, ft, su, wk), ft, hl, hr, hw, w, o)

# LEMMA. Kind.law of ./lanes_stay_kind.bend
def steps(+q0: L.Deed, rule: Run.law(q0), halt: Halt.law(q0), st: Of.Still.law()) -> Sk.Kind.law(q0):
  +h => +x => +u => +a => +i => +w => right => me => +le => +bd => +dq => +wk => +su => +old => o =>
    step(w, h, x, u, a, i, le, wk, su, old, all.bound(q0, rule, halt, st, h, x, u, a, i, right, me, le, bd, dq, wk, su, old, bounds(h, a, i, C.St.bs(u), old), fits(h, a, i, C.St.bs(u), old), w, o))
