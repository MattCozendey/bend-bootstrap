# The head of the turn of a lane at a mark
# ========================================
#
# At a mark the two operands are words of the frame, so the head of the turn reads only the code and the frame. These words are the same in the slice of the lane, and the head reads only variables of the machine. So it runs there too. LEMMA head.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_size.bend as Gz
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/run.bend as R
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_touches.bend as Kt
import ../../Machine/proofs/bulk_touched.bend as Bt
import ../../Machine/proofs/stores_both.bend as Sb
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_scan_view.bend as Sv
import ./lanes_walk_more.bend as Wm
import ./lanes_bulk_touches.bend as Bo
import ./lanes_boots_host.bend as Bh
import ./lanes_over_run.bend as Ov
import ./lanes_solo_go.bend as Sg
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_marks.bend as Mk

def Vs() -> Data:
  List<&2, U32>

def Mu32() -> Data:
  Maybe<&2, U32>

# What the head touches
# ---------------------

def Vars() -> List<&2, Kn.Var>:
  [Kn.Var{Ma.Pc(), Bt.Sym(1)}, Kn.Var{Ma.Fp(), Bt.Sym(2)}, Kn.Var{Ma.Code(), Kn.Fact.none{}}, Kn.Var{Ma.PA(), Kn.Fact.none{}}, Kn.Var{Ma.PB(), Kn.Fact.none{}}, Kn.Var{Ma.Many.var(), Kn.Fact.none{}}, Kn.Var{Ma.W(), Kn.Fact.none{}}, Kn.Var{Ma.U(), Kn.Fact.none{}}]

def Zones() -> Kt.Zones():
  [Kt.Zone{[3], 0, 8}]

def Fair(+k: U32) -> Data:
  Kt.Yes(Kt.Code.fair(Ks.Turn.head(), 0, 0, Kn.Env{Vars(), Nil{}}, Nil{}, Bt.Side(k), Zones()))

def fair(+k: U32, h: Gc.Alt({k == 1 : U32}, Gc.Alt({k == 2 : U32}, {k == 3 : U32}))) -> Fair(k):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, k, 1, e) : Fair(_)
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, k, 2, e) : Fair(_)
      {==}
    case Inr{Inr{+e}}:
      %Equal.sym(U32, k, 3, e) : Fair(_)
      {==}

def vars(+zs: Vs(), +pc: U32, +g: Nat, +two: Nat, +f: La.Fits(zs), +a: La.V(zs, Ma.Pc(), pc), +b: La.V(zs, Ma.Fp(), Bo.Frame(g))) -> Kn.Vars.hold(Vars(), zs, Bo.Words(pc, g, two)):
  ((pc, (a, Inl{Bo.zeros(pc)})), ((Bo.Frame(g), (b, Inl{Bo.zeros(Bo.Frame(g))})),
    (Bo.some(zs, Ma.Code(), f, {==}), (Bo.some(zs, Ma.PA(), f, {==}), (Bo.some(zs, Ma.PB(), f, {==}), (Bo.some(zs, Ma.Many.var(), f, {==}), (Bo.some(zs, Ma.W(), f, {==}), (Bo.some(zs, Ma.U(), f, {==}), Unit{}))))))))

def touches(+zs: Vs(), +w: Mm.Buffers, +pc: U32, +g: Nat, +two: Nat, +k: U32, +f: La.Fits(zs), +a: La.V(zs, Ma.Pc(), pc), +b: La.V(zs, Ma.Fp(), Bo.Frame(g)), +c: Bo.Code(w, pc, k), +q: Fair(k)) -> Kt.All(T.Code.touches(Ks.Turn.head(), 0, 0, 0, zs, w), Zones(), Bo.Words(pc, g, two)):
  Kt.code(Ks.Turn.head(), Vars(), Nil{}, Nil{}, Bt.Side(k), Zones(), 0, 0, 0, zs, w, Bo.Words(pc, g, two), q, vars(zs, pc, g, two, f, a, b), Unit{}, Unit{}, Bo.side(w, pc, g, two, k, c))

# The same words
# --------------

# the code, and control from the registers on
def Alike(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, S.Words.both(Sv.Room(two), w, 0, 16n, v, 0, 16n))

def al.code(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, h: Alike(two, w, v)) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  (a, _) = h
  a

def al.regs(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, h: Alike(two, w, v)) -> S.Words.both(Sv.Room(two), w, 0, 16n, v, 0, 16n):
  (_, b) = h
  b

def read(+m: Maybe<&2, Mm.Buffer>, +i: U32) -> Mu32():
  Maybe.bind(&2, Mm.Buffer, U32, m, b => Me.Read.of(b, i))

def third(+w: Mm.Buffers, +v: Mm.Buffers, +i: U32, +e: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(w, 3, i) == Me.Read(v, 3, i) : Mu32()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu32(), m => read(m, i), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), e)

def frame.in(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +i: U32, +h: S.Words.both(Sv.Room(two), w, 0, 16n, v, 0, 16n), p: Sv.In(Sv.Room(two), 16n, i)) -> {Me.Read(w, 0, i) == Me.Read(v, 0, i) : Mu32()}:
  match p:
    case Tuple{+q, Tuple{+lt, +e}}:
      %Equal.sym(U32, i, Gr.U(Nat.add(16n, q)), e) : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu32()}
      Bh.both.at(Sv.Room(two), q, w, 0, 16n, v, Gz.lt.bool(q, Sv.Room(two), lt), h)

def frame(+two: Nat, +g: Nat, +pc: U32, +w: Mm.Buffers, +v: Mm.Buffers, +i: U32, +r: Bo.Room(g, two), +h: S.Words.both(Sv.Room(two), w, 0, 16n, v, 0, 16n), p: Kt.Placed(Zones(), Bo.Words(pc, g, two), i)) -> {Me.Read(w, 0, i) == Me.Read(v, 0, i) : Mu32()}:
  match p:
    case Inl{Tuple{+d, Tuple{+l, +e}}}:
      frame.in(two, w, v, i, h, Bo.local(two, g, i, d, r, l, e))
    case Inr{z}:
      Empty.absurd({Me.Read(w, 0, i) == Me.Read(v, 0, i) : Mu32()}, z)

def meet(o: Bool, +b: U32, +i: U32, +w: Mm.Buffers, +v: Mm.Buffers, h: Sb.Is(w, v, b, i)) -> Sb.Meet(T.Touch{o, b, i}, w, v):
  match o:
    case True{}:
      Inl{h}
    case False{}:
      h

def one(+two: Nat, +g: Nat, +pc: U32, +w: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, +r: Bo.Room(g, two), +al: Alike(two, w, v), h: Either<&2, &2, K.P2({b == 1 : U32}, Kt.Yes(Kt.Cells.in(Zones()))), Either<&2, &2, {b == 3 : U32}, K.P2({b == 0 : U32}, Kt.Placed(Zones(), Bo.Words(pc, g, two), i))>>) -> Sb.Is(w, v, b, i):
  match h:
    case Inl{Tuple{_, +n}}:
      K.ff(Sb.Is(w, v, b, i), n)
    case Inr{Inl{+e}}:
      %Equal.sym(U32, b, 3, e) : Sb.Is(w, v, _, i)
      third(w, v, i, al.code(two, w, v, al))
    case Inr{Inr{Tuple{+e, +p}}}:
      %Equal.sym(U32, b, 0, e) : Sb.Is(w, v, _, i)
      frame(two, g, pc, w, v, i, r, al.regs(two, w, v, al), p)

def all(ts: T.Touches(), +two: Nat, +g: Nat, +pc: U32, +w: Mm.Buffers, +v: Mm.Buffers, +r: Bo.Room(g, two), +al: Alike(two, w, v), h: Kt.All(ts, Zones(), Bo.Words(pc, g, two))) -> Sb.All(ts, w, v):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+o, +b, +i}, +rest} Tuple{+x, +q}:
      (meet(o, b, i, w, v, one(two, g, pc, w, v, b, i, r, al, x)), all(rest, two, g, pc, w, v, r, al, q))

# The head
# --------

# the head runs on these variables, and it is at the operation that only goes on, which has a mark
def Marked(+vm: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, y => Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, y), Gc.And(R.Is(Mu.Num(), us, y, Ma.Op.number(Ma.Op.go{})), Mk.Is.flagged(us, y)))))

# with the variables vs of the walk, on the buffers of the walk
def walk.of(+w: Mm.Buffers, +vs: Vs(), +xs: Vs(), +fv: Gt.Full(vs), +s: Me.St, h: Sg.Less(xs, w, s, R.Run(Ks.Turn.head(), 0, 0, vs, w))) -> Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, us, w)):
  (+us, +h1) = h
  (+r, _) = h1
  (us, r)

def walk(+two: Nat, +w: Mm.Buffers, +vs: Vs(), +ws: Vs(), +u1: Mm.Buffers, +fv: Gt.Full(vs), h: N.Bulk(two, vs, w, ws, u1)) -> Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, us, w)):
  (+xs, +h1) = h
  (+ys, +h2) = h1
  (_, +h3) = h2
  (_, +h4) = h3
  (_, +run) = h4
  +zs = List.append(&2, U32, vs, xs)
  +s = {Me.St{List.append(&2, U32, ws, ys), u1} : Me.St}
  C.ran(Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, us, w)), R.Run(Ks.Turn.head(), 0, 0, zs, w), us => ds => R.Run(Gt.Group.sw(), 0, 0, us, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, zs, w), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, zs, w), Some{s}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, zs, w), R.Then(R.Run(Ks.Turn.head(), 0, 0, zs, w), Gt.Group.sw(), 0, 0), La.turn.is(zs, w)), run),
    +us => +y => +p => +q => walk.of(w, vs, xs, fv, Me.St{us, y}, Sg.less(Ks.Turn.head(), 0, 0, vs, xs, w, Me.St{us, y}, {==}, fv, p)))

# with the variables vm of the lane
def mine.of(+vm: Vs(), +w: Mm.Buffers, +xs: Vs(), h: Ts.Same(Ts.Seen(), R.Run(Ks.Turn.head(), 0, 0, vm, w), Me.St{xs, w})) -> Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vm, w, us, w)):
  (+us, +h1) = h
  (+r, _) = h1
  (us, r)

def mine(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +vs: Vs(), +vm: Vs(), f: Tr.From(two, vs, z), m: Tr.From(two, vm, z), h: Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, us, w))) -> Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vm, w, us, w)):
  (+f1, +f0) = f
  (+c1, +t1) = f0
  (+f2, +m0) = m
  (+c2, +t2) = m0
  (+xs, +r) = h
  mine.of(vm, w, xs, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, vm, w, Me.St{xs, w}, Ts.flow.head(), Wm.agree(vs, vm, z, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r))

def pc.of(+vs: Vs(), z: S.Cpu, h: S.Vars.cpu(vs, z)) -> La.V(vs, Ma.Pc(), Sy.Cpu.pc(z)):
  match z h:
    case S.Cpu{_, _, _, _, _} Tuple{a, _}:
      a

def fp.of(+vs: Vs(), z: S.Cpu, h: S.Vars.cpu(vs, z)) -> La.V(vs, Ma.Fp(), Sy.Cpu.fp(z)):
  match z h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{b, _}}:
      b

# on what the lane sees
def seen(+vm: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +pc: U32, +us: Vs(), +f: La.Fits(vm), +a: La.V(vm, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Mu32()}, h: Sb.Ends(Ks.Turn.head(), 0, vm, w, v, us, w)) -> Marked(vm, v):
  (+y, +h1) = h
  (+r, _) = h1
  +d = {La.head.code(vm, v, pc, us, y, f, a, c, r) : La.V(us, Ma.Code(), 189)}
  (us, (y, (r, (La.number(us, y, d), (1, (R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), us, y, 189, 7, 1, d, {==}, {==}), {==}))))))

def code.first(+w: Mm.Buffers, +pc: U32, +k: U32, c: Bo.Code(w, pc, k)) -> {Me.Read(w, 3, pc) == Some{189} : Mu32()}:
  (a, _) = c
  a

def cells.at(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +f2: Gt.Full(vm), +c2: S.Vars.cpu(vm, z), +al: Alike(two, w, v), +g: Nat, +k: U32, +e: {Sy.Cpu.fp(z) == Bo.Frame(g) : U32}, +ro: Bo.Room(g, two), +co: Bo.Code(w, Sy.Cpu.pc(z), k), +wh: Gc.Alt({k == 1 : U32}, Gc.Alt({k == 2 : U32}, {k == 3 : U32})), h: Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vm, w, us, w))) -> Marked(vm, v):
  match h:
    case Tuple{+us, +r}:
      +pc = Sy.Cpu.pc(z)
      +fi = {Ov.fits.full(vm, f2) : La.Fits(vm)}
      +a = {pc.of(vm, z, c2) : La.V(vm, Ma.Pc(), pc)}
      +b = {(%e : La.V(vm, Ma.Fp(), _); fp.of(vm, z, c2)) : La.V(vm, Ma.Fp(), Bo.Frame(g))}
      seen(vm, v, w, pc, us, fi, a, Equal.trans(Mu32(), Me.Read(v, 3, pc), Me.Read(w, 3, pc), Some{189}, Equal.sym(Mu32(), Me.Read(w, 3, pc), Me.Read(v, 3, pc), third(w, v, pc, al.code(two, w, v, al))), code.first(w, pc, k, co)),
        Sb.run(Ks.Turn.head(), 0, vm, w, v, us, w, r, all(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vm, w), two, g, pc, w, v, ro, al, touches(vm, w, pc, g, two, k, fi, a, b, co, fair(k, wh)))))

def cells(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), m: Tr.From(two, vm, z), +al: Alike(two, w, v), ce: Sy.Step.cells(two, z, w), h: Hp.Ex(Vs(), us => Gt.Runs(Ks.Turn.head(), 0, 0, vm, w, us, w))) -> Marked(vm, v):
  match m ce:
    case Tuple{+f2, Tuple{+c2, _}} Tuple{+g, Tuple{+k, Tuple{+e, Tuple{+ro, Tuple{+co, +wh}}}}}:
      cells.at(two, z, w, v, vm, f2, c2, al, g, k, e, ro, co, wh, h)

def full.of(+two: Nat, +vs: Vs(), +z: S.Cpu, h: Tr.From(two, vs, z)) -> Gt.Full(vs):
  (a, _) = h
  a

# LEMMA. vm: the variables of the lane
def head(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +d3: S.Cpu, +w3: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +m: Tr.From(two, vm, z), +al: Alike(two, w, v), +ce: Sy.Step.cells(two, z, w), h: Tr.Step(Tr.Act.bulk{d3, w3}, two, z, w, z1, u1, gs)) -> Marked(vm, v):
  (_, +h1) = h
  (+vs, +h2) = h1
  (+ws, +h3) = h2
  (+f, +h4) = h3
  (+b, _) = h4
  cells(two, z, w, v, vm, m, al, ce, mine(two, z, w, vs, vm, f, m, walk(two, w, vs, ws, u1, full.of(two, vs, z, f), b)))
