# The number of the first lane, when it comes to its call
# =======================================================
#
# A first lane with no turn left before its call (Far.to{0}) is also one that made no turn from it (Far.on{False{}, 0, False}): start of ./lanes_walks_start.bend. LEMMAS body, open, before: the state says so too. Each clause is as in ./lanes_far_plain.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ../../tuning.bend as Tune
import ./lanes_enter_pass.bend as Ep
import ./lanes_far_plain.bend as Fp
import ./lanes_grow.bend as Gw
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_plain_far.bend as Pf
import ./lanes_quits_on.bend as Qo
import ./lanes_sees.bend as Se
import ./lanes_stands.bend as Sd
import ./lanes_state.bend as S
import ./lanes_walks_start.bend as Ws

def I0() -> N.Far:
  N.Far.to{0n}

def I1() -> N.Far:
  N.Far.on{False{}, 0n, False{}}

def Es() -> Data:
  List<&2, S.Entry>

def Nats() -> Data:
  List<&2, Nat>

def Top(g: N.Prog) -> Nat:
  match g:
    case N.Prog{_, _, _, top, _, _}:
      top

def G0(t: N.Turn) -> N.Prog:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      g

# what the state says of the machine
def Ready(+g: N.Prog, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(u, 0, 0), N.Counted(u)), {N.Prog.layout(g) == Tune.layout() : Rt.Layout})

# The slice
# ---------

def counted(+two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), h: N.Counted(bs)) -> N.Counted(v):
  match h:
    case Tuple{+p, Tuple{+n, Tuple{a, Tuple{z, r}}}}:
      (p, (n, (Gw.control.move(bs, two, v, 34n, p, {==}, vw, a), (Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(bs, 1), Some{n}, Qo.size.view(0n, two, v, bs, vw), z), r))))

# The ways of a lane
# ------------------

def Num(f: N.Far) -> Nat:
  match f:
    case N.Far.on{_, _, _}:
      0n
    case N.Far.to{n}:
      1n+n
    case N.Far.gathers{_, _}:
      0n

def num(+f: N.Far, +e: {I0() == f : N.Far}) -> {1n == Num(f) : Nat}:
  Equal.cong(N.Far, Nat, z => Num(z), I0(), f, e)

def no(-G: Type, e: {1n == 0n : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), 0n, 1n, Equal.sym(Nat, 1n, 0n, e)))

def Lanes(+i: N.Far, +g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Gc.Alt(N.Lane.goes.far(Some{i}, g, 0n, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{i}, g, 0n, own, c, es, cs, s, v), N.Lane.gathers.far(Some{i}, g, 0n, own, c, es, cs, s, v)))

def goes.no(-G: Type, g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(Some{I0()}, g, 0n, own, c, es, cs, s, v)) -> G:
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, Tuple{e, _}}}}}}}}}}}}:
      no(G, num(N.Far.on{ag, j, last}, e))

def gathers.no(-G: Type, g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(Some{I0()}, g, 0n, own, c, es, cs, s, v)) -> G:
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{_, Tuple{_, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{e, _}}}}}}}}}}}}}:
      no(G, num(N.Far.gathers{j, last}, e))

# only 0 turns are left
def zero(j: Nat, +e: {I0() == N.Far.to{j} : N.Far}) -> {j == 0n : Nat}:
  match j e:
    case 0n _:
      {==}
    case 1n+(+p) +e:
      K.ff({1n+p == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n, z), 1n, 2n+p, num(N.Far.to{1n+p}, e)))

def comes.at(g: N.Prog, +c: Ss.Call, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +x: S.Cpu, +u: Mm.Buffers, +j: Nat, +k: Nt.Wd, +lo: Gc.Le(960n, Sd.Base(s)), +z: S.Control.is(v, 0, 0), +cn: N.Counted(v), +ke: Ws.Keeps(v, N.Prog.two(g)), +e: {j == 0n : Nat}, +st: S.Cpu.stands(x, v), +ld: N.Loads.same(S.Cells.mem(cs), u, v, N.Prog.two(g)), +sc: N.Scan.same(u, v, N.Prog.two(g)), +zu: S.Control.is(u, 0, 0), +ca: N.Calls.in(u, N.Prog.two(g)), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n), +tw: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, N.Prog.two(g), cs, s),
  way: N.Loads.way(j, N.Prog.nums(g), N.Prog.marks(g), Top(g), N.Prog.two(g), c, k, x, u, cs, s)) -> N.Lane.goes.far(Some{I1()}, g, 0n, None{}, c, Nil{}, cs, s, v):
  match g z cn ke st ld sc ca tw way:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +z +cn +ke +st +ld +sc +ca +tw way:
      Ws.start(N.Prog{bs, n, y, top, two, ms}, c, k, cs, s, x, u, v, lo, st, z, ld, sc, zu, ca, cn, ke, ro, tw, (%e : N.Loads.way(_, n, ms, top, two, c, k, x, u, cs, s); way))

def comes.in(g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +lo: Gc.Le(960n, Sd.Base(s)), +z: S.Control.is(v, 0, 0), +cn: N.Counted(v), h: N.Lane.comes.far(Some{I0()}, g, 0n, own, c, es, cs, s, v)) -> N.Lane.goes.far(Some{I1()}, g, 0n, own, c, es, cs, s, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{Tuple{_, Tuple{+e2, +e3}}, Tuple{+x, Tuple{+u, Tuple{+j, Tuple{+k, Tuple{+e, Tuple{Tuple{st, Tuple{ld, Tuple{sc, Tuple{zu, Tuple{Tuple{+m, Tuple{+lm, +em}}, _}}}}}, Tuple{Tuple{ca, way}, Tuple{ro, tw}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e2) : N.Lane.goes.far(Some{I1()}, N.Prog{bs, n, y, top, two, ms}, 0n, _, c, es, cs, s, v)
      %Equal.sym(Es(), es, Nil{}, e3) : N.Lane.goes.far(Some{I1()}, N.Prog{bs, n, y, top, two, ms}, 0n, None{}, c, _, cs, s, v)
      comes.at(N.Prog{bs, n, y, top, two, ms}, c, cs, s, v, x, u, j, k, lo, z, cn, (m, (lm, Equal.sym(Nat, Se.Cap.of(m), 24n, em))), zero(j, e), st, ld, sc, zu, ca, ro, tw, way)

def first(+g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +lo: Gc.Le(960n, Sd.Base(s)), +z: S.Control.is(v, 0, 0), +cn: N.Counted(v), h: Lanes(I0(), g, own, c, es, cs, s, v)) -> Lanes(I1(), g, own, c, es, cs, s, v):
  match h:
    case Inl{r}:
      goes.no(Lanes(I1(), g, own, c, es, cs, s, v), g, own, c, es, cs, s, v, r)
    case Inr{Inl{r}}:
      Inl{comes.in(g, own, c, es, cs, s, v, lo, z, cn, r)}
    case Inr{Inr{r}}:
      gathers.no(Lanes(I1(), g, own, c, es, cs, s, v), g, own, c, es, cs, s, v, r)

# The tasks
# ---------

def low(cs: S.Cells, +s: S.Space, f: S.Cells.fine(Tune.layout(), cs), e: {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}) -> Gc.Le(960n, Sd.Base(s)):
  match cs f e:
    case S.Cells{+m, +ks, +ns, +ss} f e:
      Sd.low.of(s, Ep.fit.at(S.Cells{m, ks, ns, ss}, Tune.layout(), 0n, s, e, f))

def task(+g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, +r: Ready(g, bs), +f: S.Cells.fine(Tune.layout(), cs), h: N.Task.goes.far(Some{I0()}, g, e, said, cs, bs, u)) -> N.Task.goes.far(Some{I1()}, g, e, said, cs, bs, u):
  match u r h:
    case S.Task{+own, S.Hand.runs{0n}, S.Point.call{+c}, +es} Tuple{Tuple{+z, +cn}, _} Tuple{a, Tuple{+v, Tuple{+b, Tuple{d, Tuple{i, Tuple{+s, Tuple{+x, y}}}}}}}:
      (a, (v, (b, (d, (i, (s, (x, first(g, own, c, es, cs, s, v, low(cs, s, f, x), Gw.control.move(bs, N.Prog.two(g), v, 0n, 0, {==}, b, z), counted(N.Prog.two(g), bs, v, b, cn), y))))))))
    case S.Task{+own, S.Hand.runs{1n++l}, S.Point.call{+c}, +es} _ Tuple{a, Tuple{+v, Tuple{b, Tuple{d, Tuple{i, Tuple{+s, Tuple{x, y}}}}}}}:
      (a, (v, (b, (d, (i, (s, (x, Pf.lanes.any(Some{I1()}, g, l, own, c, es, cs, s, v, Fp.lanes(Some{I0()}, g, 1n+l, own, c, es, cs, s, v, y)))))))))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} _ h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} _ h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} _ h:
      h
    case S.Task{_, S.Hand.left{}, _, _} _ h:
      h

def task.now(t: N.Turn, +o: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, +r: Ready(G0(t), bs), +f: S.Cells.fine(Tune.layout(), cs), h: N.Task.now.far(Some{I0()}, t, o, said, cs, bs, u)) -> N.Task.now.far(Some{I1()}, t, o, said, cs, bs, u):
  match t r h:
    case N.Turn{+g, +q, +s, +rr, +e, +w} +r Inl{x}:
      Inl{task(g, e, said, cs, bs, u, r, f, x)}
    case N.Turn{+g, +q, +s, +rr, +e, +w} _ Inr{x}:
      Inr{x}

def tasks(ts: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +r: Ready(G0(t), bs), +f: S.Cells.fine(Tune.layout(), cs), h: N.Tasks.now.far(Some{I0()}, ts, t, o, said, cs, bs)) -> N.Tasks.now.far(Some{I1()}, ts, t, o, said, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, rest} Tuple{a, b}:
      (task.now(t, o, said, cs, bs, u, r, f, a), tasks(rest, t, o, said, cs, bs, r, f, b))

# The state
# ---------

def fine(+y: Rt.Layout, +cs: S.Cells, +e: {y == Tune.layout() : Rt.Layout}, f: S.Cells.fine(y, cs)) -> S.Cells.fine(Tune.layout(), cs):
  %e : S.Cells.fine(_, cs)
  f

def layout(+g: N.Prog, +bs: Mm.Buffers, r: Ready(g, bs)) -> {N.Prog.layout(g) == Tune.layout() : Rt.Layout}:
  (_, e) = r
  e

def others(t: N.Turn, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +r: Ready(G0(t), bs), h: N.Others.now.far(Some{I0()}, t, o, a, us, cs, bs, p, k, c)) -> N.Others.now.far(Some{I1()}, t, o, a, us, cs, bs, p, k, c):
  match t r h:
    case N.Turn{+g, +q, +s, +rr, +e, +w} +r Tuple{Tuple{Tuple{+f, x1}, x2}, Tuple{y, z}}:
      (((f, x1), x2), (tasks(us, N.Turn{g, q, s, rr, e, w}, o, S.Said.ids(N.All.said(a)), cs, bs, r, fine(N.Prog.layout(g), cs, layout(g, bs, r), f), y), z))

# LEMMA
def body(t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +r: Ready(G0(t), bs), h: L.Body.far(Some{I0()}, t, 0n, a, cs, bs, m, p, k, c)) -> L.Body.far(Some{I1()}, t, 0n, a, cs, bs, m, p, k, c):
  match t r h:
    case N.Turn{+g, +q, +s, +rr, +e, +w} +r Tuple{x, y}:
      (others(N.Turn{g, q, s, rr, e, w}, 1n, a, N.All.tasks(a), cs, bs, p, k, c, r, x), y)
