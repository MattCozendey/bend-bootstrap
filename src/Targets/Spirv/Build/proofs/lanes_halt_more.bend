# One turn more of a collection
# =============================
#
# The way of the first lane through a collection (Collects.go of ./lanes_now.bend), and a turn behind it that is no mark, no sure jump and not the return. LEMMA more: together they are such a way again, one turn longer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm
import ./lanes_track.bend as Tr

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The turn, from any variables
# ----------------------------

# the turn from the machine z and the buffers t, to z1 and u
def One(+two: Nat, +t: Mm.Buffers, +z1: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +ws: Vs()) -> Data:
  Gc.And(Gc.And(N.Turned(two, vs, t, ws, u), N.Gathering(ws, u)), S.Vars.cpu(ws, z1))

def pc.same(+vs: Vs(), +pc: U32, +q: U32, a: S.Vars.has(vs, Ma.Pc(), pc), b: S.Vars.has(vs, Ma.Pc(), q)) -> {pc == q : U32}:
  Tr.at.one(pc, q, Me.At(U32, vs, Ma.Pc(), 0), a, b)

def plain(z: S.Cpu, +vs: Vs(), +t: Mm.Buffers, c: S.Vars.cpu(vs, z), h: N.Unmarked(vs, t)) -> Wm.Plain(z, t):
  match z c h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a, _} Tuple{+q, Tuple{+k, Tuple{+b, Tuple{+r, +n}}}}:
      (k, ((%pc.same(vs, q, pc, b, a) : {Me.Read(t, 3, _) == Some{k} : Mu()}; r), n))

def gathers(+ws: Vs(), +xs: Vs(), +u: Mm.Buffers, +q: {Ts.Only(ws, Tr.More()) == Ts.Only(xs, Tr.More()) : Vs()}, g: N.Gathering(ws, u)) -> N.Gathering(xs, u):
  (a, b) = g
  (Ts.value(N.Sure(), Tr.More(), ws, xs, u, 0, {==}, q, a), Ts.value(N.Back(), Tr.More(), ws, xs, u, 0, {==}, q, b))

def moved.of(+two: Nat, +z: S.Cpu, +t: Mm.Buffers, +z1: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +ws: Vs(), +us: Vs(), +c0: S.Control.is(t, 0, 0), +m: N.Turn.may(two, us, t), +g: N.Gathering(ws, u), +c: S.Vars.cpu(ws, z1), h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, us, t), Me.St{ws, u})) -> Hp.Ex(Vs(), xs => One(two, t, z1, u, us, xs)):
  match h:
    case Tuple{+xs, Tuple{+r, Tuple{+q, _}}}:
      (xs, ((((c0, m), r), gathers(ws, xs, u, q, g)), Tr.cpu.move(ws, xs, z1, u, q, c)))

def moved(+two: Nat, +z: S.Cpu, +t: Mm.Buffers, +z1: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +ws: Vs(), +us: Vs(), fv: Tr.From(two, vs, z), fu: Tr.From(two, us, z), +n: N.Unmarked(vs, t), o: One(two, t, z1, u, vs, ws)) -> Hp.Ex(Vs(), xs => One(two, t, z1, u, us, xs)):
  match fv fu o:
    case Tuple{+f1, Tuple{+c1, +t1}} Tuple{+f2, Tuple{+c2, +t2}} Tuple{Tuple{Tuple{Tuple{+c0, _}, +r}, +g}, +c}:
      moved.of(two, z, t, z1, u, vs, ws, us, c0, Wm.may(two, us, z, t, c2, Inl{plain(z, vs, t, c1, n)}), g, c, Tr.turn.all(vs, us, t, Me.St{ws, u}, Wm.agree(vs, us, z, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r))

# The way
# -------

def last.of(+two: Nat, +waits: Bool, +us: Vs(), +t: Mm.Buffers, +z1: S.Cpu, +u: Mm.Buffers, h: Hp.Ex(Vs(), xs => One(two, t, z1, u, us, xs))) -> N.Collects.go(1n, waits, False{}, two, us, t, z1, u):
  match h:
    case Tuple{+xs, Tuple{+a, +c}}:
      Inl{(xs, (u, (a, ({==}, (c, {==})))))}

# LEMMA. us: the variables where the way starts
def more.go(j: Nat, +waits: Bool, +last: Bool, +two: Nat, +us: Vs(), +v: Mm.Buffers, +z: S.Cpu, +t: Mm.Buffers, +z1: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +ws: Vs(), +full: Gt.Full(us), +tu: Wm.Two.is(us, Gr.U(two)), +fv: Tr.From(two, vs, z), +n: N.Unmarked(vs, t), +o: One(two, t, z1, u, vs, ws), h: N.Collects.go(j, waits, last, two, us, v, z, t)) -> N.Collects.go(1n+j, waits, False{}, two, us, v, z1, u):
  match j h:
    case 0n Tuple{+e, Tuple{+c, _}}:
      %e : N.Collects.go(1n, waits, False{}, two, us, _, z1, u)
      last.of(two, waits, us, t, z1, u, moved(two, z, t, z1, u, vs, ws, us, fv, (full, (c, tu)), n, o))
    case 1n+(+k) Inl{Tuple{+xs, Tuple{+y, Tuple{Tuple{Tuple{+q, +r}, +g}, rest}}}}:
      Inl{(xs, (y, (((q, r), g), more.go(k, False{}, last, two, xs, y, z, t, z1, u, vs, ws, Gt.turn.full(us, v, xs, y, full, r), Wm.two.turn(us, v, xs, y, Gr.U(two), tu, r), fv, n, o, rest))))}
    case 1n+(+k) Inr{Inl{Tuple{+xs, Tuple{+y, Tuple{Tuple{+b, +s}, rest}}}}}:
      +fw = Wm.full.bulk(two, us, v, xs, y, full, b)
      Inr{Inl{(xs, (y, ((b, s), more.go(k, False{}, last, two, xs, y, z, t, z1, u, vs, ws, fw, Wm.two.marked(two, us, v, xs, y, Gr.U(two), tu, fw, b), fv, n, o, rest))))}}
    case 1n+(+k) Inr{Inr{Tuple{+y, Tuple{+b, Tuple{a, rest}}}}}:
      Inr{Inr{(y, (b, (a, more.go(k, b, last, two, us, y, z, t, z1, u, vs, ws, full, tu, fv, n, o, rest))))}}

def more.at(+j: Nat, +last: Bool, +two: Nat, +x: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +t: Mm.Buffers, +z1: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +ws: Vs(), +fv: Tr.From(two, vs, z), +n: N.Unmarked(vs, t), +o: One(two, t, z1, u, vs, ws), f: Tr.From(two, S.Cpu.vars(x, Gr.U(two)), x), h: N.Collects.on(j, two, x, v, z, t, last)) -> N.Collects.on(1n+j, two, x, v, z1, u, False{}):
  match f:
    case Tuple{+full, Tuple{_, +tu}}:
      more.go(j, False{}, last, two, S.Cpu.vars(x, Gr.U(two)), v, z, t, z1, u, vs, ws, full, tu, fv, n, o, h)

# LEMMA
def more(+j: Nat, +last: Bool, +two: Nat, +x: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +t: Mm.Buffers, +z1: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +ws: Vs(), +fv: Tr.From(two, vs, z), +n: N.Unmarked(vs, t), +o: One(two, t, z1, u, vs, ws), h: N.Collects.on(j, two, x, v, z, t, last)) -> N.Collects.on(1n+j, two, x, v, z1, u, False{}):
  more.at(j, last, two, x, v, z, t, z1, u, vs, ws, fv, n, o, Tr.from.start(two, x), h)
