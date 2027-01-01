# lanes: a lane at the start of a call, on each view
# ==================================================
#
# Start.now of ./lanes_lane_call.bend speaks of one view of the slice of the lane. LAW move: it holds on each view of the same buffers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_still.bend as Q
import ./lanes_still_lane.bend as Sn
import ./lanes_next_call.bend as Nc
import ./lanes_lane_call.bend as Lc

# Two views
# ---------

def raw(n: Nat, +b: Bool, +r: Bool, +links: Nat, +start: U32, +bs: Mm.Buffers) -> Q.Raw.sim(n, b, r, links, start, bs, bs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{{==}}, raw(p, b, r, links, start, bs))

def six(n: Nat, +size: Nat, +bs: Mm.Buffers, +start: U32, +v: Mm.Buffers, +u: Mm.Buffers, +hn: Gc.Le(n, size), +vw: Sc.Words.same(size, v, bs, start), +uw: Sc.Words.same(size, u, bs, start)) -> S.Words.both(n, u, 0, 0n, v, 0, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +hp = {K.le.lt(p, size, hn) : {Nat.is_lt(p, size) == True{} : Bool}}
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Me.Read(v, 0, Gr.U(p)), Sc.words.at(size, u, bs, start, p, hp, uw), Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Sc.words.at(size, v, bs, start, p, hp, vw))),
        six(p, size, bs, start, v, u, K.le.trans(p, 1n+p, size, K.le.succ(p, p, K.le.refl(p)), hn), vw, uw))

def buffer(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +b: U32, a: Sc.Buffer.same(v, bs, b), c: Sc.Buffer.same(u, bs, b)) -> Sc.Buffer.same(u, v, b):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, b), Mm.Buffers.at(bs, b), Mm.Buffers.at(v, b), c, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), a))

def shared(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, a: Sc.Shared.same(v, bs), c: Sc.Shared.same(u, bs)) -> Sc.Shared.same(u, v):
  match a c:
    case Tuple{a1, Tuple{a2, a3}} Tuple{c1, Tuple{c2, c3}}:
      (buffer(v, u, bs, 1, a1, c1), (buffer(v, u, bs, 2, a2, c2), buffer(v, u, bs, 3, a3, c3)))

def wide(+two: Nat) -> Gc.Le(5n, Sl.Slice.size(two)):
  K.le.trans(5n, 128n, Nat.add(128n, Sl.Slice.links(two)), {==}, K.le.add(128n, Sl.Slice.links(two)))

def sim.raw(+bs: Mm.Buffers, +start: U32, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: Sc.Words.same(Sl.Slice.size(two), v, bs, start), +c: Sc.Words.same(Sl.Slice.size(two), u, bs, start)) -> Q.Words.sim(Sl.Slice.size(two), False{}, False{}, Sl.Slice.links(two), v, u):
  Q.raw.of(Sl.Slice.size(two), False{}, False{}, Sl.Slice.links(two), start, Sl.Slice.size(two), bs, bs, v, u, K.le.refl(Sl.Slice.size(two)), raw(Sl.Slice.size(two), False{}, False{}, Sl.Slice.links(two), start, bs), a, c)

def sim.status(+bs: Mm.Buffers, +start: U32, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: Sc.Words.same(Sl.Slice.size(two), v, bs, start), +c: Sc.Words.same(Sl.Slice.size(two), u, bs, start)) -> Q.Status(v, u, 0n):
  Inl{six(5n, Sl.Slice.size(two), bs, start, v, u, wide(two), a, c)}

# LEMMA
def sim(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, a: S.View.of(bs, l, two, v), c: S.View.of(bs, l, two, u)) -> Q.Sim(False{}, False{}, two, v, u):
  match a c:
    case Tuple{+a1, Tuple{_, a3}} Tuple{+c1, Tuple{_, c3}}:
      (sim.raw(bs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), two, v, u, a1, c1), (sim.status(bs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), two, v, u, a1, c1), shared(v, u, bs, a3, c3)))

# The start of a call
# -------------------

# Start.now for the view v
def On(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), ep), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}, Hp.Ex(H.Mem(), m => Gc.And(N.Stay(Se.Open(cs), m, S.Cells.mem(cs)), Hp.Ex(List<&2, S.Noted>, xs => Hp.Ex(Nt.Wd, k => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, u, v)))))))))))

def arrays(l: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Sc.Buffer.same(u, v, 2), e: Nc.Arrays.same(l, t, v)) -> Nc.Arrays.same(l, t, u):
  match l e:
    case 0n e:
      Sn.buffer(t, v, u, 2, k, e)
    case 1n+_ _:
      Unit{}

def sees.of(+l: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, e1: Sc.Buffer.same(t, v, 1), e2: Nc.Arrays.same(l, t, v), e3: Sc.Buffer.same(t, v, 3), w: S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, u, 0, 16n), b: N.Scan.same(t, u, two), z: {Me.Read(u, 0, 0) == Me.Read(t, 0, 0) : Maybe<&2, U32>}, k: Sc.Shared.same(u, v)) -> Nc.Seen(l, two, t, u):
  match k:
    case (k1, (k2, k3)):
      ((Sn.buffer(t, v, u, 1, k1, e1), (arrays(l, t, v, u, k2, e2), Sn.buffer(t, v, u, 3, k3, e3))), (w, (b, z)))

def sees(+l: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, False{}, two, v, u), h: Nc.Seen(l, two, t, v)) -> Nc.Seen(l, two, t, u):
  match h:
    case ((e1, (e2, e3)), (w, (b, z))):
      sees.of(l, two, t, v, u, e1, e2, e3, Sn.machine(Nat.sub(Sl.Slice.links(two), 16n), False{}, False{}, two, t, v, u, s, Sn.rest(two), w), Sn.scan.same(False{}, False{}, two, t, v, u, s, b), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Me.Read(t, 0, 0), Q.same(False{}, False{}, two, v, u, 0n, Q.first.lt(two, 0n, {==}), {==}, s), z), Q.shared(False{}, False{}, two, v, u, s))

def start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +k: Nt.Wd, +x: S.Cpu, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +z: Q.Sim(False{}, False{}, N.Prog.two(g), v, u), h: Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, t, v)) ->
  Nc.At.start(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, t, u):
  match g h:
    case N.Prog{_, +n, _, +top, +two, +ms} Tuple{Tuple{sn, Tuple{c, se}}, Tuple{call, Tuple{Tuple{me, cp}, Tuple{nf, w}}}}:
      ((sn, (Sn.stands(x, False{}, False{}, two, v, u, z, c), sees(l, two, t, v, u, z, se))), (call, ((me, Sn.cap(l, False{}, False{}, two, s, v, u, z, cp)), (nf, Sn.task.words(own, e, k, es, xs, Nil{}, False{}, False{}, two, v, u, Se.Cells.seen(cs, m, Se.Cells.shown(cs)), s, z, w)))))

# LEMMA
def on(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +v: Mm.Buffers, +u: Mm.Buffers, +z: Q.Sim(False{}, False{}, N.Prog.two(g), v, u), h: On(g, ep, said, cs, l, own, e, es, v)) -> On(g, ep, said, cs, l, own, e, es, u):
  match h:
    case (ek, ((ed, (pl, rd)), (+s, (sp, (+m, (st, (+xs, (+k, (+x, (+t, a)))))))))):
      +two = N.Prog.two(g)
      (Q.link(False{}, False{}, two, v, u, 47n, ep, z, {==}, {==}, ek), ((Q.link(False{}, False{}, two, v, u, 17n, S.Doing(l, own), z, {==}, {==}, ed), (Sn.place(own, False{}, False{}, two, v, u, z, pl), Sn.ready(False{}, False{}, two, v, u, own, es, said, z, rd))),
        (s, (sp, (m, (st, (xs, (k, (x, (t, start(g, l, own, e, es, xs, cs, s, m, k, x, t, v, u, z, a)))))))))))

# LAW
def move(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +u: Mm.Buffers, +vw: S.View.of(bs, l, N.Prog.two(g), u), h: Lc.Start.now(g, ep, said, cs, bs, l, own, e, es)) ->
  Gc.And(S.Records.at(es, cs), On(g, ep, said, cs, l, own, e, es, u)):
  match h:
    case (re, (+v, (+vo, o))):
      (re, on(g, ep, said, cs, l, own, e, es, v, u, sim(bs, l, N.Prog.two(g), v, u, vo, vw), o))
