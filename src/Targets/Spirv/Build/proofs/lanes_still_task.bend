# The clauses of the state that say something of one task, when the end of a lane changed only its words
# =======================================================================================================
#
# As lanes_still_lane.bend, for the tasks: what a lane does that has one. l: the lane that ends; r: whether the next dispatch reads the bank 1; bs, cs: the buffers before and after.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_still.bend as Q
import ./lanes_still_lane.bend as L

# The status that a walk came to
# ------------------------------

def six(n: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(n, w, 0, 0n, v, 0, 0n), e: S.Words.both(n, u, 0, 0n, v, 0, 0n)) -> S.Words.both(n, w, 0, 0n, u, 0, 0n):
  match n a e:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, more} Tuple{y, rest}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), x, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), y)), six(p, w, v, u, more, rest))

def zero(+w: Mm.Buffers, +v: Mm.Buffers, a: S.Words.both(6n, w, 0, 0n, v, 0, 0n), z: S.Control.is(v, 0, 0)) -> S.Control.is(w, 0, 0):
  match a:
    case (_, (_, (_, (_, (_, (x, _)))))):
      Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, x, z)

def status(+w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, s: Q.Status(v, u, 0n), h: N.Status.now(w, v)) -> N.Status.now(w, u):
  match s h:
    case _ Inl{a}:
      Inl{a}
    case Inl{e} Inr{a}:
      Inr{six(6n, w, v, u, a, e)}
    case Inr{Tuple{z, _}} Inr{a}:
      Inl{zero(w, v, a, z)}

# What the lane does
# ------------------

def goes(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Lane.goes(g, l, own, c, es, cs, p, v)) -> N.Lane.goes(g, l, own, c, es, cs, p, u):
  match g s h:
    case N.Prog{_, _, +y, _, +two, _} +s Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, Tuple{a4, a5}}, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{Tuple{b1, b2}, b3}}}}}}}}}}}}}}}}}}}:
      (x, (z, (o, (w, (m, (ns, (j, (hs, (k, (a1, (a2, ((L.saved(z, b, r, two, v, u, s, a3), (status(w, v, u, Q.status(b, r, two, v, u, s), a4), a5)), (xs, (ys, (t, (a7, (a8, (a9, ((L.held(l, y, ns, cs, p, m, b, r, two, t, v, u, s, b1), L.scan.same(b, r, two, t, v, u, s, b2)),
        L.task.words(own, c, k, es, xs, ys, b, r, two, v, u, Se.Cells.seen(cs, m, ns), p, s, b3))))))))))))))))))))

def comes(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Lane.comes(g, l, own, c, es, cs, p, v)) -> N.Lane.comes(g, l, own, c, es, cs, p, u):
  match g s h:
    case N.Prog{_, _, _, _, +two, _} +s Tuple{a0, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+j, Tuple{+k, Tuple{Tuple{a1, Tuple{a2, Tuple{a3, a4}}}, Tuple{a5, Tuple{a6, a7}}}}}}}}}}:
      (a0, (x, (z, (o, (w, (j, (k, ((L.saved(x, b, r, two, v, u, s, a1), (L.view.same(0n, b, r, two, o, v, u, s, a2), (L.scan.same(b, r, two, o, v, u, s, a3), a4))), (a5, (a6, L.task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, b, r, two, v, u, cs, p, s, a7)))))))))))

def leaves(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: L.Entries(), +q: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Lane.leaves(g, l, own, es, q, fs, id, cs, p, v)) -> N.Lane.leaves(g, l, own, es, q, fs, id, cs, p, u):
  match h:
    case Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{Tuple{a7, Tuple{a8, a9}}, c1}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +k = Gr.U(Nat.add(S.Own.count(own), 1n+L.Len(es)))
      (x, (o, (m, (ns, (L.held(l, N.Prog.layout(g), ns, cs, p, m, b, r, two, o, v, u, s, a1), (L.scan.same(b, r, two, o, v, u, s, a2), (L.saved(x, b, r, two, v, u, s, a3), (a4, (Q.link(b, r, two, v, u, 17n, 4, s, {==}, {==}, a5), (Q.link(b, r, two, v, u, 21n, 1, s, {==}, {==}, a6),
        ((Q.link(b, r, two, v, u, 20n, k, s, {==}, {==}, a7), (Q.link(b, r, two, v, u, 44n, k, s, {==}, {==}, a8), Q.link(b, r, two, v, u, 45n, k, s, {==}, {==}, a9))), L.waits(b, r, two, v, u, own, es, id, s, c1))))))))))))

# words of control that stand in the memory: a parked place
def parked.words(n: Nat, +o: Mm.Buffers, +i: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, +e: L.Memory.same(v, u), h: S.Words.both(n, o, 0, i, v, 1, j)) -> S.Words.both(n, o, 0, i, u, 1, j):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, more}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(o, 0, Gr.U(Nat.add(i, p))), Me.Read(v, 1, Gr.U(Nat.add(j, p))), Me.Read(u, 1, Gr.U(Nat.add(j, p))), x, Equal.sym(Maybe<&2, U32>, Me.Read(u, 1, Gr.U(Nat.add(j, p))), Me.Read(v, 1, Gr.U(Nat.add(j, p))), Q.read(v, u, Gr.U(Nat.add(j, p)), Me.Read(v, 1, Gr.U(Nat.add(j, p))), e, {==}))),
        parked.words(p, o, i, v, u, j, e, more))

def parked.at(g: S.Prog, +a: Nat, x: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: L.Memory.same(v, u), h: S.Parked.at(g, a, x, o, v)) -> S.Parked.at(g, a, x, o, u):
  match g x h:
    case S.Prog{_, _, _, _, +two} S.Cpu{+pc, +fp, +alt, _, +acc} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}:
      +at = {Nat.add(a, two) : Nat}
      (parked.words(Nat.double(two), o, Nat.add(128n, Nat.double(two)), v, u, Nat.double(a), e, a1), (parked.words(16n, o, Nat.add(Sl.Slice.links(two), 64n), v, u, Nat.double(at), e, a2),
        (L.note(v, u, at, 36, fp, e, a3), (L.note(v, u, at, 37, alt, e, a4), (L.note(v, u, at, 38, acc, e, a5), (L.note(v, u, at, 39, pc, e, a6), a7))))))

def code(+o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Sc.Shared.same(u, v), h: Gc.And(Sc.Buffer.same(o, v, 2), Sc.Buffer.same(o, v, 3))) -> Gc.And(Sc.Buffer.same(o, u, 2), Sc.Buffer.same(o, u, 3)):
  match k h:
    case Tuple{_, Tuple{e2, e3}} Tuple{a, c}:
      (L.buffer(o, v, u, 2, e2, a), L.buffer(o, v, u, 3, e3, c))

def parks(+g: N.Prog, +es: L.Entries(), +q: Nc.Beside, +fs: S.Frames(), +id: Nat, +said: List<&2, Nat>, +cs: S.Cells, +p: S.Space, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Root.parks(g, es, q, fs, id, said, cs, p, v)) -> N.Root.parks(g, es, q, fs, id, said, cs, p, u):
  match h:
    case Tuple{+a, Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{+rs, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{Tuple{a5, Tuple{a6, Tuple{a7, a8}}}, Tuple{c1, Tuple{Tuple{c2, c3}, c4}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +e = Q.memory(b, r, two, v, u, s)
      +at = {Nat.add(a, two) : Nat}
      +k = Gr.U(1n+L.Len(es))
      (a, (x, (o, (m, (ns, (rs, (Q.link(b, r, two, v, u, 119n, S.Bytes(a), s, {==}, {==}, a1), (Q.link(b, r, two, v, u, 120n, S.Bytes(id), s, {==}, {==}, a2), (a3, (parked.at(N.Prog.old(g), a, x, o, v, u, e, a4),
        ((L.note(v, u, at, 32, k, e, a5), (L.note(v, u, at, 33, k, e, a6), (L.note(v, u, at, 34, k, e, a7), L.note(v, u, at, 35, rs, e, a8)))), (c1, ((c2, code(o, v, u, Q.shared(b, r, two, v, u, s), c3)), c4)))))))))))))
