# A value written into a frame of control
# =======================================
#
# LEMMA tracks: the lane tracks its task also after writes into its frames. These are behind the registers of the lane (the words before 64) and before its links: Apart. From ./lanes_control.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_atop.bend as At
import ./lanes_control.bend as Co

# all writes are to control, and in the frames
def Apart(+cs: St.Stores(), +two: Nat) -> Data:
  Gc.And(S.Yes(Co.None1(cs)), Gc.And(Co.Out(cs, 0n, 64n), Co.Out(cs, Sl.Slice.links(two), Sl.Slice.size(two))))

def low(+two: Nat, +i: Nat) -> Gc.Le(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), i)):
  K.le.add(Sl.Slice.links(two), i)

# the word i of the links
def high(+two: Nat, +i: Nat, +h: Gc.Le(1n+i, 128n)) -> Gc.Le(1n+Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two)):
  Sl.link.word(two, i, h)

def one(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, +t: St.There(cs, v), +o: Co.Out(cs, Sl.Slice.links(two), Sl.Slice.size(two)), +fs: Co.Fits(Sl.Slice.size(two)), +h: Gc.Le(1n+i, 128n), l: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(St.After(cs, v), two, Gr.U(i), x):
  Co.link(cs, v, two, i, Sl.Slice.links(two), Sl.Slice.size(two), x, t, o, fs, low(two, i), high(two, i, h), l)

def own(o: Maybe<&2, S.Own>, +cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +t: St.There(cs, v), +out: Co.Out(cs, Sl.Slice.links(two), Sl.Slice.size(two)), +fs: Co.Fits(Sl.Slice.size(two)), h: S.Own.at(o, v, two)) -> S.Own.at(o, St.After(cs, v), two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      (one(cs, v, two, 64n, S.Bytes(id), t, out, fs, {==}, a), (one(cs, v, two, 65n, 3, t, out, fs, {==}, b), one(cs, v, two, 102n, S.Bytes(id), t, out, fs, {==}, c)))

def last(c: Nat, +k: Nat, +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +s: S.Space, +t: St.There(cs, v), +no: S.Yes(Co.None1(cs)), +out: Co.Out(cs, Sl.Slice.links(two), Sl.Slice.size(two)), +fs: Co.Fits(Sl.Slice.size(two)), +hk: Gc.Le(k, 8n), h: J.Last(c, k, vs, v, two, s)) -> J.Last(c, k, vs, St.After(cs, v), two, s):
  match c h:
    case 0n h:
      h
    case 1n+(+p) Tuple{+w, Tuple{q, Tuple{x, Inl{Tuple{+e, Tuple{+f, Tuple{g, y}}}}}}}:
      +h8 = {(%Equal.sym(Nat, 1n+p, k, K.eq.nat(1n+p, k, e)) : Gc.Le(_, 8n); hk) : Gc.Le(1n+p, 8n)}
      (w, (Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, J.Root(s, p)), Me.Read(v, 1, J.Root(s, p)), Some{w}, Co.read1(v, St.After(cs, v), Co.same1(cs, v, t, no), J.Root(s, p)), q), (x, Inl{(e, (f, (one(cs, v, two, Nat.add(65n, Nat.double(p)), f, t, out, fs,
        Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}}, Li.E.k{128n}, (h8, (h8, Unit{})), {==}), g), y)))})))
    case 1n+(+p) Tuple{+w, Tuple{q, Tuple{x, Inr{z}}}}:
      (w, (Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, J.Root(s, p)), Me.Read(v, 1, J.Root(s, p)), Some{w}, Co.read1(v, St.After(cs, v), Co.same1(cs, v, t, no), J.Root(s, p)), q), (x, Inr{z})))

# LEMMA
def tracks(+o: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +hole: Bool, +enters: Bool, +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, +t: St.There(cs, v), +fs: Co.Fits(Sl.Slice.size(two)), +h8: Gc.Le(J.Offered(o, es), 8n), a: Apart(cs, two),
  h: J.Tracks(o, es, xs, hole, enters, vs, v, n, ms, two, c, s)) -> J.Tracks(o, es, xs, hole, enters, vs, St.After(cs, v), n, ms, two, c, s):
  match c a h:
    case S.Cells{+m, _, _, _} Tuple{+no, Tuple{+o1, +o2}} Tuple{+k, Tuple{Tuple{x1, Tuple{x2, Tuple{x3, Tuple{Tuple{+sp, x4}, x5}}}}, Tuple{la, Tuple{ow, Tuple{of, Tuple{wa, Tuple{sa, wo}}}}}}}:
      +l = Sl.Slice.links(two)
      +i = S.Own.count(o)
      (k, ((x1, (x2, (x3, ((sp, x4), x5)))), (last(J.Count(o, es, xs), k, vs, cs, v, two, s, t, no, o2, fs, K.le.trans(k, J.Offered(o, es), 8n, At.split.le(o, es, k, sp), h8), la), (own(o, cs, v, two, t, o2, fs, ow),
        (Co.offers(es, cs, v, two, i, l, Sl.Slice.size(two), t, o2, fs, low(two, Nat.add(64n, Nat.double(i))),
            Li.le([l, J.Offered(o, es)], [Li.Two{Li.E.v{1n}, Li.E.k{8n}}, Li.Two{Li.E.v{1n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, (h8, (h8, Unit{})), {==}), of),
          (wa, (Co.space(cs, v, n, s, t, o1, sa), Co.cells(m, v, St.After(cs, v), Co.same1(cs, v, t, no), n, ms, wo))))))))
