import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru

# A lane without work after its start, whether it needs the board or not
# ======================================================================

# The passes for the board
# ------------------------

# 8 boards are a pass, so 1 + m passes are enough for 8 (1 + m)
def passes.le(m: Nat, n: Nat, h: Li.Le(n, Nat.mul(1n+m, 8n))) -> Li.Le(Bt.Passes(n), 1n+m):
  match m n:
    case +m 0n:
      K.le.add(1n, m)
    case +m 1n:
      K.le.add(1n, m)
    case +m 2n:
      K.le.add(1n, m)
    case +m 3n:
      K.le.add(1n, m)
    case +m 4n:
      K.le.add(1n, m)
    case +m 5n:
      K.le.add(1n, m)
    case +m 6n:
      K.le.add(1n, m)
    case +m 7n:
      K.le.add(1n, m)
    case +m 8n:
      K.le.add(1n, m)
    case 0n 8n+(1n+(+p)):
      K.ff(Li.Le(1n+Bt.Passes(1n+p), 1n), h)
    case 1n+m 8n+(1n+(+p)):
      passes.le(m, 1n+p, h)

# the turns that are left when they are read
def split(+c: Nat, +k0: Nat, +h: Li.Le(c, 8n)) -> {Nat.add(c, 1n+Nat.add(Nat.sub(8n, c), k0)) == 9n+k0 : Nat}:
  +d = Nat.sub(8n, c)
  Equal.trans(Nat, Nat.add(c, 1n+Nat.add(d, k0)), 1n+Nat.add(Nat.add(c, d), k0), 9n+k0, Li.lineq([c, d, k0], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}),
    Equal.cong(Nat, Nat, x => 1n+Nat.add(x, k0), Nat.add(c, d), 8n, K.le.sub(c, 8n, h)))

def at.epoch(b: Bool, +two: Nat, +l: Nat, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32) -> {V.Find(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), 1n, 47) == Some{Ar.Num{ep}} : Maybe<&2, Ar.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def not.false(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def zero(+x: U32, h: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  No.eq.of(x, 0, not.false(U32.is_eq(x, 0), h))

# LEMMA. u: how many lanes the last dispatch had. xs: what those show that count
def either(t: Bool, +k0: Nat, +vs: Ru.Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +wn: Nat, +f: U32, +lt: U32, +sa: U32, +sp: U32, +en: U32, +jo: U32, +rd: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +w: Rt.Recs, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +p: U32, +i: U32, +j: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +br: U32, +xs: Ru.Xs(), +u: Nat, +hm: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +hy: {U32.is_eq(y0, 6) == False{} : Bool}, +hd: {U32.is_lt(Gr.U(l), Gr.U(wn)) == True{} : Bool}, +hp: {Me.Read(bs, 0, Dt.Said(Ln.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +al: V.All(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +am: V.All(Ir.More(sa, p0, p1, p2, p3, p4, p5, p6, p7), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +hc: Wr.In(bs, 0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two))), +mc: Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two))), +mi: Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), i, j), +ap: {Wr.Apart(0, Ie.Count.at(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), Gr.U(two)), i, j) == True{} : Bool}, +mp: Rr.Miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0, Ie.Piece.at(Ln.Halves(two), b)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Con{V.Fact{G.T(), Ar.Num{U32.and(br, 29)}}, Con{V.Fact{G.Stage(), Ar.Num{9}}, Con{V.Fact{G.Ready(), Ar.Num{rd}}, Ru.Kept(two, l, b, wn, en, jo, sp, rd, lt, v0, v1, v2, v3, v4, p)}}}, Ln.Areas(Ln.Halves(two))), vs), +sl: Se.Small(l), +hb: V.Holds(1n, Rt.Board(Bool.not(b)), br, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +l64: A.Yes(Nat.is_lt(l, 64n)), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +ca: If.Calm(xs), +sh: Bt.Shown(xs, 0n, bs, two, b, ep), +w64: A.Yes(Nat.is_le(wn, 64n)), +u64: A.Yes(Nat.is_le(u, 64n)), +hu: Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), +ln: {List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, +et: {U32.is_ne(U32.and(br, 29), 0) == t : Bool}) -> Ru.Done(Ru.Rest(9n+k0, Gr.U(l), vs, bs), Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), bs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), i, j):
  match t:
    case False{}:
      Ru.unread(8n+k0, vs, bs, two, l, b, wn, f, lt, sa, sp, en, jo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, p0, p1, p2, p3, p4, p5, p6, p7, br, hm, hy, hd, hp, hf, fi, al, am, hc, mc, mi, ap, mp, r, ha, sl, hb, zero(U32.and(br, 29), et))
    case True{}:
      +c = Bt.Passes(List.length(&2, U32, xs))
      %split(c, k0, passes.le(7n, List.length(&2, U32, xs), len)) : Ru.Done(Ru.Rest(_, Gr.U(l), vs, bs), Ie.Words(v0, v1, v2, v3, v4, 0, en, jo, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, 0, fl, ep, old, Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, p), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), Rt.Rec(w, 11n), ep, old, Dt.Low(p, Gr.U(l), Y.Pages(p))), ep), o1, o2, o3, o4), bs, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), i, j)
      Ru.read(Nat.add(Nat.sub(8n, c), k0), vs, bs, two, l, b, wn, f, lt, sa, sp, en, jo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, p0, p1, p2, p3, p4, p5, p6, p7, br, xs, ep, u, hm, hy, hd, hp, hf, fi, al, am, hc, mc, mi, ap, mp, r, ha, sl, hb, l64, len, ca, Ln.slot(bs, two, l, Ln.Halves(two), 47n, ep, Ln.halves(two), V.find(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, 0, fl, ep, old, o0, o1, o2, o3, o4), 1n, 47, Ar.Num{ep}, Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs, al, at.epoch(b, two, l, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, fl, ep, old, o0, o1, o2, o3, o4))), sh, et, w64, u64, hu, ln)
