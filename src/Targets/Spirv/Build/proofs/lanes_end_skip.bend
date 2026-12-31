# A lane leaves out an entry without a record, and keeps six words
# ================================================================
#
# Rest of ./lanes_end_facts.bend, from what Report reads too (Rep of ./lanes_end_report.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/report.bend as Re
import ../../Machine/proofs/still.bend as Sb
import ./lanes_state.bend as S
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_step.bend as St
import ./lanes_end_facts.bend as Ef

# The entry
# ---------

def skips.at(+vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +links: Nat, +s: U32, +b: Bool, +me: U32, +as: U32, +rp: U32, +k: Nat, +sp: U32, +lo: U32, +w0: U32, +w1: U32, +w2: U32, +w3: U32, +w4: U32, +w5: U32, +w6: U32, +w7: U32, +w8: U32, +w9: U32, +w10: U32, +w11: U32, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +f: Bool, +h: L.Yes(Nat.is_le(k, 8n)), +fi: Ar.Areas.fine(Ln.Areas(links)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Y.Facts(s, b, me, as, rp, k, sp, lo), Ln.Areas(links)), vs), +al: V.All(Y.Words(b, Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, wk, fl, ep, old, o0, o1, o2, o3, o4), Ln.Areas(links), s, bs)) -> {R.Run(G.Seq(G.Skip(), Lane.Kept.code()), n, Nil{}, vs, bs, Ln.Areas(links)) == R.Run(Lane.Kept.code(), n, [V.Fact{G.Fc(), Ar.Num{U32.from_nat(Y.Skip(Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, k, rp))}}], vs, bs, Ln.Areas(links)) : Maybe<&2, Me.St>}:
  Sb.when.two((U32.is_lt(U32.from_nat(k), rp) && U32.is_lt(U32.from_nat(k), 8)), U32.is_eq(Y.Rec(Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, k), 0), Ma.And(Ma.Lt(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.K(8))), Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Lane.Kept.code(), n, Nil{}, vs, Y.Facts(s, b, me, as, rp, k, sp, lo), Y.Words(b, Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, wk, fl, ep, old, o0, o1, o2, o3, o4), bs, Ln.Areas(links), s,
    Ar.Num{U32.and(Me.Bit(U32.is_lt(U32.from_nat(k), rp)), Me.Bit(U32.is_lt(U32.from_nat(k), 8)))}, Ar.Num{Me.Bit(U32.is_eq(Y.Rec(Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, k), 0))}, Ar.Num{U32.add(U32.from_nat(k), 1)}, Ar.Num{U32.from_nat(k)}, Ar.Num{U32.from_nat(Y.Skip(Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, k, rp))}, r, fi, (ha, ({==}, (V.known(Y.Facts(s, b, me, as, rp, k, sp, lo), vs, G.Base(), Ar.Num{s}, Ln.Areas(links), ha, {==}), al))),
    {==}, Re.and.is(U32.is_lt(U32.from_nat(k), rp), U32.is_lt(U32.from_nat(k), 8)), Re.first(k, links, s, b, me, as, rp, sp, lo, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, wk, fl, ep, old, o0, o1, o2, o3, o4, h), T.bit(U32.is_eq(Y.Rec(Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, k), 0)), {==}, {==}, Re.skipped.at(k, (U32.is_lt(U32.from_nat(k), rp) && U32.is_lt(U32.from_nat(k), 8)) && U32.is_eq(Y.Rec(Y.Recs{w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11}, k), 0), h))

def Rep.skip(r: Er.Rep) -> Nat:
  match r:
    case Er.Rep{_, _, _, +rp, +k, _, _, +w, _, _, _, _, _, _, _, _, _, _}:
      Y.Skip(w, k, rp)

# the number of the first entry changes, and nothing else
def Skipped(+r: Er.Rep) -> V.Facts():
  [V.Fact{G.Fc(), Ar.Num{U32.from_nat(Rep.skip(r))}}]

def skips(r: Er.Rep, +l: Nat, +two: Nat, +half: Nat, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +fi: Ar.Areas.fine(Ln.Areas(half)), +rm: L.Room(vs), h: Er.Has(r, l, two, half, n, vs, bs)) -> {T.Code(Ef.Rest(), n, vs, bs) == T.Code(Lane.Kept.code(), n, L.Puts(V.Un(Skipped(r), Ln.Areas(half)), vs), bs) : Maybe<&2, Me.St>}:
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, Y.Recs{+w0, +w1, +w2, +w3, +w4, +w5, +w6, +w7, +w8, +w9, +w10, +w11}, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{+hk, Tuple{+hp, Tuple{+ha, +al}}}:
      skips.at(vs, bs, n, half, Ln.Start(l, two), b, me, as, rp, k, sp, lo, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, wk, fl, ep, old, o0, o1, o2, o3, o4, True{}, hk, fi, rm, ha, al)

# A variable after some code
# --------------------------

# us: what the code set. fs: what is known of the variables before
def got(+us: V.Facts(), +fs: V.Facts(), +vs: List<&2, U32>, +rs: Ar.Areas(), +i: U32, +v: Ar.Val, +rm: L.Room(vs), +g: L.Yes(L.Sets.ok(V.Un(us, rs))), +ha: L.Has.all(V.Un(fs, rs), vs), h: {V.Var(us, fs, i) == Some{v} : Maybe<&2, Ar.Val>}) -> Bt.Vars.has(L.Puts(V.Un(us, rs), vs), i, Ar.Real(v, rs)):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(V.Un(us, rs), vs), i, 0), L.Look(V.Un(us, rs), vs, i), Some{Ar.Real(v, rs)}, L.look(V.Un(us, rs), vs, i, rm, g), V.var(us, vs, fs, i, v, rs, ha, h))
