# lanes: the turns that load the words of a call
# ==============================================
#
# One lemma for each instruction of Lo.Code (lanes_loads.bend), and what a write into a frame leaves as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as St
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/values.bend as V
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/control.bend as Ct
import ../../Link/proofs/may_slots.bend as Ms
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/turn_border.bend as Tb
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_loads.bend as Lo

# What a write into a frame leaves
# --------------------------------

def reads(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +i: Nat, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +fq: {Nu.fits(Nms.n31(), q) == True{} : Bool}, +fi: {Nu.fits(Nms.n31(), i) == True{} : Bool}, +ne: {Nat.is_eq(i, q) == False{} : Bool}, +x: U32, +y: U32, h0: W.Holds(v, 0, Ls.At(i), x, y)) -> W.Holds(v2, 0, Ls.At(i), x, y):
  Ls.holds.put.other(v, 0, Ls.At(q), l, h, v2, 0, Ls.At(i), x, y, p, Ls.apart.at.ll(0, q, i, fq, fi, ne), Ls.apart.at.hl(0, q, i, fq, fi), Ls.apart.at.lh(0, q, i, fq, fi), Ls.apart.at.hh(0, q, i, fq, fi, ne), h0)

# one word of 32 bits: the first or the second of the slot i
def low(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +i: Nat, +x: U32, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +fq: {Nu.fits(Nms.n31(), q) == True{} : Bool}, +fi: {Nu.fits(Nms.n31(), i) == True{} : Bool}, +ne: {Nat.is_eq(i, q) == False{} : Bool}, h0: {Me.Read(v, 0, Ls.At(i)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v2, 0, Ls.At(i)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(v2, 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{x}, W.puts.other(v, 0, Ls.At(q), l, h, v2, 0, Ls.At(i), p, Ls.apart.at.ll(0, q, i, fq, fi, ne), Ls.apart.at.hl(0, q, i, fq, fi)), h0)

def high(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +i: Nat, +x: U32, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +fq: {Nu.fits(Nms.n31(), q) == True{} : Bool}, +fi: {Nu.fits(Nms.n31(), i) == True{} : Bool}, +ne: {Nat.is_eq(i, q) == False{} : Bool}, h0: {Me.Read(v, 0, U32.add(Ls.At(i), 1)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v2, 0, U32.add(Ls.At(i), 1)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(v2, 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{x}, W.puts.other(v, 0, Ls.At(q), l, h, v2, 0, U32.add(Ls.At(i), 1), p, Ls.apart.at.lh(0, q, i, fq, fi), Ls.apart.at.hh(0, q, i, fq, fi, ne)), h0)

def space(+nn: Lr.Nums, s: S.Space, +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +fq: {Nu.fits(Nms.n31(), q) == True{} : Bool}, +q6: Gc.Le(64n, q), h0: S.Space.at(nn, v, s)) -> S.Space.at(nn, v2, s):
  match s h0:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +li, +from, +to, +top, +full, +end, +next}, _} Tuple{ws, Tuple{x20, Tuple{x21, Tuple{x22, Tuple{x25, x27}}}}}:
      (Ls.words.put.above(Gc.Regs.words(Gc.Regs{hp, li, from, to, top, full, end, next}), v, 0, q, l, h, v2, nn, 8n, p, fq, K.le.trans(16n, 64n, q, {==}, q6), ws), (Ls.word.put.at(v, 0, q, l, h, v2, nn, Nt.Wd.adr{start}, 20n, p, fq, Nu.fits.le(Nms.n31(), 20n, q, K.le.trans(20n, 64n, q, {==}, q6), fq), K.lt.ne(20n, q, K.le.lt(20n, q, K.le.trans(21n, 64n, q, {==}, q6))), x20), (Ls.word.put.at(v, 0, q, l, h, v2, nn, Nt.Wd.adr{old}, 21n, p, fq, Nu.fits.le(Nms.n31(), 21n, q, K.le.trans(21n, 64n, q, {==}, q6), fq), K.lt.ne(21n, q, K.le.lt(21n, q, K.le.trans(22n, 64n, q, {==}, q6))), x21), (Ls.word.put.at(v, 0, q, l, h, v2, nn, Nt.Wd.num{0n}, 22n, p, fq, Nu.fits.le(Nms.n31(), 22n, q, K.le.trans(22n, 64n, q, {==}, q6), fq), K.lt.ne(22n, q, K.le.lt(22n, q, K.le.trans(23n, 64n, q, {==}, q6))), x22), (Ls.word.put.at(v, 0, q, l, h, v2, nn, Nt.Wd.adr{lim}, 25n, p, fq, Nu.fits.le(Nms.n31(), 25n, q, K.le.trans(25n, 64n, q, {==}, q6), fq), K.lt.ne(25n, q, K.le.lt(25n, q, K.le.trans(26n, 64n, q, {==}, q6))), x25), Ls.word.put.at(v, 0, q, l, h, v2, nn, Nt.Wd.adr{base}, 27n, p, fq, Nu.fits.le(Nms.n31(), 27n, q, K.le.trans(27n, 64n, q, {==}, q6), fq), K.lt.ne(27n, q, K.le.lt(27n, q, K.le.trans(28n, 64n, q, {==}, q6))), x27))))))

def arrays(+nn: Lr.Nums, +m: H.Mem(), s: S.Space, +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +fq: {Nu.fits(Nms.n31(), q) == True{} : Bool}, +q6: Gc.Le(64n, q), h0: S.Arrays.at(0n, nn, v, m, s)) -> S.Arrays.at(0n, nn, v2, m, s):
  match s h0:
    case S.Space{_, _, _, _, _, _} Tuple{x, Tuple{+e, Tuple{y, z}}}:
      (Ls.arrays.put.ctl(Nt.Mem.get(m, Nt.Flat.at()), v, q, l, h, v2, nn, p, fq, K.le.trans(Nms.n20(), 64n, q, {==}, q6), x), (e, (y, Ls.counts.put.ctl(v, q, l, h, v2, 1, 16n, e, p, fq, K.le.trans(18n, 64n, q, {==}, q6), z))))

def code(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +i: U32, +x: U32, +p: W.Put(v, 0, Ls.At(q), l, h, v2), h0: Fe.At(v, 3, i, x)) -> Fe.At(v2, 3, i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(v2, 3, i), Me.Read(v, 3, i), Some{x}, Bl.same3.read(v, v2, i, Bl.same3.put(v, 0, Ls.At(q), l, h, v2, p, {==})), h0)

# LEMMA: all but the slot q is as it was
def keep(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +q6: Gc.Le(64n, q), +qe: Gc.Le(1n+q, Fr.Frame.end(tp)), +n0: {Nat.is_eq(Lo.F(tp), q) == False{} : Bool}, +n1: {Nat.is_eq(1n+Lo.F(tp), q) == False{} : Bool}, +f1: Gc.Le(2n+Lo.F(tp), Fr.Frame.end(tp)), k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2):
  match k:
    case (+ro, (st, (x0, (x1, (cd, (ws, (sp, (hi23, (hi27, (ar0, me)))))))))):
      +fq = {Fr.room.fits(v, tp, q, ro, qe) : {Nu.fits(Nms.n31(), q) == True{} : Bool}}
      (Fr.room.put(v, 0, {==}, Ls.At(q), l, h, v2, tp, p, ro), (low(v, q, l, h, v2, 0n, 0, p, fq, {==}, K.lt.ne(0n, q, K.le.lt(0n, q, K.le.trans(1n, 64n, q, {==}, q6))), st),
        (low(v, q, l, h, v2, Lo.F(tp), Cd.Low8(a), p, fq, Fr.room.fits(v, tp, Lo.F(tp), ro, K.le.trans(1n+Lo.F(tp), 2n+Lo.F(tp), Fr.Frame.end(tp), K.le.right(1n, 1n+Lo.F(tp)), f1)), n0, x0), (reads(v, q, l, h, v2, 1n+Lo.F(tp), p, fq, Fr.room.fits(v, tp, 1n+Lo.F(tp), ro, f1), n1, fw, hf, x1),
          (code(v, q, l, h, v2, fw, ar, p, cd), (Ls.words.put.buf(Lo.Words(m, a, ar), v, 0, Ls.At(q), l, h, v2, nn, 1, a, p, {==}, ws),
            (space(nn, s, v, q, l, h, v2, p, fq, q6, sp), (high(v, q, l, h, v2, 11n, 0, p, fq, Nu.fits.le(Nms.n31(), 11n, q, K.le.trans(11n, 64n, q, {==}, q6), fq), K.lt.ne(11n, q, K.le.lt(11n, q, K.le.trans(12n, 64n, q, {==}, q6))), hi23), (high(v, q, l, h, v2, 13n, 0, p, fq, Nu.fits.le(Nms.n31(), 13n, q, K.le.trans(13n, 64n, q, {==}, q6), fq), K.lt.ne(13n, q, K.le.lt(13n, q, K.le.trans(14n, 64n, q, {==}, q6))), hi27),
              (arrays(nn, m, s, v, q, l, h, v2, p, fq, q6, ar0), Ls.words.put.buf(m, v, 0, Ls.At(q), l, h, v2, Lw.Marked(nn, ms), 1, 0n, p, {==}, me)))))))))))
