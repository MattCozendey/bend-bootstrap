# lanes: the turns that load the words of a call
# ==============================================
#
# One lemma for each instruction of Lo.Code (lanes_loads.bend), and what a write into a frame leaves as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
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
import ../../Link/proofs/decode.bend as De
import ../../../../Shared/proofs/half.bend as H2
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_loads.bend as Lo
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/buffers.bend as Bf
import ../../../../Compiler/Native/proofs/view.bend as Vi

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
    case S.Space{_, _, _, _, _, _} Tuple{Tuple{x, xz}, Tuple{+e, Tuple{y, z}}}:
      ((Ls.arrays.put.ctl(Nt.Mem.get(m, Nt.Flat.at()), v, q, l, h, v2, nn, p, fq, K.le.trans(Nms.n20(), 64n, q, {==}, q6), x), Ce.flat.zero.move(v, v2, Vi.Wds.length(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at()))), Bf.put(v, 0, Ls.At(q), l, h, v2, 2, p, {==}), xz)), (e, (y, Ls.counts.put.ctl(True{}, v, q, l, h, v2, 1, 16n, e, p, fq, K.le.trans(18n, 64n, q, {==}, q6), z))))

def ground(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +nn: Lr.Nums, +tp: Nat, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +fq: {Nu.fits(Nms.n31(), q) == True{} : Bool}, +q6: Gc.Le(64n, q), h0: N.Ground.frame(0n, nn, tp, v)) -> N.Ground.frame(0n, nn, tp, v2):
  match h0:
    case (+t, (+bank, (pl, (a, b)))):
      (t, (bank, (pl, (low(v, q, l, h, v2, 32n, U32.add(t, 33), p, fq, Nu.fits.le(Nms.n31(), 32n, q, K.le.trans(32n, 64n, q, {==}, q6), fq), K.lt.ne(32n, q, K.le.lt(32n, q, K.le.trans(33n, 64n, q, {==}, q6))), a), high(v, q, l, h, v2, 32n, Gr.U(Fr.Fp(0n, tp, bank)), p, fq, Nu.fits.le(Nms.n31(), 32n, q, K.le.trans(32n, 64n, q, {==}, q6), fq), K.lt.ne(32n, q, K.le.lt(32n, q, K.le.trans(33n, 64n, q, {==}, q6))), b)))))

def code(+v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +i: U32, +x: U32, +p: W.Put(v, 0, Ls.At(q), l, h, v2), h0: Fe.At(v, 3, i, x)) -> Fe.At(v2, 3, i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(v2, 3, i), Me.Read(v, 3, i), Some{x}, Bl.same3.read(v, v2, i, Bl.same3.put(v, 0, Ls.At(q), l, h, v2, p, {==})), h0)

# LEMMA: all but the slot q is as it was
def keep(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +v2: Mm.Buffers, +p: W.Put(v, 0, Ls.At(q), l, h, v2), +q6: Gc.Le(64n, q), +qe: Gc.Le(1n+q, Fr.Frame.end(tp)), +n0: {Nat.is_eq(Lo.F(tp), q) == False{} : Bool}, +n1: {Nat.is_eq(1n+Lo.F(tp), q) == False{} : Bool}, +f1: Gc.Le(2n+Lo.F(tp), Fr.Frame.end(tp)), k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v)) -> Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, v2):
  match k:
    case (+ro, ((st, (st1, st5)), (x0, (x1, (cd, (ws, (sp, ((hi57, h28), (gf, (ar0, me)))))))))):
      +fq = {Fr.room.fits(v, tp, q, ro, qe) : {Nu.fits(Nms.n31(), q) == True{} : Bool}}
      (Fr.room.put(v, 0, {==}, Ls.At(q), l, h, v2, tp, p, ro), ((low(v, q, l, h, v2, 0n, 0, p, fq, {==}, K.lt.ne(0n, q, K.le.lt(0n, q, K.le.trans(1n, 64n, q, {==}, q6))), st), (high(v, q, l, h, v2, 0n, 0, p, fq, {==}, K.lt.ne(0n, q, K.le.lt(0n, q, K.le.trans(1n, 64n, q, {==}, q6))), st1), high(v, q, l, h, v2, 2n, 0, p, fq, Nu.fits.le(Nms.n31(), 2n, q, K.le.trans(2n, 64n, q, {==}, q6), fq), K.lt.ne(2n, q, K.le.lt(2n, q, K.le.trans(3n, 64n, q, {==}, q6))), st5))),
        (low(v, q, l, h, v2, Lo.F(tp), Cd.Low8(a), p, fq, Fr.room.fits(v, tp, Lo.F(tp), ro, K.le.trans(1n+Lo.F(tp), 2n+Lo.F(tp), Fr.Frame.end(tp), K.le.right(1n, 1n+Lo.F(tp)), f1)), n0, x0), (reads(v, q, l, h, v2, 1n+Lo.F(tp), p, fq, Fr.room.fits(v, tp, 1n+Lo.F(tp), ro, f1), n1, fw, hf, x1),
          (code(v, q, l, h, v2, fw, ar, p, cd), (Ls.words.put.buf(Lo.Words(m, a, ar), v, 0, Ls.At(q), l, h, v2, nn, 1, a, p, {==}, ws),
            (space(nn, s, v, q, l, h, v2, p, fq, q6, sp), ((high(v, q, l, h, v2, 28n, 0, p, fq, Nu.fits.le(Nms.n31(), 28n, q, K.le.trans(28n, 64n, q, {==}, q6), fq), K.lt.ne(28n, q, K.le.lt(28n, q, K.le.trans(29n, 64n, q, {==}, q6))), hi57), Ls.word.put.at(v, 0, q, l, h, v2, nn, Nt.Wd.adr{N.Space.old(s)}, 28n, p, fq, Nu.fits.le(Nms.n31(), 28n, q, K.le.trans(28n, 64n, q, {==}, q6), fq), K.lt.ne(28n, q, K.le.lt(28n, q, K.le.trans(29n, 64n, q, {==}, q6))), h28)), (ground(v, q, l, h, v2, nn, tp, p, fq, q6, gf),
              (arrays(nn, m, s, v, q, l, h, v2, p, fq, q6, ar0), Ls.words.put.buf(m, v, 0, Ls.At(q), l, h, v2, Lw.Marked(nn, ms), 1, 0n, p, {==}, me)))))))))))

# Where the words are
# -------------------

def Fit(+a: Nat) -> Data:
  {Nu.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}

# the word i behind the address a, as an instruction finds it
def addr(+a: Nat, +i: Nat, +fa: Fit(a)) -> {U32.add(O.Right(Cd.Low8(a), 2n), O.Left(U32.from_nat(i), 1n)) == Ls.At(Nat.add(i, a)) : U32}:
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), Ls.At(a), Rf.low8.right2(a, fa)) : {U32.add(_, O.Left(U32.from_nat(i), 1n)) == Ls.At(Nat.add(i, a)) : U32}
  %Tb.shl.add(U32.from_nat(a), U32.from_nat(i)) : {_ == Ls.At(Nat.add(i, a)) : U32}
  %K.add.comm(a, i) : {O.Left(U32.add(U32.from_nat(a), U32.from_nat(i)), 1n) == Ls.At(_) : U32}
  Equal.sym(U32, Ls.At(Nat.add(a, i)), O.Left(U32.add(U32.from_nat(a), U32.from_nat(i)), 1n), Ls.at.place(a, i))

# what both frames have: 3 slots or more, and all in control
def Frames(+tp: Nat) -> Data:
  Gc.Le(3n, tp)

def f.end(+tp: Nat, +bank: Bool, +j: Nat, +h: Gc.Le(1n+j, tp)) -> Gc.Le(1n+Nat.add(Fr.Fp(1n, tp, bank), j), Fr.Frame.end(tp)):
  Fr.local.lt.end(1n, tp, bank, j, {==}, h)

def ge6(+tp: Nat, +j: Nat) -> Gc.Le(6n, Nat.add(j, Lo.F(tp))):
  K.le.trans(6n, 64n, Nat.add(j, Lo.F(tp)), {==}, K.le.trans(64n, Lo.F(tp), Nat.add(j, Lo.F(tp)), Fr.fp.ge64(1n, tp, False{}), K.le.right(j, Lo.F(tp))))

def fits(+v: Mm.Buffers, +tp: Nat, +j: Nat, +ro: Fr.Room(v, tp), +h: Gc.Le(1n+j, tp)) -> {Nu.fits(Nms.n31(), Nat.add(j, Lo.F(tp))) == True{} : Bool}:
  %K.add.comm(Lo.F(tp), j) : {Nu.fits(Nms.n31(), _) == True{} : Bool}
  Fr.room.fits(v, tp, Nat.add(Lo.F(tp), j), ro, f.end(tp, False{}, j, h))

def cell(+nn: Lr.Nums, +v: Mm.Buffers, +tp: Nat, +a: Nat, +i: Nat, +lo: U32, +hi: U32, +ro: Fr.Room(v, tp), +t3: Frames(tp), +fa: Fit(a), +fi: {Nu.fits(Nms.n20(), i) == True{} : Bool}, x0: {Me.Read(v, 0, Ls.At(Lo.F(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}, h: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi)) -> Ct.RefVal(U32.from_nat(Nat.double(tp)), Cd.Ref.cell{0n, i}, nn, lo, hi, v, Lo.F(tp)):
  +l1 = {K.le.trans(1n, 3n, tp, {==}, t3) : Gc.Le(1n, tp)}
  (Cd.Low8(a), (fits(v, tp, 0n, ro, l1), ((ge6(tp, 0n), Ms.local.loads(v, tp, U32.from_nat(Nat.double(tp)), 1n, False{}, 0n, K.p2.snd(Fr.Space(v, 0, Fr.Frame.end(tp)), Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp))), ro), ro, {==}, l1)), (fi, (x0, (%Equal.sym(U32, U32.add(O.Right(Cd.Low8(a), 2n), O.Left(U32.from_nat(i), 1n)), Ls.At(Nat.add(i, a)), addr(a, i, fa)) : W.Holds(v, 1, _, lo, hi); h))))))

def local(+nn: Lr.Nums, +v: Mm.Buffers, +tp: Nat, +j: Nat, +lo: U32, +hi: U32, +ro: Fr.Room(v, tp), +hj: Gc.Le(1n+j, tp), h: W.Holds(v, 0, Ls.At(Nat.add(j, Lo.F(tp))), lo, hi)) -> Ct.RefVal(U32.from_nat(Nat.double(tp)), Cd.Ref.local{j}, nn, lo, hi, v, Lo.F(tp)):
  (fits(v, tp, j, ro, hj), ((ge6(tp, j), Ms.local.loads(v, tp, U32.from_nat(Nat.double(tp)), 1n, False{}, j, K.p2.snd(Fr.Space(v, 0, Fr.Frame.end(tp)), Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp))), ro), ro, {==}, hj)), h))

# The turns
# ---------

def move.ins(+nn: Lr.Nums, +tp: Nat, +a: Nat, +i: Nat, +pc: U32, +kc: U32, +acc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +lo: U32, +hi: U32, +ro: Fr.Room(v, tp), +t3: Frames(tp), +fa: Fit(a), +fi: {Nu.fits(Nms.n20(), i) == True{} : Bool}, x0: {Me.Read(v, 0, Ls.At(Lo.F(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}, h: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), +hb: Bl.Block(Con{Lo.Moves(i), rest}, nn, v, pc, kc)) -> Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), Ma.Op.number(Ma.Op.move{}), U32.or(0, U32.from_nat(i)), 2, lo, hi, yl, yh)>>:
  %Ct.number.k(nn, 2) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), Ma.Op.number(Ma.Op.move{}), U32.or(0, U32.from_nat(i)), _, lo, hi, yl, yh)>>
  Ct.block.ins.x(U32.from_nat(Nat.double(tp)), Ma.Op.move{}, Cd.Ref.cell{0n, i}, 0, Cd.Word32.k{2}, rest, nn, v, pc, kc, Lo.F(tp), lo, hi, (%Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), H2.u32.zero.or(U32.from_nat(i))) : {Nu.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; Ct.fits20.from_nat(i, fi)),
    +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), U32.from_nat(k2), H2.u32.zero.or(U32.from_nat(i)), Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, 0)), Cd.Ref.cell{0n, i}, Cd.Ref.cell{j2, k2}, eq)), cell(nn, v, tp, a, i, lo, hi, ro, t3, fa, fi, x0, h), hb)

def arg.ins(+nn: Lr.Nums, +tp: Nat, +a: Nat, +i: Nat, +pc: U32, +kc: U32, +acc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +lo: U32, +hi: U32, +ro: Fr.Room(v, tp), +t3: Frames(tp), +fa: Fit(a), +fi: {Nu.fits(Nms.n20(), i) == True{} : Bool}, x0: {Me.Read(v, 0, Ls.At(Lo.F(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}, h: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, v, pc, kc)) -> Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), Ma.Op.number(Ma.Op.arg{}), U32.or(0, U32.from_nat(i)), U32.from_nat(i), lo, hi, yl, yh)>>:
  %Ct.number.k(nn, U32.from_nat(i)) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), Ma.Op.number(Ma.Op.arg{}), U32.or(0, U32.from_nat(i)), _, lo, hi, yl, yh)>>
  Ct.block.ins.x(U32.from_nat(Nat.double(tp)), Ma.Op.arg{}, Cd.Ref.cell{0n, i}, 0, Cd.Word32.k{U32.from_nat(i)}, rest, nn, v, pc, kc, Lo.F(tp), lo, hi, (%Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), H2.u32.zero.or(U32.from_nat(i))) : {Nu.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; Ct.fits20.from_nat(i, fi)),
    +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), U32.from_nat(k2), H2.u32.zero.or(U32.from_nat(i)), Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, 0)), Cd.Ref.cell{0n, i}, Cd.Ref.cell{j2, k2}, eq)), cell(nn, v, tp, a, i, lo, hi, ro, t3, fa, fi, x0, h), hb)

def placed(+v: Mm.Buffers, +v2: Mm.Buffers, +f: Nat, +j: Nat, +lo: U32, +hi: U32, p: W.Put(v, 0, Ls.At(Nat.add(f, j)), lo, hi, v2)) -> {T.Puts(v, 0, St.Place(U32.from_nat(f), U32.from_nat(j)), lo, hi) == Some{v2} : Maybe<&2, Mm.Buffers>}:
  %Ls.at.place(f, j) : {T.Puts(v, 0, _, lo, hi) == Some{v2} : Maybe<&2, Mm.Buffers>}
  p

# the word i goes to the local 2
def move.turn(+tp: Nat, +i: Nat, +pc: U32, +acc: U32, +v: Mm.Buffers, +lo: U32, +hi: U32, +v2: Mm.Buffers, +ro: Fr.Room(v, tp), +t3: Frames(tp), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.F(tp), 2n)), lo, hi, v2), ins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 6, U32.or(0, U32.from_nat(i)), 2, lo, hi, yl, yh)>>) -> St.Turns(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v2):
  match ins:
    case Tuple{+yl, Tuple{+yh, x}}:
      D.one(6, U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, U32.or(0, U32.from_nat(i)), 2, lo, hi, yl, yh, v, False{}, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, 2, lo, hi, U32.from_nat(Lo.F(tp)), v, v2, x, V.move(lo, hi, yl, yh, v)(U32.from_nat(Nat.double(tp)))(pc)(U32.from_nat(Lo.F(tp)))(U32.from_nat(Lo.A(tp)))(1)(acc)(U32.or(0, U32.from_nat(i)))(2), ({==}, {==}),
        placed(v, v2, Lo.F(tp), 2n, lo, hi, p), Ms.local.puts(v, tp, U32.from_nat(Nat.double(tp)), 1n, False{}, 2n, K.p2.snd(Fr.Space(v, 0, Fr.Frame.end(tp)), Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp))), ro), ro, {==}, t3))

# the word i is the argument i
def arg.turn(+tp: Nat, +i: Nat, +pc: U32, +acc: U32, +v: Mm.Buffers, +lo: U32, +hi: U32, +v2: Mm.Buffers, +ro: Fr.Room(v, tp), +hi1: Gc.Le(1n+i, tp), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi, v2), ins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 51, U32.or(0, U32.from_nat(i)), U32.from_nat(i), lo, hi, yl, yh)>>) -> St.Turns(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v2):
  match ins:
    case Tuple{+yl, Tuple{+yh, x}}:
      D.one(51, U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, U32.or(0, U32.from_nat(i)), U32.from_nat(i), lo, hi, yl, yh, v, False{}, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, U32.from_nat(i), lo, hi, U32.from_nat(Lo.A(tp)), v, v2, x, Ch.arg(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, U32.or(0, U32.from_nat(i)), U32.from_nat(i), lo, hi, yl, yh, v), ({==}, {==}),
        placed(v, v2, Lo.A(tp), i, lo, hi, p), Ms.local.puts(v, tp, U32.from_nat(Nat.double(tp)), 1n, True{}, i, K.p2.snd(Fr.Space(v, 0, Fr.Frame.end(tp)), Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp))), ro), ro, {==}, hi1))

# U32.from_nat(Nat.double(tp)) arguments: the word i, and the local 2
def two.ins(+nn: Lr.Nums, +tp: Nat, +a: Nat, +i: Nat, +pc: U32, +kc: U32, +acc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +lo: U32, +hi: U32, +ro: Fr.Room(v, tp), +t3: Frames(tp), +fa: Fit(a), +fi: {Nu.fits(Nms.n20(), i) == True{} : Bool}, x0: {Me.Read(v, 0, Ls.At(Lo.F(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}, h: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), +yl: U32, +yh: U32, h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, v, pc, kc)) -> Sigma<&2, &2, U32, ee => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 52, ee, U32.from_nat(i), lo, hi, yl, yh)>:
  %Ct.number.k(nn, U32.from_nat(i)) : Sigma<&2, &2, U32, ee => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 52, ee, _, lo, hi, yl, yh)>
  Ct.block.ins.xy.e0(U32.from_nat(Nat.double(tp)), Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, Cd.Word32.k{U32.from_nat(i)}, rest, nn, v, pc, kc, Lo.F(tp), lo, hi, yl, yh, _ => Unit{}, cell(nn, v, tp, a, i, lo, hi, ro, t3, fa, fi, x0, h), local(nn, v, tp, 2n, yl, yh, ro, t3, h2), hb)

def two.turn(+tp: Nat, +i: Nat, +pc: U32, +acc: U32, +v: Mm.Buffers, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +v2: Mm.Buffers, +v3: Mm.Buffers, +ro: Fr.Room(v, tp), +hi2: Gc.Le(2n+i, tp), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi, v2), +p2: W.Put(v2, 0, Ls.At(Nat.add(Lo.A(tp), 1n+i)), yl, yh, v3), ins: Sigma<&2, &2, U32, ee => St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 52, ee, U32.from_nat(i), lo, hi, yl, yh)>) -> St.Turns(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v3):
  match ins:
    case Tuple{+ee, x}:
      +r4 = {K.p2.snd(Fr.Space(v, 0, Fr.Frame.end(tp)), Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp))), ro) : Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp)))}
      D.both(52, U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, ee, U32.from_nat(i), lo, hi, yl, yh, v, False{}, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, U32.from_nat(i), lo, hi, U32.from_nat(Lo.A(tp)), v, v2, v3, x, Ch.arg_two(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, ee, U32.from_nat(i), lo, hi, yl, yh, v), ({==}, {==}),
        placed(v, v2, Lo.A(tp), i, lo, hi, p), (%Equal.sym(U32, U32.add(St.Place(U32.from_nat(Lo.A(tp)), U32.from_nat(i)), 2), St.Place(U32.from_nat(Lo.A(tp)), U32.from_nat(1n+i)), Ms.second(Lo.A(tp), i)) : {T.Puts(v2, 0, _, yl, yh) == Some{v3} : Maybe<&2, Mm.Buffers>}; placed(v2, v3, Lo.A(tp), 1n+i, yl, yh, p2)),
        Ct.add2.add1(St.Place(U32.from_nat(Lo.A(tp)), U32.from_nat(i))), Ms.local.puts(v, tp, U32.from_nat(Nat.double(tp)), 1n, True{}, i, r4, ro, {==}, K.le.trans(1n+i, 2n+i, tp, K.le.right(1n, 1n+i), hi2)),
        (%Equal.sym(U32, U32.add(St.Place(U32.from_nat(Lo.A(tp)), U32.from_nat(i)), 2), St.Place(U32.from_nat(Lo.A(tp)), U32.from_nat(1n+i)), Ms.second(Lo.A(tp), i)) : My.Yes(My.Puts(U32.from_nat(Nat.double(tp)), _)); Ms.local.puts(v, tp, U32.from_nat(Nat.double(tp)), 1n, True{}, 1n+i, r4, ro, {==}, hi2)))

def goto.ins(+nn: Lr.Nums, +tp: Nat, +i: Nat, +fw: U32, +hf: U32, +ar: U32, +pc: U32, +kc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +yl: U32, +yh: U32, +ro: Fr.Room(v, tp), +t3: Frames(tp), +fi: {Nu.fits(Nms.n20(), i) == True{} : Bool},
  h1: W.Holds(v, 0, Ls.At(1n+Lo.F(tp)), fw, hf), h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}, rest}, nn, v, pc, kc)) -> St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 66, U32.from_nat(i), ar, fw, hf, yl, yh):
  %Ct.number.k(nn, ar) : St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 66, U32.from_nat(i), _, fw, hf, yl, yh)
  Ct.block.ins.xy.nc(U32.from_nat(Nat.double(tp)), Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}, rest, nn, v, pc, kc, Lo.F(tp), fw, hf, yl, yh, Unit{}, Unit{}, Ct.fits20.from_nat(i, fi), local(nn, v, tp, 1n, fw, hf, ro, K.le.trans(2n, 3n, tp, {==}, t3), h1), local(nn, v, tp, 2n, yl, yh, ro, t3, h2), hb)

# the last word is the local 2, and the machine goes on at the function fw
def goto.turn(+nn: Lr.Nums, +tp: Nat, +i: Nat, +fw: U32, +hf: U32, +ar: U32, +pc: U32, +kc: U32, +acc: U32, +rest: List<&2, Cd.Instr>, +v: Mm.Buffers, +yl: U32, +yh: U32, +v2: Mm.Buffers, +ro: Fr.Room(v, tp), +t3: Frames(tp), +fi: {Nu.fits(Nms.n20(), i) == True{} : Bool}, +hi1: Gc.Le(1n+i, tp),
  h1: W.Holds(v, 0, Ls.At(1n+Lo.F(tp)), fw, hf), h2: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), +cd: Fe.At(v, 3, fw, ar), +p: W.Put(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), yl, yh, v2), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}, rest}, nn, v, pc, kc)) -> St.Turns(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, v, False{}, U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, acc, v2):
  +x = {goto.ins(nn, tp, i, fw, hf, ar, pc, kc, rest, v, yl, yh, ro, t3, fi, h1, h2, hb) : St.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 66, U32.from_nat(i), ar, fw, hf, yl, yh)}
  D.one(66, U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, U32.from_nat(i), ar, fw, hf, yl, yh, v, False{}, U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, acc, U32.from_nat(i), yl, yh, U32.from_nat(Lo.A(tp)), v, v2, x, Ch.goto_one(U32.from_nat(Nat.double(tp)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, acc, U32.from_nat(i), ar, fw, hf, yl, yh, v, cd), ({==}, {==}),
    placed(v, v2, Lo.A(tp), i, yl, yh, p), Ms.local.puts(v, tp, U32.from_nat(Nat.double(tp)), 1n, True{}, i, K.p2.snd(Fr.Space(v, 0, Fr.Frame.end(tp)), Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp))), ro), ro, {==}, hi1))

