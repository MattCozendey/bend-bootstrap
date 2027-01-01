# An instruction that the model sees in front of a turn
# =====================================================
#
# For ./lanes_hops_walk.bend. In front of a turn that looks how many pages there are the model gets more of them (Turn.sees of ../../Machine/proofs/host/sure.bend): that changes the words 34 and 35 of control, and the size of the memory. No operand of an
# instruction reads these words, and what is in the memory stays. So the jump of a hop is there before and behind it (ins).

import Base
import ../../Model/shared/shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/impl.bend as Ma
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/operand_memory.bend as Om
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ../../Link/proofs/may_slots.bend as Ms
import ./lanes_boots_host.bend as Bh
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ./lanes_follow.bend as F
import ./lanes_follow_any.bend as Fa
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_host.bend as Fo
import ./lanes_follow_swells.bend as Sw
import ./lanes_like_host.bend as Lh

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The words of an operand
# -----------------------

def low(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}:
      b

def even.low(x: U32) -> Off(low(O.Left(x, 1n))):
  match x:
    case U32{WCon{_, _}}:
      {==}

def even(c: Bool, +x: U32, e: {U32.is_eq(O.Left(x, 1n), 35) == c : Bool}) -> Off(c):
  match c:
    case False{}:
      {==}
    case True{}:
      (%Q.eq.of(O.Left(x, 1n), 35, e) : Off(low(_)); even.low(x))

def after(c: Bool, +i: U32, +h: Yes(Bool.not(U32.is_eq(34, i))), e: {U32.is_eq(U32.add(i, 1), 35) == c : Bool}) -> Off(c):
  match c:
    case False{}:
      {==}
    case True{}:
      K.ff(Off(True{}), (%Gr.cancel(i, 34, 1, Q.eq.of(U32.add(i, 1), 35, e)) : Yes(Bool.not(U32.is_eq(34, _))); h))

def flip(c: Bool, +i: U32, +j: U32, e: {U32.is_eq(j, i) == c : Bool}, h: Yes(Bool.not(U32.is_eq(i, j)))) -> Off(c):
  match c:
    case False{}:
      {==}
    case True{}:
      K.ff(Off(True{}), (%Q.eq.sym(j, i, True{}, e) : Yes(Bool.not(_)); h))

def reads.no(+i: U32, h: Yes(My.Reads(i))) -> Off(U32.is_eq(i, 34)):
  flip(U32.is_eq(i, 34), 34, i, {==}, Ms.reads.pages(i, h))

# What stays
# ----------

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# z has the code of m and its memory, or more of it
def Moves(+m: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(z, 3) == Mm.Buffers.at(m, 3) : MB()}, Gc.And({Sa.Words.of(Mm.Buffers.at(z, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}, Hp.Ex(U32, n => Gc.And({W.Size(m, 1) == Some{n} : Mu()}, Sw.Fine(n, z)))))

def word.has(b: Bool, +y: U32, +x: U32, h: {Bool.pick(Mu(), b, Some{y}, None{}) == Some{x} : Mu()}) -> Gc.And(Yes(b), {y == x : U32}):
  match b:
    case True{}:
      ({==}, K.some.inj(U32, y, x, h))
    case False{}:
      K.none.some(U32, Gc.And(Yes(False{}), {y == x : U32}), x, h)

def word.in(+s: U32, +k: U32, +i: U32, +y: U32, +x: U32, +l: Sw.Less(s, k), h: Gc.And(Yes(U32.is_lt(i, 1073741824) && U32.is_lt(i, s)), {y == x : U32})) -> {Bool.pick(Mu(), U32.is_lt(i, 1073741824) && U32.is_lt(i, k), Some{y}, None{}) == Some{x} : Mu()}:
  (+a, e) = h
  +a1 = K.and.l(U32.is_lt(i, 1073741824), U32.is_lt(i, s), a)
  +a2 = K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, s), a)
  %Equal.sym(Bool, U32.is_lt(i, 1073741824) && U32.is_lt(i, k), True{}, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, k), a1, Lh.lt.of.nat(i, k, K.lt.le.lt(U32.to_nat(i), U32.to_nat(s), U32.to_nat(k), Q.lt.nat(i, s, a2), l)))) : {Bool.pick(Mu(), _, Some{y}, None{}) == Some{x} : Mu()}
  Equal.cong(U32, Mu(), a => Some{a}, y, x, e)

def word.at(+s: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>, +k: U32, +vs: Tr.Tree<Word(32n)>, +ds: Tr.Tree<Mm.Cell>, +i: U32, +x: U32, +l: Sw.Less(s, k), +e: {Some{vs} == Some{ws} : Sa.Ws()}, h: {Me.Read.of(Mm.Buffer{s, ws, cs}, i) == Some{x} : Mu()}) -> {Me.Read.of(Mm.Buffer{k, vs, ds}, i) == Some{x} : Mu()}:
  %Equal.sym(Tr.Tree<Word(32n)>, vs, ws, K.some.inj(Tr.Tree<Word(32n)>, vs, ws, e)) : {Me.Read.of(Mm.Buffer{k, _, ds}, i) == Some{x} : Mu()}
  word.in(s, k, i, U32{Mm.Buffer.word(Mm.Buffer{s, ws, cs}, i)}, x, l, word.has(Me.Has(Mm.Buffer{s, ws, cs}, i), U32{Mm.Buffer.word(Mm.Buffer{s, ws, cs}, i)}, x, h))

def Got(m: MB(), +i: U32) -> Mu():
  Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i))

def memory.of(m: MB(), z: MB(), +n: U32, +k: U32, +i: U32, +x: U32, +l: Sw.Less(n, k), +em: {W.Size.of(m) == Some{n} : Mu()}, +ez: {W.Size.of(z) == Some{k} : Mu()}, +e: {Sa.Words.of(z) == Sa.Words.of(m) : Sa.Ws()}, h: {Got(m, i) == Some{x} : Mu()}) -> {Got(z, i) == Some{x} : Mu()}:
  match m z em ez e h:
    case None{} +z0 _ _ _ h0:
      K.none.some(U32, {Got(z0, i) == Some{x} : Mu()}, x, h0)
    case Some{_} None{} _ ez0 _ _:
      K.none.some(U32, {Got(None{}, i) == Some{x} : Mu()}, k, ez0)
    case Some{Mm.Buffer{+s, +ws, +cs}} Some{Mm.Buffer{+t, +vs, +ds}} em0 ez0 +e0 h0:
      word.at(s, ws, cs, t, vs, ds, i, x, (%Equal.sym(U32, s, n, K.some.inj(U32, s, n, em0)) : Sw.Less(_, t); %Equal.sym(U32, t, k, K.some.inj(U32, t, k, ez0)) : Sw.Less(n, _); l), e0, h0)

def memory(+m: Mm.Buffers, +z: Mm.Buffers, +i: U32, +x: U32, g: Moves(m, z), h: {Me.Read(m, 1, i) == Some{x} : Mu()}) -> {Me.Read(z, 1, i) == Some{x} : Mu()}:
  (_, (e, (+n, (em, (+k, (ez, (l, _))))))) = g
  memory.of(Mm.Buffers.at(m, 1), Mm.Buffers.at(z, 1), n, k, i, x, l, em, ez, e, h)

def code(+m: Mm.Buffers, +z: Mm.Buffers, +i: U32, +x: U32, g: Moves(m, z), h: {Me.Read(m, 3, i) == Some{x} : Mu()}) -> {Me.Read(z, 3, i) == Some{x} : Mu()}:
  (e, _) = g
  %Equal.sym(MB(), Mm.Buffers.at(z, 3), Mm.Buffers.at(m, 3), e) : {Got(_, i) == Some{x} : Mu()}
  h

# Control: each word but for 34 and 35
# ------------------------------------

def word(+us: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +bg: Lo.Big(m), +i: U32, +x: U32, +n4: Off(U32.is_eq(i, 34)), +n5: Off(U32.is_eq(i, 35)), h: {Me.Read(m, 0, i) == Some{x} : Mu()}) -> {Me.Read(Su.Turn.sees(us, m, r, most), 0, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Su.Turn.sees(us, m, r, most), 0, i), Me.Read(m, 0, i), Some{x}, Fa.sees.word(us, m, r, most, i, bg, n4, n5), h)

def reads.in(+two: U32, +i: U32, h: Yes(My.Reads.in(two, i))) -> Yes(My.Reads(i)):
  K.and.l(My.Reads(i), My.Under(two, i), h)

def slot(+two: U32, +us: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +bg: Lo.Big(m), +y: U32, +l: U32, +h: U32, +i: Yes(My.Loads.in(two, O.Left(y, 1n))), t: O.Two(m, 0, O.Left(y, 1n), l, h)) -> O.Two(Su.Turn.sees(us, m, r, most), 0, O.Left(y, 1n), l, h):
  (a, b) = t
  +j = O.Left(y, 1n)
  +ia = reads.in(two, j, K.and.l(My.Reads.in(two, j), My.Reads.in(two, U32.add(j, 1)), i))
  +ib = reads.in(two, U32.add(j, 1), K.and.r(My.Reads.in(two, j), My.Reads.in(two, U32.add(j, 1)), i))
  (word(us, m, r, most, bg, j, l, reads.no(j, ia), even(U32.is_eq(j, 35), y, {==}), a), word(us, m, r, most, bg, U32.add(j, 1), h, reads.no(U32.add(j, 1), ib), after(U32.is_eq(U32.add(j, 1), 35), j, Ms.reads.pages(j, ia), {==}), b))

def codes(+m: Mm.Buffers, +z: Mm.Buffers, +i: U32, +l: U32, +h: U32, +g: Moves(m, z), t: O.Two(m, 3, i, l, h)) -> O.Two(z, 3, i, l, h):
  (a, b) = t
  (code(m, z, i, l, g, a), code(m, z, U32.add(i, 1), h, g, b))

def cells(+m: Mm.Buffers, +z: Mm.Buffers, +i: U32, +l: U32, +h: U32, +g: Moves(m, z), t: O.Two(m, 1, i, l, h)) -> O.Two(z, 1, i, l, h):
  (a, b) = t
  (memory(m, z, i, l, g, a), memory(m, z, U32.add(i, 1), h, g, b))

# An operand, and the instruction
# -------------------------------

def arg(o: O.Mode, +two: U32, +a: U32, +e: U32, +pc: U32, +fp: U32, +us: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +l: U32, +h: U32, +bg: Lo.Big(m), +g: Moves(m, Su.Turn.sees(us, m, r, most)), x: O.Arg(o, two, a, e, pc, fp, m, l, h)) -> O.Arg(o, two, a, e, pc, fp, Su.Turn.sees(us, m, r, most), l, h):
  match o x:
    case O.Mode.local{} x0:
      (+i, t) = x0
      (i, slot(two, us, m, r, most, bg, U32.add(a, fp), l, h, i, t))
    case O.Mode.const{} x0:
      codes(m, Su.Turn.sees(us, m, r, most), U32.add(pc, a), l, h, g, x0)
    case O.Mode.cell{+p} x0:
      (+i, (w, t)) = x0
      +j = O.Left(U32.add(fp, a), 1n)
      (i, (word(us, m, r, most, bg, j, p, reads.no(j, reads.in(two, j, i)), even(U32.is_eq(j, 35), U32.add(fp, a), {==}), w), cells(m, Su.Turn.sees(us, m, r, most), U32.add(O.Right(p, 2n), O.Left(e, 1n)), l, h, g, t)))
    case O.Mode.reg{} x0:
      (+i, t) = x0
      (i, slot(two, us, m, r, most, bg, U32.add(a, 0), l, h, i, t))

def ins(+two: U32, +zo: Ck.Rule, +us: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +bg: Lo.Big(m), +g: Moves(m, Su.Turn.sees(us, m, r, most)), h: Mt.Ins(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Mt.Ins(two, zo, Su.Turn.sees(us, m, r, most), pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, ((c0, (c1, (c2, c3))), (k, ((xa, xf), (ya, yf))))))))) = h
  +z = Su.Turn.sees(us, m, r, most)
  (c, (a, (b, (p, (q, ((code(m, z, pc, c, g, c0), (code(m, z, U32.add(pc, 1), a, g, c1), (code(m, z, U32.add(pc, 2), b, g, c2), code(m, z, U32.add(pc, 3), d, g, c3)))),
    (k, ((arg(p, two, a, e, pc, fp, us, m, r, most, xl, xh, bg, g, xa), xf), (arg(q, two, b, e, pc, fp, us, m, r, most, yl, yh, bg, g, ya), yf)))))))))

# The jump of a hop
def how(w: Isq.How, +n: Re.Nums, +two: U32, +zo: Ck.Rule, +us: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +pc: U32, +fp: U32, +bg: Lo.Big(m), +g: Moves(m, Su.Turn.sees(us, m, r, most)), h: Isq.How.ins(w, n, two, zo, m, pc, fp)) -> Isq.How.ins(w, n, two, zo, Su.Turn.sees(us, m, r, most), pc, fp):
  match w h:
    case Isq.How.jump{+f, _} h0:
      (+o, (+e, (+xl, (+xh, (+yl, (+yh, (k, i))))))) = h0
      (o, (e, (xl, (xh, (yl, (yh, (k, ins(two, zo, us, m, r, most, pc, fp, Ma.Op.number(Re.Op.here(n, o, f)), e, Re.Number(n, f), xl, xh, yl, yh, bg, g, i))))))))
    case Isq.How.goto{+f, _} h0:
      (+o, (+e, (+d, (+xl, (+xh, (+yl, (+yh, (k, (s, i))))))))) = h0
      (o, (e, (d, (xl, (xh, (yl, (yh, (k, (s, ins(two, zo, us, m, r, most, pc, fp, o, e, d, xl, xh, yl, yh, bg, g, i))))))))))

# What a turn sees has the code of the model, and its memory or more of it
# ------------------------------------------------------------------------

def Stay(+m: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(z, 3) == Mm.Buffers.at(m, 3) : MB()}, {Sa.Words.of(Mm.Buffers.at(z, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()})

def paged(+m: Mm.Buffers, b: Mm.Buffer, +p: U32, e: {Mm.Buffers.at(m, 1) == Some{b} : MB()}) -> Stay(m, Su.Paged(m, b, p)):
  match b e:
    case Mm.Buffer{+s, +ws, +cs} +e0:
      +d = {Mm.Buffer{U32.mul(p, 16384), ws, cs} : Mm.Buffer}
      +m1 = Mm.Buffers.with(m, 1, d)
      +m2 = Sv.Spirv.with_control(m1, 34, p)
      +m3 = Sv.Spirv.with_control(m2, 35, 0)
      (K.trans3(MB(), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Bh.other(m2, 35, 0, 3, {==}), Bh.other(m1, 34, p, 3, {==}), W.with.other(m, 1, d, 3, {==})),
        Equal.trans(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(m3, 1)), Some{ws}, Sa.Words.of(Mm.Buffers.at(m, 1)),
          Equal.cong(MB(), Sa.Ws(), a => Sa.Words.of(a), Mm.Buffers.at(m3, 1), Some{d}, K.trans3(MB(), Mm.Buffers.at(m3, 1), Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Some{d}, Bh.other(m2, 35, 0, 1, {==}), Bh.other(m1, 34, p, 1, {==}), W.with.same(m, 1, d))),
          Equal.sym(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(m, 1)), Some{ws}, Equal.cong(MB(), Sa.Ws(), a => Sa.Words.of(a), Mm.Buffers.at(m, 1), Some{Mm.Buffer{s, ws, cs}}, e0))))

def given.at(b: MB(), +m: Mm.Buffers, +g: Nat, +most: U32, e: {Mm.Buffers.at(m, 1) == b : MB()}) -> Stay(m, Su.Given.at(b, m, g, most)):
  match b e:
    case None{} _:
      ({==}, {==})
    case Some{+d} e0:
      paged(m, d, Sv.Spirv.grown(Some{g}, Sv.Spirv.pages(d), 0, Md.Cap(most)), e0)

def given.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32) -> Stay(m, Su.Given.if(ok, m, g, most)):
  match ok:
    case True{}:
      given.at(Mm.Buffers.at(m, 1), m, g, most, {==})
    case False{}:
      ({==}, {==})

def sees.if(ok: Bool, +m: Mm.Buffers, +g: Nat, +most: U32) -> Stay(m, Bool.pick(Mm.Buffers, ok, Su.Given(m, g, most), m)):
  match ok:
    case True{}:
      given.if(Bool.not(Nat.is_eq(g, 0n)), m, g, most)
    case False{}:
      ({==}, {==})

# the memory of m has n words, in whole pages
def moves(+us: List<&2, U32>, +m: Mm.Buffers, +r: Md.Rest, +most: U32, +n: U32, +cap: Yes(U32.is_lt(Md.Cap(most), 65536)), +e: {W.Size(m, 1) == Some{n} : Mu()}, h: Sw.Fine(n, m)) -> Moves(m, Su.Turn.sees(us, m, r, most)):
  +ok = Su.Looks(us, m) && Md.Gives(most)
  +g = Su.Gift(m, Su.Blind(us, m), r)
  (K.p2.fst({Mm.Buffers.at(Su.Turn.sees(us, m, r, most), 3) == Mm.Buffers.at(m, 3) : MB()}, {Sa.Words.of(Mm.Buffers.at(Su.Turn.sees(us, m, r, most), 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}, sees.if(ok, m, g, most)),
    (K.p2.snd({Mm.Buffers.at(Su.Turn.sees(us, m, r, most), 3) == Mm.Buffers.at(m, 3) : MB()}, {Sa.Words.of(Mm.Buffers.at(Su.Turn.sees(us, m, r, most), 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}, sees.if(ok, m, g, most)),
      (n, (e, Sw.sees.if(ok, n, m, g, most, cap, h)))))
