# roles: the reader of a block at any word
# =======================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../Pair/body.bend as B
import ./block_spec.bend as S
import ./block_items.bend as I
import ./read_good.bend as Gd
import ./read_state.bend as St
import ./read_code.bend as Rc
import ./read_step.bend as Sp
import ./read_tags.bend as Tg
import ./read_deep.bend as Dp
import ./read_big.bend as Bg

def two.q0(st: B.Stack(), +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 3 : U32}, mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 3n, 0n, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match st ok next mean:
    case Con{B.Item.val{+vb}, Con{B.Item.val{+va}, +s0}} +o1 n1 +m1: Dp.pair.q0(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, o1, n1, et, m1)
    case Nil{} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Nil{}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Nil{}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Nil{}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.hole{}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.hole{}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.call{+t1}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.call{t1}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.hole{}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.hole{}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.call{+t1}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.call{t1}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)

def two.q1(st: B.Stack(), +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 4 : U32}, mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 4n, 0n, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match st ok next mean:
    case Con{B.Item.val{+vb}, Con{B.Item.val{+va}, +s0}} +o1 n1 +m1: Dp.pair.q1(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, o1, n1, et, m1)
    case Nil{} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Nil{}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Nil{}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Nil{}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.hole{}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.hole{}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.call{+t1}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.call{t1}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.hole{}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.hole{}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.call{+t1}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.call{t1}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)

def two.q2(st: B.Stack(), +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 5 : U32}, mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 5n, 0n, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match st ok next mean:
    case Con{B.Item.val{+vb}, Con{B.Item.val{+va}, +s0}} +o1 n1 +m1: Dp.pair.q2(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, o1, n1, et, m1)
    case Nil{} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Nil{}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Nil{}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Nil{}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.hole{}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.hole{}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.call{+t1}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.call{t1}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.hole{}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.hole{}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.call{+t1}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.call{t1}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)

def two.list(st: B.Stack(), +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +et: {Sd.Byte.to_u32(b4) == 13 : U32}, mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 13n, 0n, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match st ok next mean:
    case Con{B.Item.val{+vb}, Con{B.Item.val{+va}, +s0}} +o1 n1 +m1: Dp.list(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, va, vb, s0, m, new, old, o1, n1, et, m1)
    case Nil{} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Nil{}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Nil{}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Nil{}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.hole{}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.hole{}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.val{+v1}, Con{B.Item.call{+t1}, +s1}} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.val{v1}, Con{B.Item.call{t1}, s1}}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.hole{}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.hole{}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case Con{B.Item.call{+t1}, +s1} _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(Con{B.Item.call{t1}, s1}), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)

def unknown(u: Bool, h: I.Cond(u, {False{} == True{} : Bool})) -> I.Cond(u, Empty):
  match u h:
    case True{} e: K.ff(Empty, e)
    case False{} _: Unit{}

def known.tag(u: Bool, +lo: U32, +hi: U32, +cs: B.Cells(), h: I.Cond(u, {S.Cells.are_known(Con{B.Cell{lo, hi}, cs}) == True{} : Bool})) -> I.Cond(u, {S.Tag.is_known(B.Word.tag(hi)) == True{} : Bool}):
  match u h:
    case True{} e: K.and.l(S.Tag.is_known(B.Word.tag(hi)), S.Cells.are_known(cs), e)
    case False{} _: Unit{}

def known.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old)) -> I.Cond(St.C.u(c), {S.Cells.are_known(Sp.Cs(Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}})) == True{} : Bool}):
  (_, (_, ((_, (_, (_, (_, (_, k))))), _))) = ok
  k

def means.of(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), ok: Sp.Ok(c, p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old)) -> Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), B.Word.tag(B.Bytes.word(b4, b5, b6, b7)), B.Word.count(B.Bytes.word(b4, b5, b6, b7)), B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest))):
  (_, (_, (_, m1))) = ok
  m1

def by.tag(tag: Nat, n: Nat, +c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p), +kn: I.Cond(St.C.u(c), {S.Tag.is_known(tag) == True{} : Bool}), et: {Sd.Byte.to_u32(b4) == U32.from_nat(tag) : U32}, ec: {B.Word.count(B.Bytes.word(b4, b5, b6, b7)) == n : Nat}, mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), tag, n, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  match tag n kn et ec mean:
    case 0n 0n _ +et +ec +m1: Tg.lab(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 0n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 1n 0n _ +et +ec +m1: Tg.rfl(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 1n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 2n 0n _ +et +ec +m1: Tg.opq(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 2n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 3n 0n _ +et +ec +m1: two.q0(st, c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, m, new, old, ok, next, et, m1)
    case 3n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 4n 0n _ +et +ec +m1: two.q1(st, c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, m, new, old, ok, next, et, m1)
    case 4n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 5n 0n _ +et +ec +m1: two.q2(st, c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, m, new, old, ok, next, et, m1)
    case 5n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 6n 0n _ +et +ec +m1: Tg.ctor(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, (%Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)) : {U32.to_nat(_) == 0n : Nat}; ec), m1)
    case 6n 1n+(+k) _ +et +ec +m1: Bg.ctor(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, k, ok, next, et, (%Sp.bits(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n)) : {U32.to_nat(_) == 1n+k : Nat}; ec), m1)
    case 7n 0n _ +et +ec +m1: Tg.nat(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 7n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 8n 0n _ +et +ec +m1: Tg.u32(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 8n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 9n +k _ +et +ec +m1: Tg.word(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, k, Sp.of.nat(U32.shrn(B.Bytes.word(b4, b5, b6, b7), 8n), k, ec), m1)
    case 10n +k +kn1 +et _ _: Tg.no10(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, unknown(St.C.u(c), kn1))
    case 11n +k +kn1 +et _ _: Tg.no11(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, unknown(St.C.u(c), kn1))
    case 16n +k +kn1 +et _ _: Tg.no16(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, unknown(St.C.u(c), kn1))
    case 12n 0n _ +et +ec +m1: Tg.nil(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 12n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 13n 0n _ +et +ec +m1: two.list(st, c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, m, new, old, ok, next, et, m1)
    case 13n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 14n 0n _ +et +ec +m1: Tg.odd(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 14n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 15n +k _ _ _ +m1: Gd.not.bad(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), B.Word.read(St.C.bn(c), St.C.kids(c), 15n, k, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)), St.C.x(c), St.C.good(c), m1, Gd.offer.bad(B.Names.fn(St.C.bn(c), B.Bytes.word(b0, b1, b2, b3)), Sp.Cs(rest), B.Stack.take(k, st, True{}, Fl.Val.nil{}, Nil{})))
    case 17n 0n _ +et +ec +m1: Dp.child(c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, et, m1)
    case 17n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 18n 0n _ _ _ +m1: Gd.not.bad(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), B.Word.read(St.C.bn(c), St.C.kids(c), 18n, 0n, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)), St.C.x(c), St.C.good(c), m1, {==})
    case 18n 1n+(+k) _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)
    case 19n+(+t) +k _ _ _ +m1: Gd.none.no(Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), m1)

# FACT: from a word to the next
def word(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), next: Sp.Next(c, 1n+p)) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  by.tag(B.Word.tag(B.Bytes.word(b4, b5, b6, b7)), B.Word.count(B.Bytes.word(b4, b5, b6, b7)), c, p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok, next, known.tag(St.C.u(c), B.Bytes.word(b0, b1, b2, b3), B.Bytes.word(b4, b5, b6, b7), Sp.Cs(rest), known.of(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok)), Sp.tag.is(b0, b1, b2, b3, b4, b5, b6, b7, B.Word.tag(B.Bytes.word(b4, b5, b6, b7)), {==}), {==}, means.of(c, 2n+p, h, i, b0, b1, b2, b3, b4, b5, b6, b7, rest, j, st, m, new, old, ok))
