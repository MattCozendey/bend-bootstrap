import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/word.bend as W
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re

import ../../Machine/proofs/floats/group.bend as Gr
import ../../../../Shared/proofs/u32.bend as U3
import ./terms.bend as Te

# Decoding a linked instruction to Step.Ins
# =========================================
#
# Code.Modes.instr packs the operation (8 bits), the two operand modes (2 bits each) and the field
# index e (20 bits) into the first word of an instruction. Here we unpack them back into Step.Ins.

def Pack(o: U32, m: U32, l: U32, e: U32) -> U32:
  U32.or(U32.or(o, U32.shln(m, 8n)), U32.or(U32.shln(l, 10n), U32.shln(e, 12n)))

def Pack.jump() -> U32:
  Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0)


def Pack.number() -> U32:
  Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0)


def Cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(20n)) -> Word(32n):
  W.cat(8n, 24n, wo, W.cat(2n, 22n, wm, W.cat(2n, 20n, wl, we)))

def Cat4.of2(wm: Word(2n)) -> Word(32n):
  Cat4(Word.zero(8n), wm, Word.zero(2n), Word.zero(20n))


def Cat4.from2(o: U32, m: U32, l: U32, e: U32) -> Word(32n):
  Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(20n, U32.to_nat(e)))


def Cat4.from(o: Ma.Op, mv: U32, lv: U32, ee: U32) -> Word(32n):
  Cat4(N.from(8n, U32.to_nat(Ma.Op.number(o))), N.from(2n, U32.to_nat(mv)), N.from(2n, U32.to_nat(lv)), N.from(20n, U32.to_nat(ee)))


def Pad8(w: Word(8n)) -> Word(32n):
  W.cat.of5(w)

def Pad2(w: Word(2n)) -> Word(32n):
  W.cat(2n, 30n, w, Word.zero(30n))

def Pad20(w: Word(20n)) -> Word(32n):
  W.cat(20n, 12n, w, Word.zero(12n))

def shl12.pad20(w: Word(20n)) -> {U32.shln(U32{Pad20(w)}, 12n) == U32{Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), w)} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def or.cat4(+o1: Word(8n), +m1: Word(2n), +l1: Word(2n), +e1: Word(20n), +o2: Word(8n), +m2: Word(2n), +l2: Word(2n), +e2: Word(20n)) ->
  {Word.or(32n, Cat4(o1, m1, l1, e1), Cat4(o2, m2, l2, e2)) == Cat4(Word.or(8n, o1, o2), Word.or(2n, m1, m2), Word.or(2n, l1, l2), Word.or(20n, e1, e2)) : Word(32n)}:
  -t6 = Word.or(8n, o1, o2)
  -t5 = W.cat(2n, 20n, l1, e1)
  -t4 = W.cat(2n, 20n, l2, e2)
  -t3 = W.cat(2n, 22n, m2, t4)
  -t2 = W.cat(2n, 22n, m1, t5)
  -t1 = Cat4(t6, Word.or(2n, m1, m2), Word.or(2n, l1, l2), Word.or(20n, e1, e2))
  %Equal.sym(Word(32n), Word.or(32n, W.cat(8n, 24n, o1, t2), W.cat(8n, 24n, o2, t3)),
    W.cat(8n, 24n, t6, Word.or(24n, t2, t3)),
    W.or.cat(8n, 24n, o1, o2, t2, t3)) :
    {_ == t1 : Word(32n)}
  %Equal.sym(Word(24n), Word.or(24n, t2, t3),
    W.cat(2n, 22n, Word.or(2n, m1, m2), Word.or(22n, t5, t4)),
    W.or.cat(2n, 22n, m1, m2, t5, t4)) :
    {W.cat(8n, 24n, t6, _) == t1 : Word(32n)}
  %Equal.sym(Word(22n), Word.or(22n, t5, t4),
    W.cat(2n, 20n, Word.or(2n, l1, l2), Word.or(20n, e1, e2)),
    W.or.cat(2n, 20n, l1, l2, e1, e2)) :
    {W.cat(8n, 24n, t6, W.cat(2n, 22n, Word.or(2n, m1, m2), _)) == t1 : Word(32n)}
  {==}

def pack.cat4(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(20n)) ->
  {Pack(U32{Pad8(wo)}, U32{Pad2(wm)}, U32{Pad2(wl)}, U32{Pad20(we)}) == U32{Cat4(wo, wm, wl, we)} : U32}:
  -t13 = U32.or(U32{Pad8(wo)}, U32{Cat4.of2(wm)})
  -t12 = Word.or(32n, Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(20n)), Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), we))
  -t11 = Word.or(2n, Word.zero(2n), Word.zero(2n))
  -t10 = Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(20n))
  -t9 = U32.shln(U32{Pad20(we)}, 12n)
  -t8 = Word.or(2n, wm, Word.zero(2n))
  -t7 = Word.or(2n, Word.zero(2n), wm)
  -t6 = Word.or(2n, Word.zero(2n), wl)
  -t5 = Word.or(32n, Cat4(wo, Word.zero(2n), Word.zero(2n), Word.zero(20n)), Cat4.of2(wm))
  -t4 = Cat4(wo, wm, wl, we)
  -t3 = Word.or(20n, Word.zero(20n), we)
  -t2 = Cat4(Word.zero(8n), Word.zero(2n), wl, we)
  -t1 = Cat4(wo, wm, Word.zero(2n), Word.zero(20n))
  %Equal.sym(U32, U32.shln(U32{Pad2(wm)}, 8n), U32{Cat4.of2(wm)}, {\{WCon: _ => \{WCon: _ => \{WNil: {==}; \{}}; \{}}; \{}} : @w2: Word(2n) -> {U32.shln(U32{Pad2(w2)}, 8n) == U32{Cat4.of2(w2)} : U32}}(wm)) :
    {U32.or(U32.or(U32{Pad8(wo)}, _), U32.or(U32.shln(U32{Pad2(wl)}, 10n), t9)) == U32{t4} : U32}
  %Equal.sym(U32, U32.shln(U32{Pad2(wl)}, 10n), U32{t10}, {\{WCon: _ => \{WCon: _ => \{WNil: {==}; \{}}; \{}}; \{}} : @w3: Word(2n) -> {U32.shln(U32{Pad2(w3)}, 10n) == U32{Cat4(Word.zero(8n), Word.zero(2n), w3, Word.zero(20n))} : U32}}(wl)) :
    {U32.or(t13, U32.or(_, t9)) == U32{t4} : U32}
  %Equal.sym(U32, t9, U32{Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), we)}, shl12.pad20(we)) :
    {U32.or(t13, U32.or(U32{t10}, _)) == U32{t4} : U32}
  +e1 = {(%Equal.sym(Word(32n), t5,
      Cat4(Te.or.of3(wo), t7, t11, Word.or(20n, Word.zero(20n), Word.zero(20n))),
      or.cat4(wo, Word.zero(2n), Word.zero(2n), Word.zero(20n), Word.zero(8n), wm, Word.zero(2n), Word.zero(20n))) :
      {_ == t1 : Word(32n)};
    %Equal.sym(Word(8n), Te.or.of3(wo), wo, W.or.zero(8n, wo)) : {Cat4(_, t7, Word.zero(2n), Word.zero(20n)) == t1 : Word(32n)};
    %Equal.sym(Word(2n), t7, wm, W.zero.or(2n, wm)) : {Cat4(wo, _, Word.zero(2n), Word.zero(20n)) == t1 : Word(32n)};
    {==}) : {t5 == t1 : Word(32n)}}
  +e2 = {(%Equal.sym(Word(32n), t12,
      Cat4(Word.or(8n, Word.zero(8n), Word.zero(8n)), t11, Word.or(2n, wl, Word.zero(2n)), t3),
      or.cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(20n), Word.zero(8n), Word.zero(2n), Word.zero(2n), we)) :
      {_ == t2 : Word(32n)};
    %Equal.sym(Word(2n), Word.or(2n, wl, Word.zero(2n)), wl, W.or.zero(2n, wl)) : {Cat4(Word.zero(8n), Word.zero(2n), _, t3) == t2 : Word(32n)};
    %Equal.sym(Word(20n), t3, we, W.zero.or(20n, we)) : {Cat4(Word.zero(8n), Word.zero(2n), wl, _) == t2 : Word(32n)};
    {==}) : {t12 == t2 : Word(32n)}}
  %Equal.sym(Word(32n), t5, t1, e1) :
    {U32{Word.or(32n, _, t12)} == U32{t4} : U32}
  %Equal.sym(Word(32n), t12, t2, e2) :
    {U32{Word.or(32n, t1, _)} == U32{t4} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, t1, t2), t4,
    (%Equal.sym(Word(32n), Word.or(32n, t1, t2),
      Cat4(Te.or.of3(wo), t8, t6, t3),
      or.cat4(wo, wm, Word.zero(2n), Word.zero(20n), Word.zero(8n), Word.zero(2n), wl, we)) : {_ == t4 : Word(32n)};
     %Equal.sym(Word(8n), Te.or.of3(wo), wo, W.or.zero(8n, wo)) : {Cat4(_, t8, t6, t3) == t4 : Word(32n)};
     %Equal.sym(Word(2n), t8, wm, W.or.zero(2n, wm)) : {Cat4(wo, _, t6, t3) == t4 : Word(32n)};
     %Equal.sym(Word(2n), t6, wl, W.zero.or(2n, wl)) : {Cat4(wo, wm, _, t3) == t4 : Word(32n)};
     %Equal.sym(Word(20n), t3, we, W.zero.or(20n, we)) : {Cat4(wo, wm, wl, _) == t4 : Word(32n)};
     {==}))

# Unpacking the four slices from Cat4
# -----------------------------------

def cat4.op(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(20n)) ->
  {U32.and(U32{Cat4(wo, wm, wl, we)}, 255) == U32{Pad8(wo)} : U32}:
  -t2 = Word.zero(24n)
  +t1 = W.cat(2n, 22n, wm, W.cat(2n, 20n, wl, we))
  -t3 = Word.and(24n, t1, t2)
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Cat4(wo, wm, wl, we), W.cat(8n, 24n, W.ones(8n), t2)),
    Pad8(wo),
    (%Equal.sym(Word(32n), Word.and(32n, W.cat(8n, 24n, wo, t1), W.cat(8n, 24n, W.ones(8n), t2)),
      W.cat(8n, 24n, Word.and(8n, wo, W.ones(8n)), t3),
      W.and.cat(8n, 24n, wo, W.ones(8n), t1, t2)) : {_ == Pad8(wo) : Word(32n)};
     %Equal.sym(Word(8n), Word.and(8n, wo, W.ones(8n)), wo, W.and.ones(8n, wo)) : {W.cat(8n, 24n, _, t3) == Pad8(wo) : Word(32n)};
     %Equal.sym(Word(24n), t3, t2, W.and.zero(24n, t1)) : {W.cat(8n, 24n, wo, _) == Pad8(wo) : Word(32n)};
     {==}))

def shr8.cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(20n)) ->
  {O.Right(U32{Cat4(wo, wm, wl, we)}, 8n) == U32{W.cat(2n, 30n, wm, W.cat(2n, 28n, wl, W.cat(20n, 8n, we, Word.zero(8n))))} : U32}:
  match wo wm wl we:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr10.cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(20n)) ->
  {O.Right(U32{Cat4(wo, wm, wl, we)}, 10n) == U32{W.cat(2n, 30n, wl, W.cat(20n, 10n, we, Word.zero(10n)))} : U32}:
  match wo wm wl we:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr12.cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(20n)) ->
  {O.Right(U32{Cat4(wo, wm, wl, we)}, 12n) == U32{Pad20(we)} : U32}:
  match wo wm wl we:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def and3.cat2(+w: Word(2n), +hi: Word(30n)) -> {U32.and(U32{W.cat(2n, 30n, w, hi)}, 3) == U32{Pad2(w)} : U32}:
  -t2 = Word.and(30n, hi, Word.zero(30n))
  -t1 = Word.and(32n, W.cat(2n, 30n, w, hi), W.cat(2n, 30n, W.ones(2n), Word.zero(30n)))
  Equal.cong(Word(32n), U32, v => U32{v},
    t1,
    Pad2(w),
    (%Equal.sym(Word(32n), t1,
      W.cat(2n, 30n, Word.and(2n, w, W.ones(2n)), t2),
      W.and.cat(2n, 30n, w, W.ones(2n), hi, Word.zero(30n))) : {_ == Pad2(w) : Word(32n)};
     %Equal.sym(Word(2n), Word.and(2n, w, W.ones(2n)), w, W.and.ones(2n, w)) : {W.cat(2n, 30n, _, t2) == Pad2(w) : Word(32n)};
     %Equal.sym(Word(30n), t2, Word.zero(30n), W.and.zero(30n, hi)) : {W.cat(2n, 30n, w, _) == Pad2(w) : Word(32n)};
     {==}))

def cat4.x(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(20n)) ->
  {U32.and(O.Right(U32{Cat4(wo, wm, wl, we)}, 8n), 3) == U32{Pad2(wm)} : U32}:
  +t1 = W.cat(2n, 28n, wl, W.cat(20n, 8n, we, Word.zero(8n)))
  %Equal.sym(U32, O.Right(U32{Cat4(wo, wm, wl, we)}, 8n), U32{W.cat(2n, 30n, wm, t1)}, shr8.cat4(wo, wm, wl, we)) :
    {U32.and(_, 3) == U32{Pad2(wm)} : U32}
  and3.cat2(wm, t1)

def cat4.y(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(20n)) ->
  {U32.and(O.Right(U32{Cat4(wo, wm, wl, we)}, 10n), 3) == U32{Pad2(wl)} : U32}:
  %Equal.sym(U32, O.Right(U32{Cat4(wo, wm, wl, we)}, 10n), U32{W.cat(2n, 30n, wl, W.cat(20n, 10n, we, Word.zero(10n)))}, shr10.cat4(wo, wm, wl, we)) :
    {U32.and(_, 3) == U32{Pad2(wl)} : U32}
  and3.cat2(wl, W.cat(20n, 10n, we, Word.zero(10n)))

# Fitting U32 values into padded slices
# -------------------------------------

def u32.pad8(+x: U32, +h: K.Yes(N.fits(8n, U32.to_nat(x)))) ->
  {x == U32{Pad8(N.from(8n, U32.to_nat(x)))} : U32}:
  +t2 = N.from(8n, U32.to_nat(x))
  -t1 = N.from(32n, U32.to_nat(x))
  %U3.back(x) : {_ == U32{Pad8(t2)} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{t1}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad8(t2)} : U32}
  %W.pad.cat(8n, 24n, t2) : {U32{t1} == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, t2), t1, N.pad(U32.to_nat(x), 8n, 24n, h)) : {U32{t1} == U32{_} : U32}
  {==}

def u32.pad2(+x: U32, +h: K.Yes(N.fits(2n, U32.to_nat(x)))) ->
  {x == U32{Pad2(N.from(2n, U32.to_nat(x)))} : U32}:
  +t2 = N.from(2n, U32.to_nat(x))
  -t1 = N.from(32n, U32.to_nat(x))
  %U3.back(x) : {_ == U32{Pad2(t2)} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{t1}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad2(t2)} : U32}
  %W.pad.cat(2n, 30n, t2) : {U32{t1} == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(2n, 30n, t2), t1, N.pad(U32.to_nat(x), 2n, 30n, h)) : {U32{t1} == U32{_} : U32}
  {==}

def u32.pad20(+x: U32, +h: K.Yes(N.fits(20n, U32.to_nat(x)))) ->
  {x == U32{Pad20(N.from(20n, U32.to_nat(x)))} : U32}:
  -t2 = N.from(32n, U32.to_nat(x))
  +t1 = N.from(20n, U32.to_nat(x))
  %U3.back(x) : {_ == U32{Pad20(t1)} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{t2}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad20(t1)} : U32}
  %W.pad.cat(20n, 12n, t1) : {U32{t2} == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(20n, 12n, t1), t2, N.pad(U32.to_nat(x), 20n, 12n, h)) : {U32{t2} == U32{_} : U32}
  {==}

def pack.eq(+o: U32, +m: U32, +l: U32, +e: U32,
  +ho: K.Yes(N.fits(8n, U32.to_nat(o))),
  +hm: K.Yes(N.fits(2n, U32.to_nat(m))),
  +hl: K.Yes(N.fits(2n, U32.to_nat(l))),
  +he: K.Yes(N.fits(20n, U32.to_nat(e)))) ->
  {Pack(o, m, l, e) == U32{Cat4.from2(o, m, l, e)} : U32}:
  +t4 = N.from(2n, U32.to_nat(l))
  -t3 = Cat4.from2(o, m, l, e)
  +t2 = N.from(2n, U32.to_nat(m))
  +t1 = N.from(8n, U32.to_nat(o))
  %Equal.sym(U32, o, U32{Pad8(t1)}, u32.pad8(o, ho)) :
    {Pack(_, m, l, e) == U32{t3} : U32}
  %Equal.sym(U32, m, U32{Pad2(t2)}, u32.pad2(m, hm)) :
    {Pack(U32{Pad8(t1)}, _, l, e) == U32{t3} : U32}
  %Equal.sym(U32, l, U32{Pad2(t4)}, u32.pad2(l, hl)) :
    {Pack(U32{Pad8(t1)}, U32{Pad2(t2)}, _, e) == U32{t3} : U32}
  %Equal.sym(U32, e, U32{Pad20(N.from(20n, U32.to_nat(e)))}, u32.pad20(e, he)) :
    {Pack(U32{Pad8(t1)}, U32{Pad2(t2)}, U32{Pad2(t4)}, _) == U32{t3} : U32}
  pack.cat4(t1, t2, t4, N.from(20n, U32.to_nat(e)))

def op.fits(o: Ma.Op) -> K.Yes(N.fits(8n, U32.to_nat(Ma.Op.number(o)))):
  match o:
    case Ma.Op.eq{}:
      {==}
    case Ma.Op.lt{}:
      {==}
    case Ma.Op.kind{}:
      {==}
    case Ma.Op.high{}:
      {==}
    case Ma.Op.low{}:
      {==}
    case Ma.Op.near{}:
      {==}
    case Ma.Op.move{}:
      {==}
    case Ma.Op.add{}:
      {==}
    case Ma.Op.sub{}:
      {==}
    case Ma.Op.mul{}:
      {==}
    case Ma.Op.div{}:
      {==}
    case Ma.Op.mod{}:
      {==}
    case Ma.Op.and{}:
      {==}
    case Ma.Op.or{}:
      {==}
    case Ma.Op.xor{}:
      {==}
    case Ma.Op.shl{}:
      {==}
    case Ma.Op.shr{}:
      {==}
    case Ma.Op.ones{}:
      {==}
    case Ma.Op.zeros{}:
      {==}
    case Ma.Op.log{}:
      {==}
    case Ma.Op.nat_add{}:
      {==}
    case Ma.Op.nat_mul{}:
      {==}
    case Ma.Op.nat_sub{}:
      {==}
    case Ma.Op.tag{}:
      {==}
    case Ma.Op.half{}:
      {==}
    case Ma.Op.with_low{}:
      {==}
    case Ma.Op.slot{}:
      {==}
    case Ma.Op.plus{}:
      {==}
    case Ma.Op.minus{}:
      {==}
    case Ma.Op.span{}:
      {==}
    case Ma.Op.at{}:
      {==}
    case Ma.Op.words{}:
      {==}
    case Ma.Op.keep{}:
      {==}
    case Ma.Op.own{}:
      {==}
    case Ma.Op.cons{}:
      {==}
    case Ma.Op.snoc{}:
      {==}
    case Ma.Op.bool{}:
      {==}
    case Ma.Op.label{}:
      {==}
    case Ma.Op.build{}:
      {==}
    case Ma.Op.odd{}:
      {==}
    case Ma.Op.size{}:
      {==}
    case Ma.Op.load{}:
      {==}
    case Ma.Op.byte{}:
      {==}
    case Ma.Op.flat_get{}:
      {==}
    case Ma.Op.left{}:
      {==}
    case Ma.Op.right{}:
      {==}
    case Ma.Op.from{}:
      {==}
    case Ma.Op.count{}:
      {==}
    case Ma.Op.arr{}:
      {==}
    case Ma.Op.new{}:
      {==}
    case Ma.Op.move_two{}:
      {==}
    case Ma.Op.arg{}:
      {==}
    case Ma.Op.arg_two{}:
      {==}
    case Ma.Op.call_arg{}:
      {==}
    case Ma.Op.call_arg_two{}:
      {==}
    case Ma.Op.store{}:
      {==}
    case Ma.Op.put{}:
      {==}
    case Ma.Op.flat_set{}:
      {==}
    case Ma.Op.set{}:
      {==}
    case Ma.Op.cell{}:
      {==}
    case Ma.Op.cell_two{}:
      {==}
    case Ma.Op.go{}:
      {==}
    case Ma.Op.jump{}:
      {==}
    case Ma.Op.jump_one{}:
      {==}
    case Ma.Op.jump_two{}:
      {==}
    case Ma.Op.goto{}:
      {==}
    case Ma.Op.goto_one{}:
      {==}
    case Ma.Op.call{}:
      {==}
    case Ma.Op.call_one{}:
      {==}
    case Ma.Op.return{}:
      {==}
    case Ma.Op.host{}:
      {==}
    case Ma.Op.no{+p}:
      +t2 = Ma.Op.number(p)
      +wa = N.from(8n, U32.to_nat(128))
      +wb = N.from(8n, U32.to_nat(t2))
      -t1 = Pad8(Word.or(8n, wa, wb))
      +eo = {(%Equal.sym(U32, 128, U32{Pad8(wa)}, u32.pad8(128, {==})) : {U32.or(_, t2) == U32{t1} : U32}; %Equal.sym(U32, t2, U32{Pad8(wb)}, u32.pad8(t2, op.fits(p))) : {U32.or(U32{Pad8(wa)}, _) == U32{t1} : U32}; (%W.or.cat(8n, 24n, wa, wb, Word.zero(24n), Word.zero(24n)) : {U32{Word.or(32n, Pad8(wa), Pad8(wb))} == U32{_} : U32}; {==})) : {U32.or(128, t2) == U32{t1} : U32}}
      %Equal.sym(U32, U32.or(128, t2), U32{t1}, eo) : K.Yes(N.fits(8n, U32.to_nat(_)))
      %W.pad.cat(8n, 24n, Word.or(8n, wa, wb)) : K.Yes(N.fits(8n, N.to(32n, _)))
      %Equal.sym(Nat, N.to(32n, Sd.Word.pad(8n, 24n, Word.or(8n, wa, wb))), N.to(8n, Word.or(8n, wa, wb)), N.to.pad(8n, 24n, Word.or(8n, wa, wb))) : K.Yes(N.fits(8n, _))
      D.fits.to(8n, Word.or(8n, wa, wb))
    case Ma.Op.flo{f}:
      match f:
        case F32.Flo.add{}:
          {==}
        case F32.Flo.sub{}:
          {==}
        case F32.Flo.mul{}:
          {==}
        case F32.Flo.div{}:
          {==}
        case F32.Flo.sqrt{}:
          {==}
        case F32.Flo.floor{}:
          {==}
        case F32.Flo.ceil{}:
          {==}
        case F32.Flo.trunc{}:
          {==}
        case F32.Flo.convert{}:
          {==}

def mode.fits(o: O.Mode) -> K.Yes(N.fits(2n, U32.to_nat(O.Mode.number(o)))):
  match o:
    case O.Mode.local{}:
      {==}
    case O.Mode.const{}:
      {==}
    case O.Mode.cell{_}:
      {==}
    case O.Mode.reg{}:
      {==}

# Linked code buffer slice
# ------------------------

# the words ws are in buffer 3 (code) from pc on
def Code(ws: List<&2, U32>, +m: Mm.Buffers, +pc: U32) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      K.P2(F.At(m, 3, pc, w), Code(rest, m, U32.add(pc, 1)))

# Decoding Code.Modes.instr to Step.Ins
# -------------------------------------

def Mode.m(x: Cd.Mode) -> U32:
  match x:
    case Cd.Mode{mv, _, _, _}:
      mv

def Mode.a(x: Cd.Mode) -> U32:
  match x:
    case Cd.Mode{_, av, _, _}:
      av

def Mode.e(x: Cd.Mode) -> U32:
  match x:
    case Cd.Mode{_, _, iv, _}:
      iv

def or.of2(+x: Cd.Ref, +kc: U32, +pc: U32, y: Cd.Ref) -> U32:
  U32.or(Mode.e(Te.mode.of2(x, kc, pc)), Mode.e(Te.mode.size(y, kc, pc, x)))


def or.e(mx: Cd.Mode, my: Cd.Mode) -> U32:
  U32.or(Mode.e(mx), Mode.e(my))


def or.mode(g: Cd.Ref, at3: U32) -> U32:
  U32.or(0, Mode.e(Cd.Ref.mode(g, at3)))


def Link.words(ws: List<&2, Cd.Word32>, n: Re.Nums, r: List<&2, U32>) -> List<&2, U32>:
  match n:
    case Re.Nums{ps, ls}:
      Lk.Words.link(ws, ps, ls, r)

def add.two(+pc: U32) -> {U32.add(U32.add(pc, 1), 1) == U32.add(pc, 2) : U32}:
  Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, {==})

def add.three(+pc: U32) -> {U32.add(U32.add(U32.add(pc, 1), 1), 1) == U32.add(pc, 3) : U32}:
  Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{3}}, {==})

# LAW: the four words that Code.Modes.instr writes decode to Step.Ins
def instr(+m: Mm.Buffers, +pc: U32, +fp: U32, +o: Ma.Op, mx: Cd.Mode, my: Cd.Mode, +e0: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>,
  n: Re.Nums, +p: O.Mode, +q: O.Mode, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hm: {Mode.m(mx) == O.Mode.number(p) : U32},
  +hl: {Mode.m(my) == O.Mode.number(q) : U32},
  +he: K.Yes(N.fits(20n, U32.to_nat(U32.or(e0, or.e(mx, my))))),
  hc: Code(Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e0, d, r), n, Nil{}), m, pc),
  hx: O.Arg(p, Mode.a(mx), U32.or(e0, or.e(mx, my)), pc, fp, m, xl, xh),
  hy: O.Arg(q, Mode.a(my), U32.or(e0, or.e(mx, my)), pc, fp, m, yl, yh)) ->
  S.Ins(m, pc, fp, Ma.Op.number(o), U32.or(e0, or.e(mx, my)), Re.Number(n, d), xl, xh, yl, yh):
  match mx my n:
    case Cd.Mode{+mv, +av, +iv, _} Cd.Mode{+lv, +bv, +jv, _} Re.Nums{+ps, +ls}:
      (h0, hc1) = hc
      (h1, hc2) = hc1
      (h2, hc3) = hc2
      (h3, _) = hc3
      +t7 = N.from(2n, U32.to_nat(lv))
      +t6 = N.from(2n, U32.to_nat(mv))
      +t1 = Ma.Op.number(o)
      +t5 = N.from(8n, U32.to_nat(t1))
      +ee = U32.or(e0, U32.or(iv, jv))
      +t8 = Pack(t1, mv, lv, ee)
      +t4 = N.from(20n, U32.to_nat(ee))
      -t2 = Cat4.from(o, mv, lv, ee)
      +c = t8
      +dv = Lk.Word32.number(d, ps, ls)
      +ho = op.fits(o)
      +hfm = {(%Equal.sym(U32, mv, O.Mode.number(p), hm) : K.Yes(N.fits(2n, U32.to_nat(_))); mode.fits(p)) : K.Yes(N.fits(2n, U32.to_nat(mv)))}
      +hfl = {(%Equal.sym(U32, lv, O.Mode.number(q), hl) : K.Yes(N.fits(2n, U32.to_nat(_))); mode.fits(q)) : K.Yes(N.fits(2n, U32.to_nat(lv)))}
      +t3 = pack.eq(t1, mv, lv, ee, ho, hfm, hfl, he)
      (c, (av, (bv, (p, (q,
        ((h0, (h1, ((%add.two(pc) : F.At(m, 3, _, bv); h2), (%add.three(pc) : F.At(m, 3, _, dv); h3)))),
         (((%Equal.sym(U32, t8, U32{t2}, t3) : {U32.and(_, 255) == t1 : U32}; (%Equal.sym(U32, t1, U32{Pad8(t5)}, u32.pad8(t1, ho)) : {U32.and(U32{t2}, 255) == _ : U32}; cat4.op(t5, t6, t7, t4))),
           ((%Equal.sym(U32, t8, U32{t2}, t3) : {O.Right(_, 12n) == ee : U32}; (%Equal.sym(U32, ee, U32{Pad20(t4)}, u32.pad20(ee, he)) : {O.Right(U32{t2}, 12n) == _ : U32}; shr12.cat4(t5, t6, t7, t4))),
            (Equal.trans(U32, U32.and(O.Right(c, 8n), 3), mv, O.Mode.number(p), (%Equal.sym(U32, t8, U32{t2}, t3) : {U32.and(O.Right(_, 8n), 3) == mv : U32}; (%Equal.sym(U32, mv, U32{Pad2(t6)}, u32.pad2(mv, hfm)) : {U32.and(O.Right(U32{t2}, 8n), 3) == _ : U32}; cat4.x(t5, t6, t7, t4))), hm),
             (%hl : {U32.and(O.Right(c, 10n), 3) == _ : U32}; (%Equal.sym(U32, t8, U32{t2}, t3) : {U32.and(O.Right(_, 10n), 3) == lv : U32}; (%Equal.sym(U32, lv, U32{Pad2(t7)}, u32.pad2(lv, hfl)) : {U32.and(O.Right(U32{t2}, 10n), 3) == _ : U32}; cat4.y(t5, t6, t7, t4))))))),
          (hx, hy))))))))
