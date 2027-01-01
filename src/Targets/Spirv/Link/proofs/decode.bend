import Base
import ../../Model/impl.bend as Sv
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/floats/numbers.bend as Nu
import ./frames.bend as Fr
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/word.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re

import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nms

# Decoding a linked instruction to Step.Ins
# =========================================
#
# Code.Modes.instr packs the operation (8 bits), the two operand modes (2 bits each) and the field
# index e (20 bits) into the first word of an instruction. Here we unpack them back into Step.Ins.

def Pack(o: U32, m: U32, l: U32, e: U32) -> U32:
  U32.or(U32.or(o, U32.shln(m, 8n)), U32.or(U32.shln(l, 10n), U32.shln(e, 12n)))

def Cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(Nms.n20())) -> Word(Nms.n32()):
  W.cat(8n, Nms.n24(), wo, W.cat(2n, Nms.n22(), wm, W.cat(2n, Nms.n20(), wl, we)))

def Pad8(w: Word(8n)) -> Word(Nms.n32()):
  W.cat(8n, Nms.n24(), w, Word.zero(Nms.n24()))

def Pad2(w: Word(2n)) -> Word(Nms.n32()):
  W.cat(2n, Nms.n30(), w, Word.zero(Nms.n30()))

def Pad20(w: Word(Nms.n20())) -> Word(Nms.n32()):
  W.cat(Nms.n20(), 12n, w, Word.zero(12n))

# Packing four slices into 32 bits
# --------------------------------

def shl8.pad2(w: Word(2n)) -> {U32.shln(U32{Pad2(w)}, 8n) == U32{Cat4(Word.zero(8n), w, Word.zero(2n), Word.zero(Nms.n20()))} : U32}:
  match w:
    case WCon{+b0, WCon{+b1, WNil{}}}:
      {==}

def shl10.pad2(w: Word(2n)) -> {U32.shln(U32{Pad2(w)}, 10n) == U32{Cat4(Word.zero(8n), Word.zero(2n), w, Word.zero(Nms.n20()))} : U32}:
  match w:
    case WCon{+b0, WCon{+b1, WNil{}}}:
      {==}

def shl12.pad20(w: Word(Nms.n20())) -> {U32.shln(U32{Pad20(w)}, 12n) == U32{Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), w)} : U32}:
  match w:
    case WCon{+e0, WCon{+e1, WCon{+e2, WCon{+e3, WCon{+e4, WCon{+e5, WCon{+e6, WCon{+e7, WCon{+e8, WCon{+e9, WCon{+e10, WCon{+e11, WCon{+e12, WCon{+e13, WCon{+e14, WCon{+e15, WCon{+e16, WCon{+e17, WCon{+e18, WCon{+e19, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def or.cat4(+o1: Word(8n), +m1: Word(2n), +l1: Word(2n), +e1: Word(Nms.n20()), +o2: Word(8n), +m2: Word(2n), +l2: Word(2n), +e2: Word(Nms.n20())) ->
  {Word.or(Nms.n32(), Cat4(o1, m1, l1, e1), Cat4(o2, m2, l2, e2)) == Cat4(Word.or(8n, o1, o2), Word.or(2n, m1, m2), Word.or(2n, l1, l2), Word.or(Nms.n20(), e1, e2)) : Word(Nms.n32())}:
  %Equal.sym(Word(Nms.n32()), Word.or(Nms.n32(), W.cat(8n, Nms.n24(), o1, W.cat(2n, Nms.n22(), m1, W.cat(2n, Nms.n20(), l1, e1))), W.cat(8n, Nms.n24(), o2, W.cat(2n, Nms.n22(), m2, W.cat(2n, Nms.n20(), l2, e2)))),
    W.cat(8n, Nms.n24(), Word.or(8n, o1, o2), Word.or(Nms.n24(), W.cat(2n, Nms.n22(), m1, W.cat(2n, Nms.n20(), l1, e1)), W.cat(2n, Nms.n22(), m2, W.cat(2n, Nms.n20(), l2, e2)))),
    W.or.cat(8n, Nms.n24(), o1, o2, W.cat(2n, Nms.n22(), m1, W.cat(2n, Nms.n20(), l1, e1)), W.cat(2n, Nms.n22(), m2, W.cat(2n, Nms.n20(), l2, e2)))) :
    {_ == Cat4(Word.or(8n, o1, o2), Word.or(2n, m1, m2), Word.or(2n, l1, l2), Word.or(Nms.n20(), e1, e2)) : Word(Nms.n32())}
  %Equal.sym(Word(Nms.n24()), Word.or(Nms.n24(), W.cat(2n, Nms.n22(), m1, W.cat(2n, Nms.n20(), l1, e1)), W.cat(2n, Nms.n22(), m2, W.cat(2n, Nms.n20(), l2, e2))),
    W.cat(2n, Nms.n22(), Word.or(2n, m1, m2), Word.or(Nms.n22(), W.cat(2n, Nms.n20(), l1, e1), W.cat(2n, Nms.n20(), l2, e2))),
    W.or.cat(2n, Nms.n22(), m1, m2, W.cat(2n, Nms.n20(), l1, e1), W.cat(2n, Nms.n20(), l2, e2))) :
    {W.cat(8n, Nms.n24(), Word.or(8n, o1, o2), _) == Cat4(Word.or(8n, o1, o2), Word.or(2n, m1, m2), Word.or(2n, l1, l2), Word.or(Nms.n20(), e1, e2)) : Word(Nms.n32())}
  %Equal.sym(Word(Nms.n22()), Word.or(Nms.n22(), W.cat(2n, Nms.n20(), l1, e1), W.cat(2n, Nms.n20(), l2, e2)),
    W.cat(2n, Nms.n20(), Word.or(2n, l1, l2), Word.or(Nms.n20(), e1, e2)),
    W.or.cat(2n, Nms.n20(), l1, l2, e1, e2)) :
    {W.cat(8n, Nms.n24(), Word.or(8n, o1, o2), W.cat(2n, Nms.n22(), Word.or(2n, m1, m2), _)) == Cat4(Word.or(8n, o1, o2), Word.or(2n, m1, m2), Word.or(2n, l1, l2), Word.or(Nms.n20(), e1, e2)) : Word(Nms.n32())}
  {==}

def pack.cat4(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(Nms.n20())) ->
  {Pack(U32{Pad8(wo)}, U32{Pad2(wm)}, U32{Pad2(wl)}, U32{Pad20(we)}) == U32{Cat4(wo, wm, wl, we)} : U32}:
  %Equal.sym(U32, U32.shln(U32{Pad2(wm)}, 8n), U32{Cat4(Word.zero(8n), wm, Word.zero(2n), Word.zero(Nms.n20()))}, shl8.pad2(wm)) :
    {U32.or(U32.or(U32{Pad8(wo)}, _), U32.or(U32.shln(U32{Pad2(wl)}, 10n), U32.shln(U32{Pad20(we)}, 12n))) == U32{Cat4(wo, wm, wl, we)} : U32}
  %Equal.sym(U32, U32.shln(U32{Pad2(wl)}, 10n), U32{Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(Nms.n20()))}, shl10.pad2(wl)) :
    {U32.or(U32.or(U32{Pad8(wo)}, U32{Cat4(Word.zero(8n), wm, Word.zero(2n), Word.zero(Nms.n20()))}), U32.or(_, U32.shln(U32{Pad20(we)}, 12n))) == U32{Cat4(wo, wm, wl, we)} : U32}
  %Equal.sym(U32, U32.shln(U32{Pad20(we)}, 12n), U32{Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), we)}, shl12.pad20(we)) :
    {U32.or(U32.or(U32{Pad8(wo)}, U32{Cat4(Word.zero(8n), wm, Word.zero(2n), Word.zero(Nms.n20()))}), U32.or(U32{Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(Nms.n20()))}, _)) == U32{Cat4(wo, wm, wl, we)} : U32}
  +e1 = {(%Equal.sym(Word(Nms.n32()), Word.or(Nms.n32(), Cat4(wo, Word.zero(2n), Word.zero(2n), Word.zero(Nms.n20())), Cat4(Word.zero(8n), wm, Word.zero(2n), Word.zero(Nms.n20()))),
      Cat4(Word.or(8n, wo, Word.zero(8n)), Word.or(2n, Word.zero(2n), wm), Word.or(2n, Word.zero(2n), Word.zero(2n)), Word.or(Nms.n20(), Word.zero(Nms.n20()), Word.zero(Nms.n20()))),
      or.cat4(wo, Word.zero(2n), Word.zero(2n), Word.zero(Nms.n20()), Word.zero(8n), wm, Word.zero(2n), Word.zero(Nms.n20()))) :
      {_ == Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())) : Word(Nms.n32())};
    %Equal.sym(Word(8n), Word.or(8n, wo, Word.zero(8n)), wo, W.or.zero(8n, wo)) : {Cat4(_, Word.or(2n, Word.zero(2n), wm), Word.zero(2n), Word.zero(Nms.n20())) == Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())) : Word(Nms.n32())};
    %Equal.sym(Word(2n), Word.or(2n, Word.zero(2n), wm), wm, W.zero.or(2n, wm)) : {Cat4(wo, _, Word.zero(2n), Word.zero(Nms.n20())) == Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())) : Word(Nms.n32())};
    {==}) : {Word.or(Nms.n32(), Cat4(wo, Word.zero(2n), Word.zero(2n), Word.zero(Nms.n20())), Cat4(Word.zero(8n), wm, Word.zero(2n), Word.zero(Nms.n20()))) == Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())) : Word(Nms.n32())}}
  +e2 = {(%Equal.sym(Word(Nms.n32()), Word.or(Nms.n32(), Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(Nms.n20())), Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), we)),
      Cat4(Word.or(8n, Word.zero(8n), Word.zero(8n)), Word.or(2n, Word.zero(2n), Word.zero(2n)), Word.or(2n, wl, Word.zero(2n)), Word.or(Nms.n20(), Word.zero(Nms.n20()), we)),
      or.cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(Nms.n20()), Word.zero(8n), Word.zero(2n), Word.zero(2n), we)) :
      {_ == Cat4(Word.zero(8n), Word.zero(2n), wl, we) : Word(Nms.n32())};
    %Equal.sym(Word(2n), Word.or(2n, wl, Word.zero(2n)), wl, W.or.zero(2n, wl)) : {Cat4(Word.zero(8n), Word.zero(2n), _, Word.or(Nms.n20(), Word.zero(Nms.n20()), we)) == Cat4(Word.zero(8n), Word.zero(2n), wl, we) : Word(Nms.n32())};
    %Equal.sym(Word(Nms.n20()), Word.or(Nms.n20(), Word.zero(Nms.n20()), we), we, W.zero.or(Nms.n20(), we)) : {Cat4(Word.zero(8n), Word.zero(2n), wl, _) == Cat4(Word.zero(8n), Word.zero(2n), wl, we) : Word(Nms.n32())};
    {==}) : {Word.or(Nms.n32(), Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(Nms.n20())), Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), we)) == Cat4(Word.zero(8n), Word.zero(2n), wl, we) : Word(Nms.n32())}}
  %Equal.sym(Word(Nms.n32()), Word.or(Nms.n32(), Cat4(wo, Word.zero(2n), Word.zero(2n), Word.zero(Nms.n20())), Cat4(Word.zero(8n), wm, Word.zero(2n), Word.zero(Nms.n20()))), Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())), e1) :
    {U32{Word.or(Nms.n32(), _, Word.or(Nms.n32(), Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(Nms.n20())), Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), we)))} == U32{Cat4(wo, wm, wl, we)} : U32}
  %Equal.sym(Word(Nms.n32()), Word.or(Nms.n32(), Cat4(Word.zero(8n), Word.zero(2n), wl, Word.zero(Nms.n20())), Cat4(Word.zero(8n), Word.zero(2n), Word.zero(2n), we)), Cat4(Word.zero(8n), Word.zero(2n), wl, we), e2) :
    {U32{Word.or(Nms.n32(), Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())), _)} == U32{Cat4(wo, wm, wl, we)} : U32}
  Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.or(Nms.n32(), Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())), Cat4(Word.zero(8n), Word.zero(2n), wl, we)), Cat4(wo, wm, wl, we),
    (%Equal.sym(Word(Nms.n32()), Word.or(Nms.n32(), Cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20())), Cat4(Word.zero(8n), Word.zero(2n), wl, we)),
      Cat4(Word.or(8n, wo, Word.zero(8n)), Word.or(2n, wm, Word.zero(2n)), Word.or(2n, Word.zero(2n), wl), Word.or(Nms.n20(), Word.zero(Nms.n20()), we)),
      or.cat4(wo, wm, Word.zero(2n), Word.zero(Nms.n20()), Word.zero(8n), Word.zero(2n), wl, we)) : {_ == Cat4(wo, wm, wl, we) : Word(Nms.n32())};
     %Equal.sym(Word(8n), Word.or(8n, wo, Word.zero(8n)), wo, W.or.zero(8n, wo)) : {Cat4(_, Word.or(2n, wm, Word.zero(2n)), Word.or(2n, Word.zero(2n), wl), Word.or(Nms.n20(), Word.zero(Nms.n20()), we)) == Cat4(wo, wm, wl, we) : Word(Nms.n32())};
     %Equal.sym(Word(2n), Word.or(2n, wm, Word.zero(2n)), wm, W.or.zero(2n, wm)) : {Cat4(wo, _, Word.or(2n, Word.zero(2n), wl), Word.or(Nms.n20(), Word.zero(Nms.n20()), we)) == Cat4(wo, wm, wl, we) : Word(Nms.n32())};
     %Equal.sym(Word(2n), Word.or(2n, Word.zero(2n), wl), wl, W.zero.or(2n, wl)) : {Cat4(wo, wm, _, Word.or(Nms.n20(), Word.zero(Nms.n20()), we)) == Cat4(wo, wm, wl, we) : Word(Nms.n32())};
     %Equal.sym(Word(Nms.n20()), Word.or(Nms.n20(), Word.zero(Nms.n20()), we), we, W.zero.or(Nms.n20(), we)) : {Cat4(wo, wm, wl, _) == Cat4(wo, wm, wl, we) : Word(Nms.n32())};
     {==}))

# Unpacking the four slices from Cat4
# -----------------------------------

def cat4.op(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(Nms.n20())) ->
  {U32.and(U32{Cat4(wo, wm, wl, we)}, 255) == U32{Pad8(wo)} : U32}:
  Equal.cong(Word(Nms.n32()), U32, v => U32{v},
    Word.and(Nms.n32(), Cat4(wo, wm, wl, we), W.cat(8n, Nms.n24(), W.ones(8n), Word.zero(Nms.n24()))),
    Pad8(wo),
    (%Equal.sym(Word(Nms.n32()), Word.and(Nms.n32(), W.cat(8n, Nms.n24(), wo, W.cat(2n, Nms.n22(), wm, W.cat(2n, Nms.n20(), wl, we))), W.cat(8n, Nms.n24(), W.ones(8n), Word.zero(Nms.n24()))),
      W.cat(8n, Nms.n24(), Word.and(8n, wo, W.ones(8n)), Word.and(Nms.n24(), W.cat(2n, Nms.n22(), wm, W.cat(2n, Nms.n20(), wl, we)), Word.zero(Nms.n24()))),
      W.and.cat(8n, Nms.n24(), wo, W.ones(8n), W.cat(2n, Nms.n22(), wm, W.cat(2n, Nms.n20(), wl, we)), Word.zero(Nms.n24()))) : {_ == Pad8(wo) : Word(Nms.n32())};
     %Equal.sym(Word(8n), Word.and(8n, wo, W.ones(8n)), wo, W.and.ones(8n, wo)) : {W.cat(8n, Nms.n24(), _, Word.and(Nms.n24(), W.cat(2n, Nms.n22(), wm, W.cat(2n, Nms.n20(), wl, we)), Word.zero(Nms.n24()))) == Pad8(wo) : Word(Nms.n32())};
     %Equal.sym(Word(Nms.n24()), Word.and(Nms.n24(), W.cat(2n, Nms.n22(), wm, W.cat(2n, Nms.n20(), wl, we)), Word.zero(Nms.n24())), Word.zero(Nms.n24()), W.and.zero(Nms.n24(), W.cat(2n, Nms.n22(), wm, W.cat(2n, Nms.n20(), wl, we)))) : {W.cat(8n, Nms.n24(), wo, _) == Pad8(wo) : Word(Nms.n32())};
     {==}))

def shr8.cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(Nms.n20())) ->
  {O.Right(U32{Cat4(wo, wm, wl, we)}, 8n) == U32{W.cat(2n, Nms.n30(), wm, W.cat(2n, Nms.n28(), wl, W.cat(Nms.n20(), 8n, we, Word.zero(8n))))} : U32}:
  match wo wm wl we:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr10.cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(Nms.n20())) ->
  {O.Right(U32{Cat4(wo, wm, wl, we)}, 10n) == U32{W.cat(2n, Nms.n30(), wl, W.cat(Nms.n20(), 10n, we, Word.zero(10n)))} : U32}:
  match wo wm wl we:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr12.cat4(wo: Word(8n), wm: Word(2n), wl: Word(2n), we: Word(Nms.n20())) ->
  {O.Right(U32{Cat4(wo, wm, wl, we)}, 12n) == U32{Pad20(we)} : U32}:
  match wo wm wl we:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}:
      {==}

def and3.cat2(+w: Word(2n), +hi: Word(Nms.n30())) -> {U32.and(U32{W.cat(2n, Nms.n30(), w, hi)}, 3) == U32{Pad2(w)} : U32}:
  Equal.cong(Word(Nms.n32()), U32, v => U32{v},
    Word.and(Nms.n32(), W.cat(2n, Nms.n30(), w, hi), W.cat(2n, Nms.n30(), W.ones(2n), Word.zero(Nms.n30()))),
    Pad2(w),
    (%Equal.sym(Word(Nms.n32()), Word.and(Nms.n32(), W.cat(2n, Nms.n30(), w, hi), W.cat(2n, Nms.n30(), W.ones(2n), Word.zero(Nms.n30()))),
      W.cat(2n, Nms.n30(), Word.and(2n, w, W.ones(2n)), Word.and(Nms.n30(), hi, Word.zero(Nms.n30()))),
      W.and.cat(2n, Nms.n30(), w, W.ones(2n), hi, Word.zero(Nms.n30()))) : {_ == Pad2(w) : Word(Nms.n32())};
     %Equal.sym(Word(2n), Word.and(2n, w, W.ones(2n)), w, W.and.ones(2n, w)) : {W.cat(2n, Nms.n30(), _, Word.and(Nms.n30(), hi, Word.zero(Nms.n30()))) == Pad2(w) : Word(Nms.n32())};
     %Equal.sym(Word(Nms.n30()), Word.and(Nms.n30(), hi, Word.zero(Nms.n30())), Word.zero(Nms.n30()), W.and.zero(Nms.n30(), hi)) : {W.cat(2n, Nms.n30(), w, _) == Pad2(w) : Word(Nms.n32())};
     {==}))

def cat4.x(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(Nms.n20())) ->
  {U32.and(O.Right(U32{Cat4(wo, wm, wl, we)}, 8n), 3) == U32{Pad2(wm)} : U32}:
  %Equal.sym(U32, O.Right(U32{Cat4(wo, wm, wl, we)}, 8n), U32{W.cat(2n, Nms.n30(), wm, W.cat(2n, Nms.n28(), wl, W.cat(Nms.n20(), 8n, we, Word.zero(8n))))}, shr8.cat4(wo, wm, wl, we)) :
    {U32.and(_, 3) == U32{Pad2(wm)} : U32}
  and3.cat2(wm, W.cat(2n, Nms.n28(), wl, W.cat(Nms.n20(), 8n, we, Word.zero(8n))))

def cat4.y(+wo: Word(8n), +wm: Word(2n), +wl: Word(2n), +we: Word(Nms.n20())) ->
  {U32.and(O.Right(U32{Cat4(wo, wm, wl, we)}, 10n), 3) == U32{Pad2(wl)} : U32}:
  %Equal.sym(U32, O.Right(U32{Cat4(wo, wm, wl, we)}, 10n), U32{W.cat(2n, Nms.n30(), wl, W.cat(Nms.n20(), 10n, we, Word.zero(10n)))}, shr10.cat4(wo, wm, wl, we)) :
    {U32.and(_, 3) == U32{Pad2(wl)} : U32}
  and3.cat2(wl, W.cat(Nms.n20(), 10n, we, Word.zero(10n)))

# Fitting U32 values into padded slices
# -------------------------------------

def u32.pad8(+x: U32, +h: {N.fits(8n, U32.to_nat(x)) == True{} : Bool}) ->
  {x == U32{Pad8(N.from(8n, U32.to_nat(x)))} : U32}:
  %Na.from.to(x) : {_ == U32{Pad8(N.from(8n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(Nms.n32(), U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad8(N.from(8n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(Nms.n32()), U32, v => U32{v}, N.from(Nms.n32(), U32.to_nat(x)), Pad8(N.from(8n, U32.to_nat(x))),
    Equal.trans(Word(Nms.n32()), N.from(Nms.n32(), U32.to_nat(x)), Sd.Word.pad(8n, Nms.n24(), N.from(8n, U32.to_nat(x))), Pad8(N.from(8n, U32.to_nat(x))),
      Equal.sym(Word(Nms.n32()), Sd.Word.pad(8n, Nms.n24(), N.from(8n, U32.to_nat(x))), N.from(Nms.n32(), U32.to_nat(x)), N.pad(U32.to_nat(x), 8n, Nms.n24(), h)),
      W.pad.cat(8n, Nms.n24(), N.from(8n, U32.to_nat(x)))))

def u32.pad2(+x: U32, +h: {N.fits(2n, U32.to_nat(x)) == True{} : Bool}) ->
  {x == U32{Pad2(N.from(2n, U32.to_nat(x)))} : U32}:
  %Na.from.to(x) : {_ == U32{Pad2(N.from(2n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(Nms.n32(), U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad2(N.from(2n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(Nms.n32()), U32, v => U32{v}, N.from(Nms.n32(), U32.to_nat(x)), Pad2(N.from(2n, U32.to_nat(x))),
    Equal.trans(Word(Nms.n32()), N.from(Nms.n32(), U32.to_nat(x)), Sd.Word.pad(2n, Nms.n30(), N.from(2n, U32.to_nat(x))), Pad2(N.from(2n, U32.to_nat(x))),
      Equal.sym(Word(Nms.n32()), Sd.Word.pad(2n, Nms.n30(), N.from(2n, U32.to_nat(x))), N.from(Nms.n32(), U32.to_nat(x)), N.pad(U32.to_nat(x), 2n, Nms.n30(), h)),
      W.pad.cat(2n, Nms.n30(), N.from(2n, U32.to_nat(x)))))

def u32.pad20(+x: U32, +h: {N.fits(Nms.n20(), U32.to_nat(x)) == True{} : Bool}) ->
  {x == U32{Pad20(N.from(Nms.n20(), U32.to_nat(x)))} : U32}:
  %Na.from.to(x) : {_ == U32{Pad20(N.from(Nms.n20(), U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(Nms.n32(), U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad20(N.from(Nms.n20(), U32.to_nat(x)))} : U32}
  Equal.cong(Word(Nms.n32()), U32, v => U32{v}, N.from(Nms.n32(), U32.to_nat(x)), Pad20(N.from(Nms.n20(), U32.to_nat(x))),
    Equal.trans(Word(Nms.n32()), N.from(Nms.n32(), U32.to_nat(x)), Sd.Word.pad(Nms.n20(), 12n, N.from(Nms.n20(), U32.to_nat(x))), Pad20(N.from(Nms.n20(), U32.to_nat(x))),
      Equal.sym(Word(Nms.n32()), Sd.Word.pad(Nms.n20(), 12n, N.from(Nms.n20(), U32.to_nat(x))), N.from(Nms.n32(), U32.to_nat(x)), N.pad(U32.to_nat(x), Nms.n20(), 12n, h)),
      W.pad.cat(Nms.n20(), 12n, N.from(Nms.n20(), U32.to_nat(x)))))

def pack.eq(+o: U32, +m: U32, +l: U32, +e: U32,
  +ho: {N.fits(8n, U32.to_nat(o)) == True{} : Bool},
  +hm: {N.fits(2n, U32.to_nat(m)) == True{} : Bool},
  +hl: {N.fits(2n, U32.to_nat(l)) == True{} : Bool},
  +he: {N.fits(Nms.n20(), U32.to_nat(e)) == True{} : Bool}) ->
  {Pack(o, m, l, e) == U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))} : U32}:
  %Equal.sym(U32, o, U32{Pad8(N.from(8n, U32.to_nat(o)))}, u32.pad8(o, ho)) :
    {Pack(_, m, l, e) == U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))} : U32}
  %Equal.sym(U32, m, U32{Pad2(N.from(2n, U32.to_nat(m)))}, u32.pad2(m, hm)) :
    {Pack(U32{Pad8(N.from(8n, U32.to_nat(o)))}, _, l, e) == U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))} : U32}
  %Equal.sym(U32, l, U32{Pad2(N.from(2n, U32.to_nat(l)))}, u32.pad2(l, hl)) :
    {Pack(U32{Pad8(N.from(8n, U32.to_nat(o)))}, U32{Pad2(N.from(2n, U32.to_nat(m)))}, _, e) == U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))} : U32}
  %Equal.sym(U32, e, U32{Pad20(N.from(Nms.n20(), U32.to_nat(e)))}, u32.pad20(e, he)) :
    {Pack(U32{Pad8(N.from(8n, U32.to_nat(o)))}, U32{Pad2(N.from(2n, U32.to_nat(m)))}, U32{Pad2(N.from(2n, U32.to_nat(l)))}, _) == U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))} : U32}
  pack.cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))

def pack.op(+o: U32, +m: U32, +l: U32, +e: U32,
  +ho: {N.fits(8n, U32.to_nat(o)) == True{} : Bool},
  +hm: {N.fits(2n, U32.to_nat(m)) == True{} : Bool},
  +hl: {N.fits(2n, U32.to_nat(l)) == True{} : Bool},
  +he: {N.fits(Nms.n20(), U32.to_nat(e)) == True{} : Bool}) ->
  {U32.and(Pack(o, m, l, e), 255) == o : U32}:
  %Equal.sym(U32, Pack(o, m, l, e), U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, pack.eq(o, m, l, e, ho, hm, hl, he)) :
    {U32.and(_, 255) == o : U32}
  Equal.trans(U32, U32.and(U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, 255), U32{Pad8(N.from(8n, U32.to_nat(o)))}, o,
    cat4.op(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e))),
    Equal.sym(U32, o, U32{Pad8(N.from(8n, U32.to_nat(o)))}, u32.pad8(o, ho)))

def pack.x(+o: U32, +m: U32, +l: U32, +e: U32,
  +ho: {N.fits(8n, U32.to_nat(o)) == True{} : Bool},
  +hm: {N.fits(2n, U32.to_nat(m)) == True{} : Bool},
  +hl: {N.fits(2n, U32.to_nat(l)) == True{} : Bool},
  +he: {N.fits(Nms.n20(), U32.to_nat(e)) == True{} : Bool}) ->
  {U32.and(O.Right(Pack(o, m, l, e), 8n), 3) == m : U32}:
  %Equal.sym(U32, Pack(o, m, l, e), U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, pack.eq(o, m, l, e, ho, hm, hl, he)) :
    {U32.and(O.Right(_, 8n), 3) == m : U32}
  Equal.trans(U32, U32.and(O.Right(U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, 8n), 3), U32{Pad2(N.from(2n, U32.to_nat(m)))}, m,
    cat4.x(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e))),
    Equal.sym(U32, m, U32{Pad2(N.from(2n, U32.to_nat(m)))}, u32.pad2(m, hm)))

def pack.y(+o: U32, +m: U32, +l: U32, +e: U32,
  +ho: {N.fits(8n, U32.to_nat(o)) == True{} : Bool},
  +hm: {N.fits(2n, U32.to_nat(m)) == True{} : Bool},
  +hl: {N.fits(2n, U32.to_nat(l)) == True{} : Bool},
  +he: {N.fits(Nms.n20(), U32.to_nat(e)) == True{} : Bool}) ->
  {U32.and(O.Right(Pack(o, m, l, e), 10n), 3) == l : U32}:
  %Equal.sym(U32, Pack(o, m, l, e), U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, pack.eq(o, m, l, e, ho, hm, hl, he)) :
    {U32.and(O.Right(_, 10n), 3) == l : U32}
  Equal.trans(U32, U32.and(O.Right(U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, 10n), 3), U32{Pad2(N.from(2n, U32.to_nat(l)))}, l,
    cat4.y(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e))),
    Equal.sym(U32, l, U32{Pad2(N.from(2n, U32.to_nat(l)))}, u32.pad2(l, hl)))

def pack.e(+o: U32, +m: U32, +l: U32, +e: U32,
  +ho: {N.fits(8n, U32.to_nat(o)) == True{} : Bool},
  +hm: {N.fits(2n, U32.to_nat(m)) == True{} : Bool},
  +hl: {N.fits(2n, U32.to_nat(l)) == True{} : Bool},
  +he: {N.fits(Nms.n20(), U32.to_nat(e)) == True{} : Bool}) ->
  {O.Right(Pack(o, m, l, e), 12n) == e : U32}:
  %Equal.sym(U32, Pack(o, m, l, e), U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, pack.eq(o, m, l, e, ho, hm, hl, he)) :
    {O.Right(_, 12n) == e : U32}
  Equal.trans(U32, O.Right(U32{Cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e)))}, 12n), U32{Pad20(N.from(Nms.n20(), U32.to_nat(e)))}, e,
    shr12.cat4(N.from(8n, U32.to_nat(o)), N.from(2n, U32.to_nat(m)), N.from(2n, U32.to_nat(l)), N.from(Nms.n20(), U32.to_nat(e))),
    Equal.sym(U32, e, U32{Pad20(N.from(Nms.n20(), U32.to_nat(e)))}, u32.pad20(e, he)))

# Every Op fits in 8 bits, every Mode fits in 2 bits
# --------------------------------------------------

def fits8.or(+a: U32, +b: U32, +ha: {N.fits(8n, U32.to_nat(a)) == True{} : Bool}, +hb: {N.fits(8n, U32.to_nat(b)) == True{} : Bool}) ->
  {N.fits(8n, U32.to_nat(U32.or(a, b))) == True{} : Bool}:
  +wa = N.from(8n, U32.to_nat(a))
  +wb = N.from(8n, U32.to_nat(b))
  +eo = {(%Equal.sym(U32, a, U32{Pad8(wa)}, u32.pad8(a, ha)) : {U32.or(_, b) == U32{Pad8(Word.or(8n, wa, wb))} : U32};
    %Equal.sym(U32, b, U32{Pad8(wb)}, u32.pad8(b, hb)) : {U32.or(U32{Pad8(wa)}, _) == U32{Pad8(Word.or(8n, wa, wb))} : U32};
    Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.or(Nms.n32(), Pad8(wa), Pad8(wb)), Pad8(Word.or(8n, wa, wb)), W.or.cat(8n, Nms.n24(), wa, wb, Word.zero(Nms.n24()), Word.zero(Nms.n24())))) :
    {U32.or(a, b) == U32{Pad8(Word.or(8n, wa, wb))} : U32}}
  %Equal.sym(U32, U32.or(a, b), U32{Pad8(Word.or(8n, wa, wb))}, eo) : {N.fits(8n, U32.to_nat(_)) == True{} : Bool}
  %W.pad.cat(8n, Nms.n24(), Word.or(8n, wa, wb)) : {N.fits(8n, N.to(Nms.n32(), _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(Nms.n32(), Sd.Word.pad(8n, Nms.n24(), Word.or(8n, wa, wb))), N.to(8n, Word.or(8n, wa, wb)), N.to.pad(8n, Nms.n24(), Word.or(8n, wa, wb))) : {N.fits(8n, _) == True{} : Bool}
  D.fits.to(8n, Word.or(8n, wa, wb))

def flo.fits(f: F32.Flo) -> {N.fits(8n, U32.to_nat(U32.add(71, Ma.Flo.number(f)))) == True{} : Bool}:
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

def op.fits(o: Ma.Op) -> {N.fits(8n, U32.to_nat(Ma.Op.number(o))) == True{} : Bool}:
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
      fits8.or(128, Ma.Op.number(p), {==}, op.fits(p))
    case Ma.Op.flo{f}:
      flo.fits(f)

def mode.fits(o: O.Mode) -> {N.fits(2n, U32.to_nat(O.Mode.number(o))) == True{} : Bool}:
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

def Link.words(ws: List<&2, Cd.Word32>, n: Re.Nums, r: List<&2, U32>) -> List<&2, U32>:
  match n:
    case Re.Nums{ps, ls, +ms}:
      Lk.Words.link(ws, ps, ls, r)

def add.two(+pc: U32) -> {U32.add(U32.add(pc, 1), 1) == U32.add(pc, 2) : U32}:
  Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, {==})

def add.three(+pc: U32) -> {U32.add(U32.add(U32.add(pc, 1), 1), 1) == U32.add(pc, 3) : U32}:
  Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{3}}, {==})

# LAW: the four words that Code.Modes.instr writes decode to Step.Ins
def instr(+two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +o: Ma.Op, mx: Cd.Mode, my: Cd.Mode, +e0: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>,
  n: Re.Nums, +p: O.Mode, +q: O.Mode, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hm: {Mode.m(mx) == O.Mode.number(p) : U32},
  +hl: {Mode.m(my) == O.Mode.number(q) : U32},
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(Mode.e(mx), Mode.e(my))))) == True{} : Bool},
  hc: Code(Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e0, d, r), n, Nil{}), m, pc),
  hx: O.Arg(p, two, Mode.a(mx), U32.or(e0, U32.or(Mode.e(mx), Mode.e(my))), pc, fp, m, xl, xh),
  hy: O.Arg(q, two, Mode.a(my), U32.or(e0, U32.or(Mode.e(mx), Mode.e(my))), pc, fp, m, yl, yh)) ->
  S.Ins(two, m, pc, fp, Ma.Op.number(o), U32.or(e0, U32.or(Mode.e(mx), Mode.e(my))), Re.Number(n, d), xl, xh, yl, yh):
  match mx my n:
    case Cd.Mode{+mv, +av, +iv, _} Cd.Mode{+lv, +bv, +jv, _} Re.Nums{+ps, +ls, +ms}:
      (h0, hc1) = hc
      (h1, hc2) = hc1
      (h2, hc3) = hc2
      (h3, _) = hc3
      +ee = U32.or(e0, U32.or(iv, jv))
      +c = Pack(Ma.Op.number(o), mv, lv, ee)
      +dv = Lk.Word32.number(d, ps, ls)
      +ho = op.fits(o)
      +hfm = {(%Equal.sym(U32, mv, O.Mode.number(p), hm) : {N.fits(2n, U32.to_nat(_)) == True{} : Bool}; mode.fits(p)) : {N.fits(2n, U32.to_nat(mv)) == True{} : Bool}}
      +hfl = {(%Equal.sym(U32, lv, O.Mode.number(q), hl) : {N.fits(2n, U32.to_nat(_)) == True{} : Bool}; mode.fits(q)) : {N.fits(2n, U32.to_nat(lv)) == True{} : Bool}}
      (c, (av, (bv, (p, (q,
        ((h0, (h1, ((%add.two(pc) : F.At(m, 3, _, bv); h2), (%add.three(pc) : F.At(m, 3, _, dv); h3)))),
         ((pack.op(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he),
           (pack.e(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he),
            (Equal.trans(U32, U32.and(O.Right(c, 8n), 3), mv, O.Mode.number(p), pack.x(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he), hm),
             Equal.trans(U32, U32.and(O.Right(c, 10n), 3), lv, O.Mode.number(q), pack.y(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he), hl)))),
          (hx, hy))))))))

# Initial instruction memory
# --------------------------

def tree.get.below(ws: List<&2, U32>, +k: Nat, +j: Nat, +t: Tr.Tree<Word(Nms.n32())>,
  +hjk: Li.Le(1n+j, k), +hfit: {N.fits(Nms.n32(), Nat.add(k, List.length(&2, U32, ws))) == True{} : Bool}) ->
  {Tr.Tree.get(Word(Nms.n32()), Sv.Spirv.tree(ws, U32.from_nat(k), t), U32.from_nat(j)) == Tr.Tree.get(Word(Nms.n32()), t, U32.from_nat(j)) : Maybe<&2, Word(Nms.n32())>}:
  match ws hfit:
    case Nil{} _:
      {==}
    case Con{U32{+w}, +rest} +hf0:
      +hfk = N.fits.le(Nms.n32(), k, Nat.add(k, 1n+List.length(&2, U32, rest)),
        Li.le([k, List.length(&2, U32, rest)], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}), hf0)
      +hfj = N.fits.le(Nms.n32(), j, k, Li.le([j, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hjk, Unit{}), {==}), hfk)
      +hne : {U32.is_eq(U32.from_nat(j), U32.from_nat(k)) == False{} : Bool} =
        (%Equal.sym(U32, U32.from_nat(j), Gr.U(j), N.u32.from(j)) : {U32.is_eq(_, U32.from_nat(k)) == False{} : Bool};
         %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_eq(Gr.U(j), _) == False{} : Bool};
         Equal.trans(Bool, U32.is_eq(Gr.U(j), Gr.U(k)), Nat.is_eq(j, k), False{}, Nu.eq(j, k, hfj, hfk), K.lt.ne(j, k, K.le.lt(j, k, hjk))))
      +hf1 : {N.fits(Nms.n32(), Nat.add(1n+k, List.length(&2, U32, rest))) == True{} : Bool} =
        (%K.add.succ(k, List.length(&2, U32, rest)) : {N.fits(Nms.n32(), _) == True{} : Bool}; hf0)
      Equal.trans(Maybe<&2, Word(Nms.n32())>,
        Tr.Tree.get(Word(Nms.n32()), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), U32.from_nat(j)),
        Tr.Tree.get(Word(Nms.n32()), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w), U32.from_nat(j)),
        Tr.Tree.get(Word(Nms.n32()), t, U32.from_nat(j)),
        tree.get.below(rest, 1n+k, j, Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w), K.le.succ(1n+j, k, hjk), hf1),
        Tp.other(Word(Nms.n32()), U32.from_nat(j), U32.from_nat(k), w, t, hne))

def first.code.go(ws: List<&2, U32>, +k: Nat, +n: Nat, +t: Tr.Tree<Word(Nms.n32())>, +m: Mm.Buffers,
  +hat: {Mm.Buffers.at(m, 3) == Some{Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(ws, U32.from_nat(k), t), Tr.Tree.none{}}} : Maybe<&2, Mm.Buffer>},
  +hle: Li.Le(Nat.add(k, List.length(&2, U32, ws)), n),
  +hfn30: {N.fits(Nms.n30(), n) == True{} : Bool}) ->
  Code(ws, m, U32.from_nat(k)):
  match ws hat hle:
    case Nil{} _ _:
      Unit{}
    case Con{U32{+w}, +rest} +hat0 +hle0:
      +hfn = Nu.small(Nms.n30(), n, {==}, hfn30)
      +hkn : Li.Le(1n+k, n) =
        Li.le([k, List.length(&2, U32, rest), n],
          [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}],
          Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hle0, Unit{}), {==})
      +hfk30 = N.fits.le(Nms.n30(), k, n, Li.le([k, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hkn, Unit{}), {==}), hfn30)
      +hfk = Nu.small(Nms.n30(), k, {==}, hfk30)
      +hfit_rest : {N.fits(Nms.n32(), Nat.add(1n+k, List.length(&2, U32, rest))) == True{} : Bool} =
        N.fits.le(Nms.n32(), Nat.add(1n+k, List.length(&2, U32, rest)), n, (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn)
      +hget : {Tr.Tree.get(Word(Nms.n32()), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), U32.from_nat(k)) == Some{w} : Maybe<&2, Word(Nms.n32())>} =
        Equal.trans(Maybe<&2, Word(Nms.n32())>,
          Tr.Tree.get(Word(Nms.n32()), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), U32.from_nat(k)),
          Tr.Tree.get(Word(Nms.n32()), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w), U32.from_nat(k)),
          Some{w},
          tree.get.below(rest, 1n+k, k, Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w), K.le.refl(1n+k), hfit_rest),
          Tp.set(Word(Nms.n32()), U32.from_nat(k), w, t))
      +hhas : {Me.Has(Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), Tr.Tree.none{}}, U32.from_nat(k)) == True{} : Bool} =
        K.and.i(U32.is_lt(U32.from_nat(k), 1073741824), U32.is_lt(U32.from_nat(k), U32.from_nat(n)),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, 1073741824) == True{} : Bool}; Fr.lt.pow30(k, hfk30)),
          (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.is_lt(_, U32.from_nat(n)) == True{} : Bool};
           %Equal.sym(U32, U32.from_nat(n), Gr.U(n), N.u32.from(n)) : {U32.is_lt(Gr.U(k), _) == True{} : Bool};
           Nu.lt.yes(k, n, hfk, hfn, hkn)))
      +hr0 : F.At(m, 3, U32.from_nat(k), U32{w}) =
        (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Some{Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), Tr.Tree.none{}}}, hat0) :
          {Maybe.bind(&2, Mm.Buffer, U32, _, b => Me.Read.of(b, U32.from_nat(k))) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Bool, Me.Has(Mm.Buffer{U32.from_nat(n), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), Tr.Tree.none{}}, U32.from_nat(k)), True{}, hhas) :
          {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(Nms.n32()), Tr.Tree.get(Word(Nms.n32()), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), U32.from_nat(k)), Word.zero(Nms.n32()))}}, None{}) == Some{U32{w}} : Maybe<&2, U32>};
         %Equal.sym(Maybe<&2, Word(Nms.n32())>, Tr.Tree.get(Word(Nms.n32()), Sv.Spirv.tree(rest, U32.from_nat(1n+k), Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w)), U32.from_nat(k)), Some{w}, hget) :
          {Some{U32{Maybe.default(&2, Word(Nms.n32()), _, Word.zero(Nms.n32()))}} == Some{U32{w}} : Maybe<&2, U32>}; {==})
      +einc : {U32.add(U32.from_nat(k), 1) == U32.from_nat(1n+k) : U32} =
        (%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(_, 1) == U32.from_nat(1n+k) : U32};
         %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.add(Gr.U(k), 1) == _ : U32};
         Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==}))
      (hr0,
       %Equal.sym(U32, U32.add(U32.from_nat(k), 1), U32.from_nat(1n+k), einc) : Code(rest, m, _);
       first.code.go(rest, 1n+k, n, Tr.Tree.set(Word(Nms.n32()), t, U32.from_nat(k), w), m, hat0,
         (%K.add.succ(k, List.length(&2, U32, rest)) : Li.Le(_, n); hle0), hfn30))
