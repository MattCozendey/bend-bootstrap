# The code of an instruction that reads how many pages the arrays have
# ====================================================================
#
# As ./decode.bend, for ../../Machine/proofs/arrays.bend. Made from it by handover/tools/answers.py: run it again when it changes.

import Base
import ../../../../Shared/proofs/num.bend as InSharedNum
import ../../../../Shared/proofs/nums.bend as InSharedNums
import ../../Code/impl.bend as InCodeImpl
import ../impl.bend as InLinkImpl
import ./decode.bend as InLinkDecode
import ./rel.bend as InLinkRel
import ../../Machine/impl.bend as InMachineImpl
import ../../Machine/proofs/arrays.bend as InMachineArrays
import ../../Machine/proofs/fetch.bend as InMachineFetch
import ../../Machine/proofs/operand.bend as InMachineOperand
import ../../Model/shared/memory.bend as InModelSharedMemory

def decode_instr(+two: U32, +m: InModelSharedMemory.Buffers, +pc: U32, +fp: U32, +o: InMachineImpl.Op, mx: InCodeImpl.Mode, my: InCodeImpl.Mode, +e0: U32, +d: InCodeImpl.Word32, +r: List<&2, InCodeImpl.Word32>,
  n: InLinkRel.Nums, +p: InMachineOperand.Mode, +q: InMachineOperand.Mode, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hm: {InLinkDecode.Mode.m(mx) == InMachineOperand.Mode.number(p) : U32},
  +hl: {InLinkDecode.Mode.m(my) == InMachineOperand.Mode.number(q) : U32},
  +he: {InSharedNum.fits(InSharedNums.n20(), U32.to_nat(U32.or(e0, U32.or(InLinkDecode.Mode.e(mx), InLinkDecode.Mode.e(my))))) == True{} : Bool},
  hc: InLinkDecode.Code(InLinkDecode.Link.words(InCodeImpl.Modes.instr(mx, my, InMachineImpl.Op.number(o), e0, d, r), n, Nil{}), m, pc),
  hx: InMachineArrays.operand_Arg(two, p, InLinkDecode.Mode.a(mx), U32.or(e0, U32.or(InLinkDecode.Mode.e(mx), InLinkDecode.Mode.e(my))), pc, fp, m, xl, xh),
  hy: InMachineArrays.operand_Arg(two, q, InLinkDecode.Mode.a(my), U32.or(e0, U32.or(InLinkDecode.Mode.e(mx), InLinkDecode.Mode.e(my))), pc, fp, m, yl, yh)) ->
  InMachineArrays.step_Ins(two, m, pc, fp, InMachineImpl.Op.number(o), U32.or(e0, U32.or(InLinkDecode.Mode.e(mx), InLinkDecode.Mode.e(my))), InLinkRel.Number(n, d), xl, xh, yl, yh):
  match mx my n:
    case InCodeImpl.Mode{+mv, +av, +iv, _} InCodeImpl.Mode{+lv, +bv, +jv, _} InLinkRel.Nums{+ps, +ls, +ms}:
      (h0, hc1) = hc
      (h1, hc2) = hc1
      (h2, hc3) = hc2
      (h3, _) = hc3
      +ee = U32.or(e0, U32.or(iv, jv))
      +c = InLinkDecode.Pack(InMachineImpl.Op.number(o), mv, lv, ee)
      +dv = InLinkImpl.Word32.number(d, ps, ls)
      +ho = InLinkDecode.op.fits(o)
      +hfm = {(%Equal.sym(U32, mv, InMachineOperand.Mode.number(p), hm) : {InSharedNum.fits(2n, U32.to_nat(_)) == True{} : Bool}; InLinkDecode.mode.fits(p)) : {InSharedNum.fits(2n, U32.to_nat(mv)) == True{} : Bool}}
      +hfl = {(%Equal.sym(U32, lv, InMachineOperand.Mode.number(q), hl) : {InSharedNum.fits(2n, U32.to_nat(_)) == True{} : Bool}; InLinkDecode.mode.fits(q)) : {InSharedNum.fits(2n, U32.to_nat(lv)) == True{} : Bool}}
      (c, (av, (bv, (p, (q,
        ((h0, (h1, ((%InLinkDecode.add.two(pc) : InMachineFetch.At(m, 3, _, bv); h2), (%InLinkDecode.add.three(pc) : InMachineFetch.At(m, 3, _, dv); h3)))),
         ((InLinkDecode.pack.op(InMachineImpl.Op.number(o), mv, lv, ee, ho, hfm, hfl, he),
           (InLinkDecode.pack.e(InMachineImpl.Op.number(o), mv, lv, ee, ho, hfm, hfl, he),
            (Equal.trans(U32, U32.and(InMachineOperand.Right(c, 8n), 3), mv, InMachineOperand.Mode.number(p), InLinkDecode.pack.x(InMachineImpl.Op.number(o), mv, lv, ee, ho, hfm, hfl, he), hm),
             Equal.trans(U32, U32.and(InMachineOperand.Right(c, 10n), 3), lv, InMachineOperand.Mode.number(q), InLinkDecode.pack.y(InMachineImpl.Op.number(o), mv, lv, ee, ho, hfm, hfl, he), hl)))),
          (hx, hy))))))))
