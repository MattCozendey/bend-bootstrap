import Base
import ../../../../Shared/proofs/num.bend as N
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/rule.bend as Qr
import ./ruled_ops.bend as Qo
import ../../Machine/proofs/turn_memory.bend as Mt
import ./decode.bend as Own

# Generated from decode.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def instr(+ru: Qr.Rule, +two: U32, +m: Mm.Buffers, +pc: U32, +fp: U32, +o: Ma.Op, mx: Cd.Mode, my: Cd.Mode, +e0: U32, +d: Cd.Word32, +r: List<&2, Cd.Word32>,
  n: Re.Nums, +p: O.Mode, +q: O.Mode, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hm: {Own.Mode.m(mx) == O.Mode.number(p) : U32},
  +hl: {Own.Mode.m(my) == O.Mode.number(q) : U32},
  +he: {N.fits(Nms.n20(), U32.to_nat(U32.or(e0, U32.or(Own.Mode.e(mx), Own.Mode.e(my))))) == True{} : Bool},
  hc: Own.Code(Own.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e0, d, r), n, Nil{}), m, pc),
  hx: Qo.Arg(two, p, Qr.Rule.zo(ru), Own.Mode.a(mx), U32.or(e0, U32.or(Own.Mode.e(mx), Own.Mode.e(my))), pc, fp, m, xl, xh),
  hy: Qo.Arg(two, q, Qr.Rule.zo(ru), Own.Mode.a(my), U32.or(e0, U32.or(Own.Mode.e(mx), Own.Mode.e(my))), pc, fp, m, yl, yh)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m, pc, fp, Ma.Op.number(o), U32.or(e0, U32.or(Own.Mode.e(mx), Own.Mode.e(my))), Re.Number(n, d), xl, xh, yl, yh):
  match mx my n:
    case Cd.Mode{+mv, +av, +iv, _} Cd.Mode{+lv, +bv, +jv, _} Re.Nums{+ps, +ls, +ms}:
      (h0, hc1) = hc
      (h1, hc2) = hc1
      (h2, hc3) = hc2
      (h3, _) = hc3
      +ee = U32.or(e0, U32.or(iv, jv))
      +c = Own.Pack(Ma.Op.number(o), mv, lv, ee)
      +dv = Lk.Word32.number(d, ps, ls)
      +ho = Own.op.fits(o)
      +hfm = {(%Equal.sym(U32, mv, O.Mode.number(p), hm) : {N.fits(2n, U32.to_nat(_)) == True{} : Bool}; Own.mode.fits(p)) : {N.fits(2n, U32.to_nat(mv)) == True{} : Bool}}
      +hfl = {(%Equal.sym(U32, lv, O.Mode.number(q), hl) : {N.fits(2n, U32.to_nat(_)) == True{} : Bool}; Own.mode.fits(q)) : {N.fits(2n, U32.to_nat(lv)) == True{} : Bool}}
      (c, (av, (bv, (p, (q,
        ((h0, (h1, ((%Own.add.two(pc) : F.At(m, 3, _, bv); h2), (%Own.add.three(pc) : F.At(m, 3, _, dv); h3)))),
         ((Own.pack.op(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he),
           (Own.pack.e(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he),
            (Equal.trans(U32, U32.and(O.Right(c, 8n), 3), mv, O.Mode.number(p), Own.pack.x(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he), hm),
             Equal.trans(U32, U32.and(O.Right(c, 10n), 3), lv, O.Mode.number(q), Own.pack.y(Ma.Op.number(o), mv, lv, ee, ho, hfm, hfl, he), hl)))),
          (hx, hy))))))))
