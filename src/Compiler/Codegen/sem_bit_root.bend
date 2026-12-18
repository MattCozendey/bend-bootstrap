# The static bit image cells I.true / I.false as virtual roots (sbr.Rts): their facts from CgH,
# and their cells kept across states with ImgOK.agree.
# Why: an env item or a cell scrutinee may hold a bit image cell (or a cell under it) that no
# root of the roots list holds (se.RtB in sem_expr.bend).

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Cir/simulation_numbers.bend as Z
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/walk.bend as WK
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_img_root.bend as SIR
import ./sem_unit_root.bend as UR
import ../../Shared/shared.bend as Sd
import ../Machine/header/spec.bend as Hs
import ../Machine/moves/call.bend as MvC
import ../Machine/moves/ret.bend as Ret

def sbr.Rts() -> List<&2, Hp.Rt>:
  [Hp.Rt{Mc.I.true(), 0n, Pg.Program.bit(True{})}, Hp.Rt{Mc.I.false(), 0n, Pg.Program.bit(False{})}]

# the bit cells' ImgOK.at facts, out of ImgOK.fixed
def sbr.fixed_tf(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +h: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) ->
  {SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) == True{} : Bool}:
  +h25 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +h24 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)

  +hT = K.bool.and_r(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), K.bool.and_l(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20))
  +hF = K.bool.and_r(SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20)
  K.bool.and_i(SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), hT, hF)

# a bit cell's ImgOK.at, from CgH
def sbr.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.true(), Pg.Program.bit(True{})) &&
    SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.false(), Pg.Program.bit(False{})) == True{} : Bool}:
  sbr.fixed_tf(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st),
    UR.ur.fixed(x, meta, Lg.St.cells(st), UR.ur.imgok(x, meta, nregs, st, UR.ur.fix(x, meta, nregs, st, L, rs, sp, fs, hh))))

# 307 <= im, from CgH
def sbr.h307(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  +M = Lg.St.cells(st)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +h = UR.ur.imgok(x, meta, nregs, st, UR.ur.fix(x, meta, nregs, st, L, rs, sp, fs, hh))
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = SS.ImgOK.fixed(nim, x, meta, M)
  +a3 = Hp.ImgOK.bytes(256n, 0, M)
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), M, Mc.I.table())
  +a5 = SS.ImgOK.bodies(Hp.Cx.ds(x), nim, x, meta, M, Mc.I.book())
  K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, h))))

# an image cell read as a closed term: its cells at the state's gas lie within the image
def sbr.within1(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, v) == True{} : Bool},
  +hcl: {SIR.sir.Closed(v) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x) == True{} : Bool}:
  +M = Lg.St.cells(st)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(st))
  +hfix = UR.ur.fix(x, meta, nregs, st, L, rs, sp, fs, hh)
  +f1 = SS.ImgOK(x, meta, M)
  +f2 = U32.is_eq(im, Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(im, Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +hf5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7,
    K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9,
      K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)))))
  +hfi_nx = K.bool.and_r(f1 && f2 && f3 && f4, f5, hf5)
  +hf4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, hf5)
  +him_fi = K.bool.and_r(f1 && f2 && f3, f4, hf4)
  +a1 = Hp.Fl(M, c, Mc.F.static())
  +a2 = Hp.V.is(SS.V.tm(nim, x, meta, M, c, 0n), v)
  +a3 = Hp.ImgOK.within(Hp.V.cells(nim, M, c), x)
  +hvis0 = K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, hat))
  +hwi0 = K.bool.and_r(a1 && a2, a3, hat)
  +etm0 = WK.wk.v_is_some(SS.V.tm(nim, x, meta, M, c, 0n), v, hvis0)
  +hle = N.le_trans(nim, U32.to_nat(Hp.Cx.fi(x)), nnx,
    N.le_trans(nim, 1n+nim, U32.to_nat(Hp.Cx.fi(x)), N.le_succ(nim, nim, N.le_refl(nim)), Z.lt.of(im, Hp.Cx.fi(x), him_fi)),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx))
  +dn = Nat.sub(nnx, nim)
  +esum = Equal.trans(Nat, Nat.add(nim, dn), Nat.add(dn, nim), nnx, Z.add.comm(nim, dn), Z.sub.add(nnx, nim, hle))
  +esums = Equal.sym(Nat, Nat.add(nim, dn), nnx, esum)
  +ecells = Equal.trans(List<&2, U32>, Hp.V.cells(nnx, M, c), Hp.V.cells(Nat.add(nim, dn), M, c), Hp.V.cells(nim, M, c),
    Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, M, c), nnx, Nat.add(nim, dn), esums),
    SIR.sir.cells(nim, dn, x, meta, M, c, v, etm0, hcl))
  (%Equal.sym(List<&2, U32>, Hp.V.cells(nnx, M, c), Hp.V.cells(nim, M, c), ecells) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi0)

def sbr.within_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx,
  +hx: {Hp.ImgOK.within(xs, x) == True{} : Bool}, +hy: {Hp.ImgOK.within(ys, x) == True{} : Bool}) ->
  {Hp.ImgOK.within(List.append(&2, U32, xs, ys), x) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+p, +rest}:
      K.bool.and_i(Hp.ImgOK.in(x, p), Hp.ImgOK.within(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Hp.ImgOK.in(x, p), Hp.ImgOK.within(rest, x), hx),
        sbr.within_app(rest, ys, x, K.bool.and_r(Hp.ImgOK.in(x, p), Hp.ImgOK.within(rest, x), hx), hy))

def sbr.all_in_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hx: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}, +hy: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+p, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, p), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hx),
        sbr.all_in_app(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hx), hy))

# the cells of the bit roots lie within the image
def sbr.within(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.Rts.cells(sbr.Rts(), st), x) == True{} : Bool}:
  +nim = U32.to_nat(Hp.Cx.im(x))
  +M = Lg.St.cells(st)
  +AT = SS.ImgOK.at(nim, x, meta, M, Mc.I.true(), Pg.Program.bit(True{}))
  +AF = SS.ImgOK.at(nim, x, meta, M, Mc.I.false(), Pg.Program.bit(False{}))
  +hat = sbr.at(x, meta, nregs, st, L, rs, sp, fs, hh)
  +CT = Hp.V.cells(U32.to_nat(Lg.St.next(st)), M, Mc.I.true())
  +CF = Hp.V.cells(U32.to_nat(Lg.St.next(st)), M, Mc.I.false())
  sbr.within_app(CT, List.append(&2, U32, CF, []), x,
    sbr.within1(x, meta, nregs, st, L, rs, sp, fs, Mc.I.true(), Pg.Program.bit(True{}), hh, K.bool.and_l(AT, AF, hat), {==}),
    sbr.within_app(CF, [], x,
      sbr.within1(x, meta, nregs, st, L, rs, sp, fs, Mc.I.false(), Pg.Program.bit(False{}), hh, K.bool.and_r(AT, AF, hat), {==}),
      {==}))

# a bit cell as a root: img, held, all in
def sbr.root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, b: Bool,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), Bool.pick(U32, b, Mc.I.true(), Mc.I.false())) &&
    SS.V.held.at(x, meta, st, Bool.pick(U32, b, Mc.I.true(), Mc.I.false()), 0n, Pg.Program.bit(b)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Bool.pick(U32, b, Mc.I.true(), Mc.I.false())), x, st, L) == True{} : Bool}:
  match b:
    case True{}:
      +AT = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.true(), Pg.Program.bit(True{}))
      +AF = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.false(), Pg.Program.bit(False{}))
      +hat = sbr.at(x, meta, nregs, st, L, rs, sp, fs, hh)
      SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, Mc.I.true(), Pg.Program.bit(True{}), hh, K.bool.and_l(AT, AF, hat), {==})
    case False{}:
      +AT = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.true(), Pg.Program.bit(True{}))
      +AF = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.false(), Pg.Program.bit(False{}))
      +hat = sbr.at(x, meta, nregs, st, L, rs, sp, fs, hh)
      SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, Mc.I.false(), Pg.Program.bit(False{}), hh, K.bool.and_r(AT, AF, hat), {==})

# the bit roots' cells are all in
def sbr.all_in(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Rts.cells(sbr.Rts(), st), x, st, L) == True{} : Bool}:
  +M = Lg.St.cells(st)
  +N1 = U32.to_nat(Lg.St.next(st))
  +CT = Hp.V.cells(N1, M, Mc.I.true())
  +CF = Hp.V.cells(N1, M, Mc.I.false())
  +IT = Hp.V.img(x, M, Mc.I.true()) && SS.V.held.at(x, meta, st, Mc.I.true(), 0n, Pg.Program.bit(True{}))
  +IF = Hp.V.img(x, M, Mc.I.false()) && SS.V.held.at(x, meta, st, Mc.I.false(), 0n, Pg.Program.bit(False{}))
  sbr.all_in_app(CT, List.append(&2, U32, CF, []), x, st, L,
    K.bool.and_r(IT, Hp.V.all.in(CT, x, st, L), sbr.root(x, meta, nregs, st, L, rs, sp, fs, True{}, hh)),
    sbr.all_in_app(CF, [], x, st, L,
      K.bool.and_r(IF, Hp.V.all.in(CF, x, st, L), sbr.root(x, meta, nregs, st, L, rs, sp, fs, False{}, hh)),
      {==}))

# im == image, from Fix
def sbr.im_eq(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) -> {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  +f1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, h)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +g2 = K.bool.and_l(f1 && f2, f3, g3)
  WK.wk.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st), K.bool.and_r(f1, f2, g2))

# one bit root's Rts facts, from its img/held/all-in bundle
def sbr.rts.one(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +eim: {Hp.Cx.im(x) == Lg.St.image(st) : U32},
  +h: {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, t) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {(Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    SS.V.held.at(x, meta, st, c, 0n, t) == True{} : Bool}:
  +M = Lg.St.cells(st)
  +I1 = Hp.V.img(x, M, c)
  +H = SS.V.held.at(x, meta, st, c, 0n, t)
  +A = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), M, c), x, st, L)
  +hih = K.bool.and_l(I1 && H, A, h)
  +hi = K.bool.and_l(I1, H, hih)
  +hd = K.bool.and_r(I1, H, hih)
  +nzle = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(M, c, Mc.F.static()), hi)
  +nzle2 : {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool} =
    (%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; nzle)
  +OI = Hp.V.own(x, st, c) || I1
  +IC = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  K.bool.and_i(OI && IC, H,
    K.bool.and_i(OI, IC, K.bool.or_r(Hp.V.own(x, st, c), I1, hi),
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), nzle2)),
    hd)

# the bit roots satisfy SS.Rts
def sbr.rts(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {SS.Rts(sbr.Rts(), x, meta, st) == True{} : Bool}:
  +M = Lg.St.cells(st)
  +eim = sbr.im_eq(x, meta, nregs, st, UR.ur.fix(x, meta, nregs, st, L, rs, sp, fs, hh))
  +oT = sbr.rts.one(x, meta, st, L, Mc.I.true(), Pg.Program.bit(True{}), eim, sbr.root(x, meta, nregs, st, L, rs, sp, fs, True{}, hh))
  +oF = sbr.rts.one(x, meta, st, L, Mc.I.false(), Pg.Program.bit(False{}), eim, sbr.root(x, meta, nregs, st, L, rs, sp, fs, False{}, hh))
  +RF = SS.Rts([Hp.Rt{Mc.I.false(), 0n, Pg.Program.bit(False{})}], x, meta, st)
  +OT = (Hp.V.own(x, st, Mc.I.true()) || Hp.V.img(x, M, Mc.I.true())) &&
    Cr.Cir.is_cell(Mc.I.true(), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    SS.V.held.at(x, meta, st, Mc.I.true(), 0n, Pg.Program.bit(True{}))
  +OF = (Hp.V.own(x, st, Mc.I.false()) || Hp.V.img(x, M, Mc.I.false())) &&
    Cr.Cir.is_cell(Mc.I.false(), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    SS.V.held.at(x, meta, st, Mc.I.false(), 0n, Pg.Program.bit(False{}))
  K.bool.and_i(OT, RF, oT, K.bool.and_i(OF, True{}, oF, {==}))

# KCells: read cell by cell
def sbr.kcells_eq(m: Cr.Cir.Cells) -> {SS.KCells(m) == VM.StripCells(m) : Cr.Cir.Cells}:
  match m:
    case Cr.Cir.Cells.none{}:
      {==}
    case Cr.Cir.Cells.one{c}:
      match c:
        case Cr.Cir.Cell{_, _, _, _}:
          {==}
    case Cr.Cir.Cells.node{lo, hi}:
      %Equal.sym(Cr.Cir.Cells, SS.KCells(lo), VM.StripCells(lo), sbr.kcells_eq(lo)) :
        {Cr.Cir.Cells.node{_, SS.KCells(hi)} == Cr.Cir.Cells.node{VM.StripCells(lo), VM.StripCells(hi)} : Cr.Cir.Cells}
      %Equal.sym(Cr.Cir.Cells, SS.KCells(hi), VM.StripCells(hi), sbr.kcells_eq(hi)) :
        {Cr.Cir.Cells.node{VM.StripCells(lo), _} == Cr.Cir.Cells.node{VM.StripCells(lo), VM.StripCells(hi)} : Cr.Cir.Cells}
      {==}

def sbr.kc_sc(c: Cr.Cir.Cell) -> {VM.StripCell(c) == SS.KCell(c) : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{_, _, _, _}:
      {==}

def sbr.kget(+m: Cr.Cir.Cells, +c: U32) -> {Cr.Cir.Cells.get(SS.KCells(m), c) == SS.KCell(Cr.Cir.Cells.get(m, c)) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(SS.KCells(m), c), Cr.Cir.Cells.get(VM.StripCells(m), c), SS.KCell(Cr.Cir.Cells.get(m, c)),
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), SS.KCells(m), VM.StripCells(m), sbr.kcells_eq(m)),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(VM.StripCells(m), c), VM.StripCell(Cr.Cir.Cells.get(m, c)), SS.KCell(Cr.Cir.Cells.get(m, c)),
      VM.vm.strip_cells_get(m, c), sbr.kc_sc(Cr.Cir.Cells.get(m, c))))

def sbr.K3(+f0: U32, +f3: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), U32.and(f3, 255), f3)

def sbr.pick_get(+k: Nat, b: Bool, +X: Cr.Cir.Cell, +Y: Cr.Cir.Cell) ->
  {Cr.Cir.Cell.get(k, Bool.pick(Cr.Cir.Cell, b, X, Y)) == Bool.pick(U32, b, Cr.Cir.Cell.get(k, X), Cr.Cir.Cell.get(k, Y)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sbr.pick_same(b: Bool, +v: U32) -> {Bool.pick(U32, b, v, v) == v : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sbr.kc0(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(0n, SS.KCell(c)) == Cr.Cir.Cell.get(0n, c) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +b = U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free())
      Equal.trans(U32, Cr.Cir.Cell.get(0n, Bool.pick(Cr.Cir.Cell, b, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})),
        Bool.pick(U32, b, f0, f0), f0,
        sbr.pick_get(0n, b, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), sbr.pick_same(b, f0))

def sbr.kc2(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(2n, SS.KCell(c)) == Cr.Cir.Cell.get(2n, c) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +b = U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free())
      Equal.trans(U32, Cr.Cir.Cell.get(2n, Bool.pick(Cr.Cir.Cell, b, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})),
        Bool.pick(U32, b, f2, f2), f2,
        sbr.pick_get(2n, b, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), sbr.pick_same(b, f2))

def sbr.kc3(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(3n, SS.KCell(c)) == sbr.K3(Cr.Cir.Cell.get(0n, c), Cr.Cir.Cell.get(3n, c)) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +b = U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free())
      sbr.pick_get(3n, b, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})

def sbr.kfd0(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(0n, SS.KCells(m), c) == Hp.Fd(0n, m, c) : U32}:
  Equal.trans(U32, Hp.Fd(0n, SS.KCells(m), c), Cr.Cir.Cell.get(0n, SS.KCell(Cr.Cir.Cells.get(m, c))), Hp.Fd(0n, m, c),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(SS.KCells(m), c), SS.KCell(Cr.Cir.Cells.get(m, c)), sbr.kget(m, c)),
    sbr.kc0(Cr.Cir.Cells.get(m, c)))

def sbr.kfd2(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(2n, SS.KCells(m), c) == Hp.Fd(2n, m, c) : U32}:
  Equal.trans(U32, Hp.Fd(2n, SS.KCells(m), c), Cr.Cir.Cell.get(2n, SS.KCell(Cr.Cir.Cells.get(m, c))), Hp.Fd(2n, m, c),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(SS.KCells(m), c), SS.KCell(Cr.Cir.Cells.get(m, c)), sbr.kget(m, c)),
    sbr.kc2(Cr.Cir.Cells.get(m, c)))

def sbr.kfd3(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(3n, SS.KCells(m), c) == sbr.K3(Hp.Fd(0n, m, c), Hp.Fd(3n, m, c)) : U32}:
  Equal.trans(U32, Hp.Fd(3n, SS.KCells(m), c), Cr.Cir.Cell.get(3n, SS.KCell(Cr.Cir.Cells.get(m, c))), sbr.K3(Hp.Fd(0n, m, c), Hp.Fd(3n, m, c)),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(SS.KCells(m), c), SS.KCell(Cr.Cir.Cells.get(m, c)), sbr.kget(m, c)),
    sbr.kc3(Cr.Cir.Cells.get(m, c)))

# a cell that agrees in m1 and m2 agrees in their KCells
def sbr.ksame(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +h: {Hp.V.same(m1, m2, c) == True{} : Bool}) -> {Hp.V.same(SS.KCells(m1), SS.KCells(m2), c) == True{} : Bool}:
  +k1 = SS.KCells(m1)
  +k2 = SS.KCells(m2)
  +b0 = U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c))
  +b2 = U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c))
  +b3 = U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c))
  +e0 = WK.wk.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), K.bool.and_l(b0, b2, K.bool.and_l(b0 && b2, b3, h)))
  +e2 = WK.wk.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), K.bool.and_r(b0, b2, K.bool.and_l(b0 && b2, b3, h)))
  +e3 = WK.wk.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), K.bool.and_r(b0 && b2, b3, h))
  +E0 = Equal.trans(U32, Hp.Fd(0n, k2, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, k1, c), sbr.kfd0(m2, c),
    Equal.trans(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), Hp.Fd(0n, k1, c), e0, Equal.sym(U32, Hp.Fd(0n, k1, c), Hp.Fd(0n, m1, c), sbr.kfd0(m1, c))))
  +E2 = Equal.trans(U32, Hp.Fd(2n, k2, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, k1, c), sbr.kfd2(m2, c),
    Equal.trans(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), Hp.Fd(2n, k1, c), e2, Equal.sym(U32, Hp.Fd(2n, k1, c), Hp.Fd(2n, m1, c), sbr.kfd2(m1, c))))
  +E3m : {sbr.K3(Hp.Fd(0n, m2, c), Hp.Fd(3n, m2, c)) == sbr.K3(Hp.Fd(0n, m1, c), Hp.Fd(3n, m1, c)) : U32} =
    (%Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0) : {sbr.K3(_, Hp.Fd(3n, m2, c)) == sbr.K3(Hp.Fd(0n, m1, c), Hp.Fd(3n, m1, c)) : U32};
     %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), e3) : {sbr.K3(Hp.Fd(0n, m1, c), _) == sbr.K3(Hp.Fd(0n, m1, c), Hp.Fd(3n, m1, c)) : U32};
     {==})
  +E3 = Equal.trans(U32, Hp.Fd(3n, k2, c), sbr.K3(Hp.Fd(0n, m2, c), Hp.Fd(3n, m2, c)), Hp.Fd(3n, k1, c), sbr.kfd3(m2, c),
    Equal.trans(U32, sbr.K3(Hp.Fd(0n, m2, c), Hp.Fd(3n, m2, c)), sbr.K3(Hp.Fd(0n, m1, c), Hp.Fd(3n, m1, c)), Hp.Fd(3n, k1, c), E3m,
      Equal.sym(U32, Hp.Fd(3n, k1, c), sbr.K3(Hp.Fd(0n, m1, c), Hp.Fd(3n, m1, c)), sbr.kfd3(m1, c))))
  +r0 : {U32.is_eq(Hp.Fd(0n, k2, c), Hp.Fd(0n, k1, c)) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(0n, k2, c), Hp.Fd(0n, k1, c), E0) : {U32.is_eq(_, Hp.Fd(0n, k1, c)) == True{} : Bool}; WK.wk.u32_eq_refl(Hp.Fd(0n, k1, c)))
  +r2 : {U32.is_eq(Hp.Fd(2n, k2, c), Hp.Fd(2n, k1, c)) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(2n, k2, c), Hp.Fd(2n, k1, c), E2) : {U32.is_eq(_, Hp.Fd(2n, k1, c)) == True{} : Bool}; WK.wk.u32_eq_refl(Hp.Fd(2n, k1, c)))
  +r3 : {U32.is_eq(Hp.Fd(3n, k2, c), Hp.Fd(3n, k1, c)) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(3n, k2, c), Hp.Fd(3n, k1, c), E3) : {U32.is_eq(_, Hp.Fd(3n, k1, c)) == True{} : Bool}; WK.wk.u32_eq_refl(Hp.Fd(3n, k1, c)))
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, k2, c), Hp.Fd(0n, k1, c)) && U32.is_eq(Hp.Fd(2n, k2, c), Hp.Fd(2n, k1, c)), U32.is_eq(Hp.Fd(3n, k2, c), Hp.Fd(3n, k1, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, k2, c), Hp.Fd(0n, k1, c)), U32.is_eq(Hp.Fd(2n, k2, c), Hp.Fd(2n, k1, c)), r0, r2), r3)

def sbr.kagree(cs: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(cs, m1, m2) == True{} : Bool}) -> {Hp.Agree(cs, SS.KCells(m1), SS.KCells(m2)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(SS.KCells(m1), SS.KCells(m2), c), Hp.Agree(rest, SS.KCells(m1), SS.KCells(m2)),
        sbr.ksame(m1, m2, c, K.bool.and_l(Hp.V.same(m1, m2, c), Hp.Agree(rest, m1, m2), h)),
        sbr.kagree(rest, m1, m2, K.bool.and_r(Hp.V.same(m1, m2, c), Hp.Agree(rest, m1, m2), h)))

# the bit roots' cells agree (KCells view) across states whose images agree
def sbr.kept(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st1, L, rs, sp, fs, []) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.Agree(Hp.Rts.cells(sbr.Rts(), st1), SS.KCells(Lg.St.cells(st1)), SS.KCells(Lg.St.cells(st2))) == True{} : Bool}:
  sbr.kagree(Hp.Rts.cells(sbr.Rts(), st1), Lg.St.cells(st1), Lg.St.cells(st2),
    WK.wk.imgok_agree_within(Hp.Rts.cells(sbr.Rts(), st1), x, Lg.St.cells(st1), Lg.St.cells(st2), hag,
      sbr.h307(x, meta, nregs, st1, L, rs, sp, fs, hh), sbr.within(x, meta, nregs, st1, L, rs, sp, fs, hh)))

# Bit sub-terms: a term held by a cell under a bit root is the bit or one of its Labs
# ---------------------------------------------------------------------------------

def sbr.BSh(a: Bk.Term) -> Bool:
  match a:
    case Bk.Term.Lab{+k}:
      Sd.Name.is_eq(k, Pg.Program.name.true()) || Sd.Name.is_eq(k, Pg.Program.name.false())
    case _:
      False{}

# a Lab, or a Tup whose head is the Lab True or False
def sbr.BS(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Tup{_, a, _}:
      sbr.BSh(a)
    case _:
      False{}

def sbr.MBS(r: Maybe<&2, Bk.Term>) -> Bool:
  match r:
    case Some{u}:
      sbr.BS(u)
    case None{}:
      False{}

def sbr.bs_bit(b: Bool) -> {sbr.BS(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sbr.bs_nat(n: Nat) -> {sbr.BS(Hp.V.nat(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def sbr.bs_word(n: Nat, +v: U32) -> {sbr.BS(Hp.V.word(n, v)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def sbr.bs_con(+h: Bk.Term, +tl: Bk.Term) -> {sbr.BS(Hp.V.con(h, tl)) == False{} : Bool}:
  {==}

def sbr.bs_u32(+v: U32) -> {sbr.BS(Hp.V.u32(v)) == False{} : Bool}:
  {==}

def sbr.no_bs(+t: Bk.Term, +u: Bk.Term, -G: Type, +hbs: {sbr.BS(t) == True{} : Bool}, +e: {t == u : Bk.Term},
  +hu: {sbr.BS(u) == False{} : Bool}) -> G:
  K.bool.ff(G, Equal.trans(Bool, False{}, sbr.BS(u), True{}, Equal.sym(Bool, sbr.BS(u), False{}, hu),
    Equal.trans(Bool, sbr.BS(u), sbr.BS(t), True{},
      Equal.sym(Bool, sbr.BS(t), sbr.BS(u), Equal.cong(Bk.Term, Bool, z => sbr.BS(z), t, u, e)), hbs)))

def sbr.no_conv(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +r: U32, +t: Bk.Term, -G: Type, +hbs: {sbr.BS(t) == True{} : Bool},
  hc: &h:Bk.Term -> &tl:Bk.Term -> Pair({t == Hp.V.con(h, tl) : Bk.Term},
    Pair({Hp.V.tm(g, x, m, Hp.Fd(2n, m, r), 0n) == Some{h} : Maybe<&2, Bk.Term>},
      {Hp.V.tm(g, x, m, Hp.Fd(3n, m, r), 0n) == Some{tl} : Maybe<&2, Bk.Term>}))) -> G:
  match hc:
    case (+h, (+tl, (+et, _))):
      sbr.no_bs(t, Hp.V.con(h, tl), G, hbs, et, sbr.bs_con(h, tl))

# a cell that reads as a bit (a BS Tup of tag 10 by its form) has the tag 10, not a compact one
def sbr.tg10(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +r: U32, +t: Bk.Term,
  +htm: {Hp.V.tm(1n+g, x, m, r, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +et: {Hp.V.tag(t) == 10 : U32},
  +hbs: {sbr.BS(t) == True{} : Bool}) -> {Hp.Tg(m, r) == 10 : U32}:
  +eo = Equal.trans(U32, Hp.V.tag.of(Hp.Tg(m, r)), Hp.V.tag(t), 10, Hp.view.tag(1n+g, x, m, r, 0n, t, htm), et)
  MvC.cl.vtag_of_10_cases(Hp.Tg(m, r), eo, {Hp.Tg(m, r) == 10 : U32},
    +e => e,
    +e => sbr.no_bs(t, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, r)), Hp.Fd(3n, m, r)), {Hp.Tg(m, r) == 10 : U32}, hbs,
      Pair.snd({Hp.V.word.ok(Hp.Fd(2n, m, r), Hp.Fd(3n, m, r)) == True{} : Bool}, {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, r)), Hp.Fd(3n, m, r)) : Bk.Term},
        Hp.view.word(1n+g, x, m, r, 0n, t, htm, e)),
      sbr.bs_word(U32.to_nat(Hp.Fd(2n, m, r)), Hp.Fd(3n, m, r))),
    +e => sbr.no_bs(t, Hp.V.u32(Hp.Fd(2n, m, r)), {Hp.Tg(m, r) == 10 : U32}, hbs, Hp.view.u32(1n+g, x, m, r, 0n, t, htm, e), sbr.bs_u32(Hp.Fd(2n, m, r))),
    +e => sbr.no_bs(t, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, r))), {Hp.Tg(m, r) == 10 : U32}, hbs, Hp.view.nat(1n+g, x, m, r, 0n, t, htm, e), sbr.bs_nat(U32.to_nat(Hp.Fd(2n, m, r)))),
    +e => sbr.no_conv(g, x, m, r, t, {Hp.Tg(m, r) == 10 : U32}, hbs, Hp.view.con(g, x, m, r, 0n, t, htm, e)))

# BS moves along a cell equality between two reads at the same gas
def sbr.bs_same(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +c2: U32, +v: Bk.Term, +t2: Bk.Term,
  +hv: {Hp.V.tm(g, x, m, c, 0n) == Some{v} : Maybe<&2, Bk.Term>},
  +ht2: {Hp.V.tm(g, x, m, c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>},
  +ec: {c2 == c : U32},
  +hbs: {sbr.BS(t2) == True{} : Bool}) -> {sbr.BS(v) == True{} : Bool}:
  +e1 = Equal.cong(Maybe<&2, Bk.Term>, Bool, z => sbr.MBS(z), Hp.V.tm(g, x, m, c, 0n), Some{v}, hv)
  +e2 = Equal.cong(Maybe<&2, Bk.Term>, Bool, z => sbr.MBS(z), Hp.V.tm(g, x, m, c2, 0n), Some{t2}, ht2)
  +e3 = Equal.cong(U32, Bool, z => sbr.MBS(Hp.V.tm(g, x, m, z, 0n)), c2, c, ec)
  Equal.trans(Bool, sbr.BS(v), sbr.MBS(Hp.V.tm(g, x, m, c, 0n)), True{}, Equal.sym(Bool, sbr.MBS(Hp.V.tm(g, x, m, c, 0n)), sbr.BS(v), e1),
    Equal.trans(Bool, sbr.MBS(Hp.V.tm(g, x, m, c, 0n)), sbr.MBS(Hp.V.tm(g, x, m, c2, 0n)), True{},
      Equal.sym(Bool, sbr.MBS(Hp.V.tm(g, x, m, c2, 0n)), sbr.MBS(Hp.V.tm(g, x, m, c, 0n)), e3),
      Equal.trans(Bool, sbr.MBS(Hp.V.tm(g, x, m, c2, 0n)), sbr.BS(t2), True{}, e2, hbs)))

# a read lifts to more gas
def sbr.lift(+g: Nat, +n: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term, hle: N.Le(g, n),
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.tm(n, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  +dn = Nat.sub(n, g)
  +e = Hp.view.more(g, dn, x, m, c, 0n, t, htm)
  +esum : {Nat.add(g, dn) == n : Nat} = Equal.trans(Nat, Nat.add(g, dn), Nat.add(dn, g), n, Z.add.comm(g, dn), Z.sub.add(n, g, hle))
  (%esum : {Hp.V.tm(_, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; e)

def sbr.mem3(+c: U32, +r: U32, +a: U32, +b: U32, +v: Bk.Term,
  +hm: {K.Mem([r, a, b], c) == True{} : Bool},
  fr: {r == c : U32} -> {sbr.BS(v) == True{} : Bool},
  fa: {a == c : U32} -> {sbr.BS(v) == True{} : Bool},
  fb: {b == c : U32} -> {sbr.BS(v) == True{} : Bool}) -> {sbr.BS(v) == True{} : Bool}:
  K.bool.case(U32.is_eq(r, c), {sbr.BS(v) == True{} : Bool},
    h1 => fr(MvC.cl.u32_eq_ok(r, c, h1)),
    n1 =>
      +hm1 = {(%n1 : {_ || (U32.is_eq(a, c) || (U32.is_eq(b, c) || False{})) == True{} : Bool}; hm) : {U32.is_eq(a, c) || (U32.is_eq(b, c) || False{}) == True{} : Bool}}
      K.bool.case(U32.is_eq(a, c), {sbr.BS(v) == True{} : Bool},
        h2 => fa(MvC.cl.u32_eq_ok(a, c, h2)),
        n2 =>
          +hm2 = {(%n2 : {_ || (U32.is_eq(b, c) || False{}) == True{} : Bool}; hm1) : {U32.is_eq(b, c) || False{} == True{} : Bool}}
          K.bool.case(U32.is_eq(b, c), {sbr.BS(v) == True{} : Bool},
            h3 => fb(MvC.cl.u32_eq_ok(b, c, h3)),
            n3 => K.bool.ff({sbr.BS(v) == True{} : Bool}, (%n3 : {_ || False{} == True{} : Bool}; hm2)))))

# the core: r reads as the bit-shaped Tup T at gas g; a cell c of r's cells that reads as v
# at gas n >= g has BS(v)
def sbr.mem_bs.go(g: Nat, +n: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +r: U32,
  +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +c: U32, +v: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, r, 0n) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}} : Maybe<&2, Bk.Term>},
  +hbs: {sbr.BS(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}) == True{} : Bool},
  hg2: N.Le(2n, g), +hle: N.Le(g, n),
  +hv: {Hp.V.tm(n, x, m, c, 0n) == Some{v} : Maybe<&2, Bk.Term>},
  +hmem: {K.Mem(Hp.V.cells(g, m, r), c) == True{} : Bool}) -> {sbr.BS(v) == True{} : Bool}:
  match g hg2:
    case 0n h:
      Empty.absurd({sbr.BS(v) == True{} : Bool}, h)
    case 1n h:
      Empty.absurd({sbr.BS(v) == True{} : Bool}, N.not_succ_le(1n, h))
    case 2n++f _:
      +T : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}
      +etg = sbr.tg10(1n+f, x, m, r, T, htm, {==}, hbs)
      +ecells = Ret.rt.tp.cells_tag10(2n+f, x, m, r, k1, k2, etg, htm, N.le_add_r(2n, f))
      +hm3 = {(%ecells : {K.Mem(_, c) == True{} : Bool}; hmem) : {K.Mem([r, Hp.Fd(2n, m, r), Hp.Fd(3n, m, r)], c) == True{} : Bool}}
      +ch2 = Hp.Fd(2n, m, r)
      +ch3 = Hp.Fd(3n, m, r)
      +hb2 : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, r)), 1)) == False{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, r), 10, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, r)), 1)) == False{} : Bool}}
      +hb3 : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, r)), 2)) == False{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, r), 10, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, r)), 2)) == False{} : Bool}}
      +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, r), Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(Hp.Tg(m, r))) == True{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, r), 10, etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(_)) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(Hp.Tg(m, r), Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(Hp.Tg(m, r))) == True{} : Bool}}
      +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, r), Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, r))) == True{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, r), 10, etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(_)) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(Hp.Tg(m, r), Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, r))) == True{} : Bool}}
      +e2 : {Hp.V.tm(1n+f, x, m, ch2, 0n) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>} =
        {(%etg :
          {Hp.V.tm(1n+f, x, m, Hp.Fd(2n, m, r), Nat.add(0n, Hs.Tbl.bind(_, 2n))) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>};
          Hp.view.kid(1n+f, x, m, r, 0n, 2n, T, htm, hb2, hd2)) :
          {Hp.V.tm(1n+f, x, m, ch2, 0n) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>}}
      +e3 : {Hp.V.tm(1n+f, x, m, ch3, 0n) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>} =
        {(%etg :
          {Hp.V.tm(1n+f, x, m, Hp.Fd(3n, m, r), Nat.add(0n, Hs.Tbl.bind(_, 3n))) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>};
          Hp.view.kid(1n+f, x, m, r, 0n, 3n, T, htm, hb3, hd3)) :
          {Hp.V.tm(1n+f, x, m, ch3, 0n) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>}}
      +hle1 = N.le_trans(1n+f, 2n+f, n, N.le_succ(1n+f, 1n+f, N.le_refl(1n+f)), hle)
      sbr.mem3(c, r, ch2, ch3, v, hm3,
        er => sbr.bs_same(n, x, m, c, r, v, T, hv, sbr.lift(2n+f, n, x, m, r, T, hle, htm), er, hbs),
        e => sbr.bs_same(n, x, m, c, ch2, v, Bk.Term.Lab{k1}, hv, sbr.lift(1n+f, n, x, m, ch2, Bk.Term.Lab{k1}, hle1, e2), e, {==}),
        e => sbr.bs_same(n, x, m, c, ch3, v, Bk.Term.Lab{k2}, hv, sbr.lift(1n+f, n, x, m, ch3, Bk.Term.Lab{k2}, hle1, e3), e, {==}))

# im <= next, from CgH
def sbr.le_im(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  N.Le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st))):
  +M = Lg.St.cells(st)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(st))
  +hfix = UR.ur.fix(x, meta, nregs, st, L, rs, sp, fs, hh)
  +f1 = SS.ImgOK(x, meta, M)
  +f2 = U32.is_eq(im, Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(im, Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +hf5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7,
    K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9,
      K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)))))
  +hfi_nx = K.bool.and_r(f1 && f2 && f3 && f4, f5, hf5)
  +hf4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, hf5)
  +him_fi = K.bool.and_r(f1 && f2 && f3, f4, hf4)
  N.le_trans(nim, U32.to_nat(Hp.Cx.fi(x)), nnx,
    N.le_trans(nim, 1n+nim, U32.to_nat(Hp.Cx.fi(x)), N.le_succ(nim, nim, N.le_refl(nim)), Z.lt.of(im, Hp.Cx.fi(x), him_fi)),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx))


def sbr.mem_bs.r(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +R: U32, +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), R, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}) == True{} : Bool},
  +hbs: {sbr.BS(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}) == True{} : Bool},
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +hm: {K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), R), c) == True{} : Bool}) ->
  {sbr.BS(v) == True{} : Bool}:
  +T : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}
  +M = Lg.St.cells(st)
  +Sm = VM.StripCells(M)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(st))
  +a1 = Hp.Fl(M, R, Mc.F.static())
  +a2 = Hp.V.is(SS.V.tm(nim, x, meta, M, R, 0n), T)
  +a3 = Hp.ImgOK.within(Hp.V.cells(nim, M, R), x)
  +hvis0 = K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, hat))
  +etm0 = WK.wk.v_is_some(SS.V.tm(nim, x, meta, M, R, 0n), T, hvis0)
  +htmR = WK.wk.v_is_some(Hp.V.tm(nim, x, Sm, R, 0n), T, VM.vm.v_tm.to_strip_is(nim, x, meta, M, R, 0n, T, mp, hvis0))
  +hv1 = K.bool.and_l(Hp.V.is(SS.V.tm(nnx, x, meta, M, c, 0n), v), Hp.V.rc(nnx, M, c, 0n), hv)
  +hvS = WK.wk.v_is_some(Hp.V.tm(nnx, x, Sm, c, 0n), v, VM.vm.v_tm.to_strip_is(nnx, x, meta, M, c, 0n, v, mp, hv1))
  +hle = sbr.le_im(x, meta, nregs, st, L, rs, sp, fs, hh)
  +dn = Nat.sub(nnx, nim)
  +esum = Equal.trans(Nat, Nat.add(nim, dn), Nat.add(dn, nim), nnx, Z.add.comm(nim, dn), Z.sub.add(nnx, nim, hle))
  +esums = Equal.sym(Nat, Nat.add(nim, dn), nnx, esum)
  +ecells = Equal.trans(List<&2, U32>, Hp.V.cells(nnx, M, R), Hp.V.cells(Nat.add(nim, dn), M, R), Hp.V.cells(nim, M, R),
    Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, M, R), nnx, Nat.add(nim, dn), esums),
    SIR.sir.cells(nim, dn, x, meta, M, R, T, etm0, {==}))
  +ecS = Equal.trans(List<&2, U32>, Hp.V.cells(nnx, M, R), Hp.V.cells(nim, M, R), Hp.V.cells(nim, Sm, R), ecells,
    Equal.sym(List<&2, U32>, Hp.V.cells(nim, Sm, R), Hp.V.cells(nim, M, R), VM.vm.strip_v_cells(nim, M, R)))
  +hmS = {(%ecS : {K.Mem(_, c) == True{} : Bool}; hm) : {K.Mem(Hp.V.cells(nim, Sm, R), c) == True{} : Bool}}
  +h2 = N.le_trans(2n, 307n, nim, N.le_add_r(2n, 305n), Z.le.of(307, im, sbr.h307(x, meta, nregs, st, L, rs, sp, fs, hh)))
  sbr.mem_bs.go(nim, nnx, x, Sm, R, k1, k2, c, v, htmR, hbs, h2, hle, hvS, hmS)

# a cell of a bit root's cells (at the state's gas) that holds v has BS(v)
def sbr.mem_bs(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, b: Bool, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +hv: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +hm: {K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Bool.pick(U32, b, Mc.I.true(), Mc.I.false())), c) == True{} : Bool}) ->
  {sbr.BS(v) == True{} : Bool}:
  match b:
    case True{}:
      sbr.mem_bs.r(x, meta, nregs, st, L, rs, sp, fs, Mc.I.true(), Pg.Program.name.true(), Pg.Program.name.unit(), c, v, hh, mp,
        K.bool.and_l(SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.true(), Pg.Program.bit(True{})),
          SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.false(), Pg.Program.bit(False{})),
          sbr.at(x, meta, nregs, st, L, rs, sp, fs, hh)), {==}, hv, hm)
    case False{}:
      sbr.mem_bs.r(x, meta, nregs, st, L, rs, sp, fs, Mc.I.false(), Pg.Program.name.false(), Pg.Program.name.unit(), c, v, hh, mp,
        K.bool.and_r(SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.true(), Pg.Program.bit(True{})),
          SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.I.false(), Pg.Program.bit(False{})),
          sbr.at(x, meta, nregs, st, L, rs, sp, fs, hh)), {==}, hv, hm)

# 1 <= next, from CgH
def sbr.le1(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  N.Le(1n, U32.to_nat(Lg.St.next(st))):
  +nim = U32.to_nat(Hp.Cx.im(x))
  N.le_trans(1n, nim, U32.to_nat(Lg.St.next(st)),
    N.le_trans(1n, 307n, nim, N.le_add_r(1n, 306n), Z.le.of(307, Hp.Cx.im(x), sbr.h307(x, meta, nregs, st, L, rs, sp, fs, hh))),
    sbr.le_im(x, meta, nregs, st, L, rs, sp, fs, hh))
