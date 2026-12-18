# compiler: the exit statement Cg.stuck (owned items and params dropped, status 3)
# ===============================================================================
#
# stx.stuck: from a frame whose roots are the owned items, then the params, then
# rs_caller, Cg.stuck(ar, owned) frees the owned items and the params and sets
# st = 3 and cont = 0. Only rs_caller stays as roots. The post's last part has
# the heap shape of sem_tree's TreePost.of code 3.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_vm.bend as VM
import ./sem_wire_vm.bend as WR

# Types
# -----

# A copyable DecSS premise (a Data box around the function)
type stx.DBox<+extra: List<&2, Cr.Cir.Func>> is Type:
  stx.DBox{fn: SE.DecSS(extra)}

# Functions
# ---------

def stx.dfn(+extra: List<&2, Cr.Cir.Func>, -b: stx.DBox<extra>) -> SE.DecSS(extra):
  WR.wr.dec_ssb(extra)

def stx.decs(n: Nat, +extra: List<&2, Cr.Cir.Func>, -b: stx.DBox<extra>) -> SE.DecSSs(n, extra):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (stx.dfn(extra, b), stx.decs(p, extra, b))

# The post of Cg.stuck: frame kept, st = 3, and the heap shape of TreePost.of code 3
def stx.Post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +st: Cr.Cir.State,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State) -> Type:
  {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  {Lg.St.reg(st2, Cg.Cg.r.st(ar)) == 3 : U32} &
  &L2:List<&2, U32> ->
    {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
      SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
      SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}

def stx.sets(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ar: Nat,
  +st: Cr.Cir.State, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s3: Cr.Cir.State, +L3: List<&2, U32>,
  +hcg3: {SS.CgH(x, meta, nregs, s3, L3, rs_caller, sp, fs, []) == True{} : Bool},
  hacc3: SE.se.DecAcc(x, meta, st, s3, L3, bd),
  +hreg3: {Lg.St.regs(s3) == Lg.St.regs(st) : List<&2, U32>},
  +har_st: {Nat.is_le(Cg.Cg.r.first(ar), Lg.St.nregs(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s3,
    st2 => stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2)):
  (+hsa, +hm) = hacc3
  +hsf = K.bool.and_l(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa)
  +hag = K.bool.and_r(SS.SameFixed(st, s3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s3)), hsa)
  +en3 : {Lg.St.nregs(s3) == Lg.St.nregs(st) : Nat} =
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s3), Lg.St.regs(st), hreg3)
  +hst_lt0 : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(st), SE.se.nat_lt_add7(ar), har_st)
  +hct_lt0 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(Cg.Cg.r.cont(ar), Cg.Cg.r.first(ar), Lg.St.nregs(st), SE.se.nat_lt_cont(ar), har_st)
  +hst_lt : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(s3)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(st), en3) : {Nat.is_lt(Cg.Cg.r.st(ar), _) == True{} : Bool}
    hst_lt0
  +hct_lt3 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s3)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s3), Lg.St.nregs(st), en3) : {Nat.is_lt(Cg.Cg.r.cont(ar), _) == True{} : Bool}
    hct_lt0
  +s4 : Cr.Cir.State = Lg.St.set(s3, Cg.Cg.r.st(ar), 3)
  +en4 : {Lg.St.nregs(s4) == Lg.St.nregs(s3) : Nat} = SE.se.rv.st_set_nregs(s3, Cg.Cg.r.st(ar), 3)
  +hct_lt4 : {Nat.is_lt(Cg.Cg.r.cont(ar), Lg.St.nregs(s4)) == True{} : Bool} =
    %Equal.sym(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), en4) : {Nat.is_lt(Cg.Cg.r.cont(ar), _) == True{} : Bool}
    hct_lt3
  +s5 : Cr.Cir.State = Lg.St.set(s4, Cg.Cg.r.cont(ar), 0)
  +hlt_a2 : {Nat.is_lt(ar, 2n+ar) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ar, 2n+ar, SE.se.nat_le_add_l(1n, 1n+ar))
  +hne : {Nat.is_eq(Cg.Cg.r.cont(ar), Cg.Cg.r.st(ar)) == False{} : Bool} = SE.se.nat_ne_gt(2n+ar, ar, hlt_a2)
  +e_st5 : {Lg.St.reg(s5, Cg.Cg.r.st(ar)) == 3 : U32} =
    Equal.trans(U32, Lg.St.reg(s5, Cg.Cg.r.st(ar)), Lg.St.reg(s4, Cg.Cg.r.st(ar)), 3,
      SE.se.tr.st_set_reg_miss(s4, Cg.Cg.r.cont(ar), Cg.Cg.r.st(ar), 0, hne),
      SE.se.tr.st_set_reg_hit(s3, Cg.Cg.r.st(ar), 3, hst_lt))
  +e_ct5 : {Lg.St.reg(s5, Cg.Cg.r.cont(ar)) == 0 : U32} = SE.se.tr.st_set_reg_hit(s4, Cg.Cg.r.cont(ar), 0, hct_lt4)
  +g2 : {U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(s5, Cg.Cg.r.cont(ar)), 0, e_ct5) : {U32.is_zero(_) == True{} : Bool}
    {==}
  +g4 : {SS.CgH(x, meta, nregs, s5, L3, rs_caller, sp, fs, []) == True{} : Bool} =
    SE.se.tr.cgh_set(x, meta, nregs, s4, Cg.Cg.r.cont(ar), 0, L3, rs_caller, sp, fs, [],
      SE.se.tr.cgh_set(x, meta, nregs, s3, Cg.Cg.r.st(ar), 3, L3, rs_caller, sp, fs, [], hcg3))
  +g5 : {SS.MemOk(x, st, s5, L3, bd) == True{} : Bool} =
    SE.se.tr.memok_set_r(x, st, s4, Cg.Cg.r.cont(ar), 0, L3, bd, SE.se.tr.memok_set_r(x, st, s3, Cg.Cg.r.st(ar), 3, L3, bd, hm))
  +sfa = K.bool.and_i(SS.SameFixed(st, s5), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s5)),
    SE.se.tr.same_fixed_set_r(st, s4, Cg.Cg.r.cont(ar), 0, SE.se.tr.same_fixed_set_r(st, s3, Cg.Cg.r.st(ar), 3, hsf)),
    SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), s4, Cg.Cg.r.cont(ar), 0,
      SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), s3, Cg.Cg.r.st(ar), 3, hag)))
  +bB = U32.is_zero(Lg.St.reg(s5, Cg.Cg.r.cont(ar)))
  +bD = SS.CgH(x, meta, nregs, s5, L3, rs_caller, sp, fs, [])
  +bE = SS.MemOk(x, st, s5, L3, bd)
  +right = K.bool.and_i(bB && bD, bE, K.bool.and_i(bB, bD, g2, g4), g5)
  Qp : Cr.Cir.State -> Type = st2 => stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2)
  q5 : Qp(s5) = (sfa, (e_st5, (L3, right)))
  exNop = SE.se.exec.nop(x, bd, R.Funcs(extra), s5, Qp, q5)
  exCt = SE.se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.cont(ar), Mc.M.c(0), s4, 0,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s, Qp), {==}, hct_lt4, exNop)
  exCtS = SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0)), Mc.M.do([]), s4, Qp, exCt)
  exSt = SE.se.exec.set(x, bd, R.Funcs(extra), Cg.Cg.r.st(ar), Mc.M.c(3), s3, 3,
    s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s, Qp), {==}, hst_lt, exCtS)
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)),
    Mc.M.do([Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))]), s3, Qp, exSt)

# Cg.stuck(ar, owned), owned = the owned items' registers
def stx.stuck(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +ar: Nat, +qm: U32, +nr: Nat, +owned: List<&2, Nat>,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hnr: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hvm: {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  -hd: stx.DBox<extra>) ->
  SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, owned), st,
    st2 => stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2)):
  Qp : Cr.Cir.State -> Type = st2 => stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2)
  +rs0 : List<&2, Hp.Rt> =
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, hh)
  +har_n = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, har, hnr)
  +har_st = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st), har_n, hn)
  +hos2 = SE.se.owned_ok.weaken(ar, nr, nregs, os, hnr, hos)
  +hin_os = SE.se.da.lt_of_range(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs, Lg.St.nregs(st),
    K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs), hos2), hn)
  +hpl = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, qm, 0n), hpo))
  +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
    SE.se.same_fixed.refl(st), SE.se.op.img_agree_refl(x, Lg.St.cells(st)))
  +tail : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)
  hacc0 : SE.se.DecAcc(x, meta, st, st, L, bd) = (hsa, hmem)
  +rest2 : Cr.Cir.Stmt = Mc.M.do([Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])
  +rest1 : Cr.Cir.Stmt = Mc.M.do([Cg.Cg.dec_params(ar), Mc.M.set(Cg.Cg.r.st(ar), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(ar), Mc.M.c(0))])
  +hst_lt0 : {Nat.is_lt(ar, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(ar, Cg.Cg.r.first(ar), Lg.St.nregs(st), SE.se.nat_lt_add7(ar), har_st)
  +hlen_le : {Nat.is_le(List.length(&2, El.Arg, p_args), Lg.St.nregs(st)) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, hpl) : {Nat.is_le(_, Lg.St.nregs(st)) == True{} : Bool}
    SE.se.nat_le_of_lt(ar, Lg.St.nregs(st), hst_lt0)
  hdo : SE.DecSSs(List.length(&2, SS.OwnItem, os), extra) = stx.decs(List.length(&2, SS.OwnItem, os), extra, hd)
  hdp2 : SE.DecSSs(List.length(&2, El.Arg, p_args), extra) = stx.decs(List.length(&2, El.Arg, p_args), extra, hd)
  +hvm12 = K.bool.and_l(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)), Hp.ImgOK.cg(x, Lg.St.cells(st)), hvm)
  +hic0 = K.bool.and_r(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)), Hp.ImgOK.cg(x, Lg.St.cells(st)), hvm)
  +mp : VM.MetaPrimOk(x, meta) = K.bool.and_l(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(st)), hvm12)
  +rm0 : VM.RefMetaOk(x, meta, Lg.St.cells(st)) = K.bool.and_r(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(st)), hvm12)
  ownEx = SE.se.da.own(os, x, meta, extra, nregs, st, st, L, tail, sp, fs, bd, hh, hacc0, mp, rm0, hic0, {==}, hin_os, hdo, rest1, Qp,
    +s => +L2 => +hcg => hacc2 => +hreg2 =>
      paramsEx = SE.se.da.params(List.length(&2, El.Arg, p_args), x, meta, extra, nregs, st, s, L2, p_args, {==},
        rs_caller, sp, fs, bd, hcg, hacc2, mp, rm0, hic0, hreg2, hlen_le, hdp2, rest2, Qp,
        +s3 => +L3 => +hcg3 => hacc3 => +hreg3 =>
          stx.sets(x, meta, extra, nregs, ar, st, rs_caller, sp, fs, bd, s3, L3, hcg3, hacc3, hreg3, har_st))
      castEx = SE.se.exec.decparams_cast(x, bd, extra, s, List.length(&2, El.Arg, p_args), ar, hpl,
        s1 => SS.Exec(x, bd, R.Funcs(extra), rest2, s1, Qp), paramsEx)
      SE.se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_params(ar), rest2, s, Qp, castEx))
  bodyEx = SE.se.exec.seq(x, bd, R.Funcs(extra), Cg.Cg.dec_list(SS.OwnItems.regs(os)), rest1, st, Qp, ownEx)
  %eo : SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, _), st, Qp)
  bodyEx
