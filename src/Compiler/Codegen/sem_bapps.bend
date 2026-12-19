# compiler: fill of sem_expr's se.op.build_apps_ret
# =================================================
#
# set dst := head; one App node over dst and the one live arg; then ret_eval.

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
import ./sem_vm.bend as VM
import ./sem_expr.bend as SE
import ./sem_tree_makeapp.bend as SMA

# Functions
# ---------

def ba.cells_set(st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Lg.St.cells(Lg.St.set(st, r, v)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# dst != r from K.Has([r], dst) == False
def ba.ne(+dst: Nat, +r: Nat, +h: {K.Has([r], dst) == False{} : Bool}) -> {Nat.is_eq(dst, r) == False{} : Bool}:
  K.bool.case(Nat.is_eq(dst, r), {Nat.is_eq(dst, r) == False{} : Bool},
    +eq =>
      +e2 : {Nat.is_eq(r, dst) == True{} : Bool} = Equal.trans(Bool, Nat.is_eq(r, dst), Nat.is_eq(dst, r), True{}, K.nat.is_eq_sym(r, dst), eq)
      K.bool.tf({Nat.is_eq(dst, r) == False{} : Bool}, (%e2 : {Bool.or(_, False{}) == False{} : Bool}; h)),
    +hf => hf)

# the one-arg case
def ba.one(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +qm: U32, +uses_loop: Bool, +loop_in: Bool, +dst: Nat,
  +head_e: Cr.Cir.Expr, +head_t: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +r: Nat, +v: Bk.Term,
  +target: Bk.Term, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hc: U32,
  +he: {Cr.Cir.eval.in(True{}, head_e, st) == Some{hc} : Maybe<&2, U32>},
  +hh0: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{hc, 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st, r), 0n, v},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  hs: Or(SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.App{q, head_t, v}, bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), Bk.Term.App{q, head_t, v})),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hd1: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hdn: {Nat.is_lt(dst, nregs) == True{} : Bool},
  +hrn: {Nat.is_lt(r, nregs) == True{} : Bool},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  hroom: SE.BdRoom(x, 1n, L, bd),
  hdo: SE.DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: SE.DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(dst, head_e), Cg.Cg.build_apps_regs([Cg.Cg.Arg{q, a}], [r], dst), Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst)]), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  +F = R.Funcs(extra)
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +own = SS.OwnItems.regs(os)
  +u : Bk.Term = Bk.Term.App{q, head_t, v}
  +st1 = Lg.St.set(st, dst, hc)
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +RET = Cg.Cg.ret_eval(ar, own, dst)
  Q : Cr.Cir.State -> Type = st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)
  Q1 : Cr.Cir.State -> Type = s => SS.Exec(x, bd, F, Mc.M.do([RET]), s, Q)
  +MK = Mc.M.make(dst, Mc.M.or(Mc.M.c(U32.or(Mc.T.app(), U32.shln(Mc.Img.quan(q), 6n))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(dst)), Mc.M.fv(Mc.M.g(r))), Mc.M.c(13))), Mc.M.g(dst), Mc.M.g(r))
  +A0 = R.Alloc.cell(st1)
  +hn0 = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{hc, 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st, r), 0n, v}, RR}}, sp, fs, hh0)
  +hdst0 : {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(st), hdn, hn0)
  +hc1 = SE.se.tr.cgh_set(x, meta, nregs, st, dst, hc, L, Con{Hp.Rt{hc, 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st, r), 0n, v}, RR}}, sp, fs, [], hh0)
  +hn1 = SE.se.op.cgh_nregs(x, meta, nregs, st1, L, Con{Hp.Rt{hc, 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st, r), 0n, v}, RR}}, sp, fs, hc1)
  +hd_1 : {Nat.is_lt(dst, Lg.St.nregs(st1)) == True{} : Bool} = SE.se.nat_lt_via(dst, nregs, Lg.St.nregs(st1), hdn, hn1)
  +hr_1 : {Nat.is_lt(r, Lg.St.nregs(st1)) == True{} : Bool} = SE.se.nat_lt_via(r, nregs, Lg.St.nregs(st1), hrn, hn1)
  +erd : {Lg.St.reg(st1, dst) == hc : U32} = SE.se.tr.st_set_reg_hit(st, dst, hc, hdst0)
  +err : {Lg.St.reg(st1, r) == Lg.St.reg(st, r) : U32} = SE.se.tr.st_set_reg_miss(st, dst, r, hc, hne)
  +hc2 : {SS.CgH(x, meta, nregs, st1, L,
      Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st1, r), 0n, v}, RR}}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st1, dst), hc, erd) : {SS.CgH(x, meta, nregs, st1, L,
      Con{Hp.Rt{_, 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st1, r), 0n, v}, RR}}, sp, fs, []) == True{} : Bool}
    %Equal.sym(U32, Lg.St.reg(st1, r), Lg.St.reg(st, r), err) : {SS.CgH(x, meta, nregs, st1, L,
      Con{Hp.Rt{hc, 0n, head_t}, Con{Hp.Rt{_, 0n, v}, RR}}, sp, fs, []) == True{} : Bool}
    hc1
  +ecs = ba.cells_set(st, dst, hc)
  +rm1 : VM.RefMetaOk(x, meta, Lg.St.cells(st1)) =
    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st1), Lg.St.cells(st), ecs) : VM.RefMetaOk(x, meta, _); rm)
  +hic1 : {Hp.ImgOK.cg(x, Lg.St.cells(st1)) == True{} : Bool} =
    (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st1), Lg.St.cells(st), ecs) : {Hp.ImgOK.cg(x, _) == True{} : Bool}; hic)
  +hfirst : {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool} =
    SE.se.nat_le_trans(Cg.Cg.r.first(ar), dst, nregs, hd1, SE.se.nat_le_of_lt(dst, nregs, hdn))
  +har_le : {Nat.is_le(ar, nregs) == True{} : Bool} =
    SE.se.nat_le_trans(ar, Cg.Cg.r.first(ar), nregs, SE.se.nat_le_add_l(7n, ar), hfirst)
  +epar_eq = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpar_len)
  +hlep : {Nat.is_le(List.length(&2, El.Arg, p_args), nregs) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar_eq) : {Nat.is_le(_, nregs) == True{} : Bool}; har_le)
  +hdisjp = SE.se.disj_range_of_dst(ar, dst, List.length(&2, El.Arg, p_args), 0n,
    (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar_eq) : {Nat.is_le(_, ar) == True{} : Bool}; SE.se.nat_le_refl(ar)),
    hd1)
  +hin_os = K.bool.and_r(SS.RegsNodup(own), SS.RegsInRange(own, Cg.Cg.r.first(ar), nregs), hos)
  +hdisjo = SE.se.disj_list_of_dst(own, ar, nregs, dst, hin_os, hdst_os)
  +hfb01 = SE.se.frame_below.set(st, dst, hc, nregs, ws,
    K.bool.or_l(Nat.is_eq(dst, dst), K.Has(SS.Scratch(ar), dst), K.nat.is_eq_refl(dst)))
  +ep01 : {SS.ParamRts(st1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} =
    SE.se.param_rts.frame.go(p_args, 0n, st, st1, nregs, ws, hfb01, hlep, hdisjp)
  +eo01 : {SS.OwnItems.rts(st1, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>} =
    SE.se.own_rts.frame(os, st, st1, ar, nregs, ws, hfb01, hin_os, hdisjo)
  +hm01 = SE.se.tr.memok_set_r(x, st, st, dst, hc, L, bd, hmem)
  +hsf01 = SE.se.tr.same_fixed_set_r(st, st, dst, hc, SE.se.same_fixed.refl(st))
  +hag01 = SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), st, dst, hc, SE.se.op.img_agree_refl(x, Lg.St.cells(st)))
  +hfa01 = K.bool.and_i(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hsf01, hag01)
  tot = SMA.sma.make_q(extra, x, meta, nregs, st1, L, RR, sp, fs, dst, r, q, head_t, v, mp, rm1, hic1, hd_1, hr_1, hc2)
  SE.se.mk.room2_k(x, 1n, L, bd, hroom,
    SS.Exec(x, bd, F, Mc.M.do([Mc.M.set(dst, head_e), Cr.Cir.Stmt.seq{MK, Mc.M.nop()}, RET]), st, Q),
    hr1 => hr2 =>
    P2 : Cr.Cir.State -> Type = s2 => SE.MakePost(x, meta, nregs, st1, L, RR, sp, fs, dst, 0, 0, 0, u, A0, s2)
    ex_mk = SE.se.exec.of_tot(x, bd, F, MK, st1, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), P2,
      SE.se.mk.bdle(x, L, bd, hr1), tot)
    ex_mk2 : SS.Exec(x, bd, F, MK, st1, s2 => SS.Exec(x, bd, F, Mc.M.nop(), s2, Q1)) =
      SE.se.exec.wk(x, bd, F, MK, st1, P2, s2 => SS.Exec(x, bd, F, Mc.M.nop(), s2, Q1),
        +s2 => mk0 => SE.se.mk.tt_k(SE.MakeB(x, meta, nregs, st1, L, RR, sp, fs, dst, 0, 0, 0, u, A0, s2), mk0,
          SS.Exec(x, bd, F, Mc.M.nop(), s2, Q1), +mk1 => +_ =>
          +c1 = SS.CgH(x, meta, nregs, s2, Con{A0, L}, Con{Hp.Rt{A0, 0n, u}, RR}, sp, fs, [])
          +c2 = SS.SameFixed(st1, s2)
          +c3 = I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(s2))
          +c4 = Lg.St.kept(st1, s2, [dst])
          +c5 = U32.is_eq(Lg.St.reg(s2, dst), A0)
          +c6 = Nat.is_le(R.Stat(s2), R.Stat(st1))
          +c7 = R.Hw(st1, s2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
          +ck8 = SS.Kept(st1, s2, RR)
          +mk1_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mk1)
          +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mk1_k)
          +hw1 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mk1_k)
          +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
          +hst1 = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
          +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
          +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
          +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
          +hk1 = K.bool.and_r(c1 && c2 && c3, c4, g4)
          +g2 = K.bool.and_l(c1 && c2, c3, g3)
          +hag1 = K.bool.and_r(c1 && c2, c3, g3)
          +hcg1 = K.bool.and_l(c1, c2, g2)
          +hsf1 = K.bool.and_r(c1, c2, g2)
          +hm12 = SE.se.mk.memok(x, st1, s2, L, A0, bd, hr2, hst1, hw1)
          +hmem2 = SE.se.mem_ok_self(x, st1, s2, Con{A0, L}, bd, hm12)
          +hfa12 = K.bool.and_i(c2, c3, hsf1, hag1)
          +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(s2), [dst], 0n), U32.is_le(Lg.St.next(st1), Lg.St.next(s2)), hk1)
          +hfb12 = K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st1), Lg.St.regs(s2), nregs, ws, 0n), SS.SameFixed(st1, s2),
            SE.se.mk.rkb(Lg.St.regs(st1), Lg.St.regs(s2), nregs, dst, SS.Scratch(ar), 0n, hkr), hsf1)
          +ep12 : {SS.ParamRts(s2, p_args) == SS.ParamRts(st1, p_args) : List<&2, Hp.Rt>} =
            SE.se.param_rts.frame.go(p_args, 0n, st1, s2, nregs, ws, hfb12, hlep, hdisjp)
          +eo12 : {SS.OwnItems.rts(s2, os) == SS.OwnItems.rts(st1, os) : List<&2, Hp.Rt>} =
            SE.se.own_rts.frame(os, st1, s2, ar, nregs, ws, hfb12, hin_os, hdisjo)
          +ep02 = Equal.trans(List<&2, Hp.Rt>, SS.ParamRts(s2, p_args), SS.ParamRts(st1, p_args), SS.ParamRts(st, p_args), ep12, ep01)
          +eo02 = Equal.trans(List<&2, Hp.Rt>, SS.OwnItems.rts(s2, os), SS.OwnItems.rts(st1, os), SS.OwnItems.rts(st, os), eo12, eo01)
          +erd2 = SE.se.u32_eq_ok(Lg.St.reg(s2, dst), A0, hrd)
          +hh2 : {SS.CgH(x, meta, nregs, s2, Con{A0, L},
              Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, u},
                List.append(&2, Hp.Rt, SS.OwnItems.rts(s2, os), List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller))},
              sp, fs, []) == True{} : Bool} =
            %Equal.sym(List<&2, Hp.Rt>, SS.OwnItems.rts(s2, os), SS.OwnItems.rts(st, os), eo02) : {SS.CgH(x, meta, nregs, s2, Con{A0, L},
              Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, u},
                List.append(&2, Hp.Rt, _, List.append(&2, Hp.Rt, SS.ParamRts(s2, p_args), rs_caller))},
              sp, fs, []) == True{} : Bool}
            %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(s2, p_args), SS.ParamRts(st, p_args), ep02) : {SS.CgH(x, meta, nregs, s2, Con{A0, L},
              Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, u},
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, _, rs_caller))},
              sp, fs, []) == True{} : Bool}
            %Equal.sym(U32, Lg.St.reg(s2, dst), A0, erd2) : {SS.CgH(x, meta, nregs, s2, Con{A0, L},
              Con{Hp.Rt{_, 0n, u}, RR}, sp, fs, []) == True{} : Bool}
            hcg1
          SE.se.exec.nop(x, bd, F, s2, Q1,
            SE.se.g.move(x, meta, Lg.St.cells(st1), Lg.St.cells(s2), rm1, hic1, hag1, SS.Exec(x, bd, F, Mc.M.do([RET]), s2, Q), +rm2 => +hic2 =>
              SE.se.exec.seq(x, bd, F, RET, Mc.M.nop(), s2, Q,
                SE.se.exec.wk(x, bd, F, RET, s2,
                  st3 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, s2, p_args, rs_caller, sp, fs, target, bd, st3),
                  st3 => SS.Exec(x, bd, F, Mc.M.nop(), st3, Q),
                  +st3 => tp => SE.se.exec.nop(x, bd, F, st3, Q,
                    SE.se.finish_val.tail_compose(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, st1, L,
                      p_args, rs_caller, sp, fs, target, bd, hfa01, SE.se.kept.set(st, dst, hc, rs_caller), SE.se.rts.app_r(SS.ParamRts(st, p_args), rs_caller, x, meta, st, SE.se.rts.app_r(Con{Hp.Rt{hc, 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st, r), 0n, v}, SS.OwnItems.rts(st, os)}}, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), x, meta, st, SE.se.cgh.rts(x, meta, nregs, st, L, Con{Hp.Rt{hc, 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st, r), 0n, v}, RR}}, sp, fs, [], hh0))), hm01, ep01, st3,
                      SE.se.finish_val.tail_compose(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st1, s2, Con{A0, L},
                        p_args, rs_caller, sp, fs, target, bd, hfa12, SE.se.kept.app_r(st1, s2, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st1, s2, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mk1))), SE.se.rts.app_r(SS.ParamRts(st, p_args), rs_caller, x, meta, st1, SE.se.rts.app_r(Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st1, r), 0n, v}, SS.OwnItems.rts(st, os)}}, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), x, meta, st1, SE.se.cgh.rts(x, meta, nregs, st1, L, Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, head_t}, Con{Hp.Rt{Lg.St.reg(st1, r), 0n, v}, RR}}, sp, fs, [], hc2))), hm12, ep12, st3, tp))),
                  SE.se.op.ret_eval(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, u, target, s2, Con{A0, L}, os,
                    p_args, rs_caller, sp, fs, bd, hdn, hfirst, hpar_len, hos, hh2, hs, hmem2, hdo, hdp, mp, rm2, hic2)))))),
        ex_mk)
    SE.se.exec.seq(x, bd, F, Mc.M.set(dst, head_e), Mc.M.do([Cr.Cir.Stmt.seq{MK, Mc.M.nop()}, RET]), st, Q,
      SE.se.exec.set(x, bd, F, dst, head_e, st, hc, s1 => SS.Exec(x, bd, F, Mc.M.do([Cr.Cir.Stmt.seq{MK, Mc.M.nop()}, RET]), s1, Q),
        he, hdst0,
        SE.se.exec.seq(x, bd, F, Cr.Cir.Stmt.seq{MK, Mc.M.nop()}, Mc.M.do([RET]), st1, Q,
          SE.se.exec.seq(x, bd, F, MK, Mc.M.nop(), st1, Q1, ex_mk2)))))

# the law's goal, at given args / rs
def ba.Goal(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +qm: U32, +uses_loop: Bool, +loop_in: Bool, +dst: Nat,
  +head_e: Cr.Cir.Expr, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>,
  +target: Bk.Term, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound) -> Type:
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(dst, head_e), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst)]), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2))

# split args / rs / vargs into the one-arg case
def ba.main(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +qm: U32, +uses_loop: Bool, +loop_in: Bool, +dst: Nat,
  +head_e: Cr.Cir.Expr, +head_t: Bk.Term, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +vargs: List<&2, El.Arg>,
  +target: Bk.Term, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hc: U32,
  +he: {Cr.Cir.eval.in(True{}, head_e, st) == Some{hc} : Maybe<&2, U32>},
  +hh0: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{hc, 0n, head_t},
      List.append(&2, Hp.Rt, SS.ArgsRts(st, rs, vargs),
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)))},
    sp, fs, []) == True{} : Bool},
  hs: Or(SS.Steps0B(Hp.Cx.ds(x), target, El.Term.spine(vargs, head_t), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), El.Term.spine(vargs, head_t))),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hone: {Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && Nat.is_eq(List.length(&2, Nat, rs), 1n) &&
    SS.ValArgsOk(Hp.Cx.ds(x), args, vargs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs) &&
    SS.RegsInRange(rs, Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hdst_rs: {K.Has(rs, dst) == False{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  hroom: SE.BdRoom(x, 1n, L, bd),
  hdo: SE.DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: SE.DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(dst, head_e), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst)]), st,
    st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, uses_loop, loop_in, st, p_args, rs_caller, sp, fs, target, bd, st2)):
  match args:
    case Nil{}:
      K.bool.ff(ba.Goal(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, Nil{}, rs, target, st, os, p_args, rs_caller, sp, fs, bd), hone)
    case Con{Cg.Cg.Arg{q1, a}, arest}:
      match arest:
        case Con{a2, a3}:
          K.bool.ff(ba.Goal(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, Con{Cg.Cg.Arg{q1, a}, Con{a2, a3}}, rs, target, st, os, p_args, rs_caller, sp, fs, bd), hone)
        case Nil{}:
          match rs:
            case Nil{}:
              K.bool.ff(ba.Goal(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, [Cg.Cg.Arg{q1, a}], Nil{}, target, st, os, p_args, rs_caller, sp, fs, bd), hone)
            case Con{r, rrest}:
              match rrest:
                case Con{r2, r3}:
                  K.bool.ff(ba.Goal(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, [Cg.Cg.Arg{q1, a}], Con{r, Con{r2, r3}}, target, st, os, p_args, rs_caller, sp, fs, bd), hone)
                case Nil{}:
                  match vargs:
                    case Nil{}:
                      K.bool.ff(ba.Goal(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, [Cg.Cg.Arg{q1, a}], [r], target, st, os, p_args, rs_caller, sp, fs, bd), hone)
                    case Con{El.Arg{q2, v}, vrest}:
                      match vrest:
                        case Con{_, _}:
                          K.bool.ff(ba.Goal(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, [Cg.Cg.Arg{q1, a}], [r], target, st, os, p_args, rs_caller, sp, fs, bd), K.bool.and_r(C.Quan.is_eq(q1, q2) && (Bool.not(El.Quan.live(q1)) || El.Eval.vals(Hp.Cx.ds(x), v, False{})),
                            SS.ValArgsOk(Hp.Cx.ds(x), Nil{}, vrest), hone))
                        case Nil{}:
                          +hq = K.bool.and_l(C.Quan.is_eq(q1, q2), Bool.not(El.Quan.live(q1)) || El.Eval.vals(Hp.Cx.ds(x), v, False{}),
                            K.bool.and_l(C.Quan.is_eq(q1, q2) && (Bool.not(El.Quan.live(q1)) || El.Eval.vals(Hp.Cx.ds(x), v, False{})), True{}, hone))
                          +eq12 = SE.se.quan_is_eq_ok(q1, q2, hq)
                          +hd12 = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs), SS.RegsInRange([r], Cg.Cg.r.first(ar), nregs), hregs)
                          +hrir = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), dst) && Nat.is_lt(dst, nregs), SS.RegsInRange([r], Cg.Cg.r.first(ar), nregs), hregs)
                          +hd1 = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), dst), Nat.is_lt(dst, nregs), hd12)
                          +hdn = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), dst), Nat.is_lt(dst, nregs), hd12)
                          +hr12 = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nregs), True{}, hrir)
                          +hrn = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nregs), hr12)
                          hs1 : Or(SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.App{q1, head_t, v}, bd),
                              SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), Bk.Term.App{q1, head_t, v})) =
                            (%Equal.sym(Bk.Quan, q1, q2, eq12) : Or(SS.Steps0B(Hp.Cx.ds(x), target, Bk.Term.App{_, head_t, v}, bd),
                              SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), Bk.Term.App{_, head_t, v})); hs)
                          ba.one(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, head_t, q1, a, r, v,
                            target, st, L, os, p_args, rs_caller, sp, fs, bd, hc, he, hh0, hs1, hmem, hd1, hdn, hrn,
                            ba.ne(dst, r, hdst_rs), hdst_os, hpar_len, hos, hroom, hdo, hdp, mp, rm, hic)

# Fills
# -----

def SE.se.op.build_apps_ret(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, head_t, args, rs, vargs,
  target, st, L, os, p_args, rs_caller, sp, fs, bd, hhead, hs, hmem, hone, hregs, hdst_os, hdst_rs, hpar_len, hos,
  hroom, hdo, hdp, mp, rm, hic):
  (hc, hp) = hhead
  (+he, +hh0) = hp
  ba.main(x, meta, extra, nregs, self_k, ar, qm, uses_loop, loop_in, dst, head_e, head_t, args, rs, vargs,
    target, st, L, os, p_args, rs_caller, sp, fs, bd, hc, he, hh0, hs, hmem, hone, hregs, hdst_os, hdst_rs, hpar_len, hos,
    hroom, hdo, hdp, mp, rm, hic)
