import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/i32/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ./prims.bend as RP
import ./nth.bend as RN
import ./walk.bend as Wk
import ./walk_prj.bend as WP
import ./walk_cases.bend as Wc

# The bind of arguments into λs (shared by the fast paths of walk_prj_*)
# =====================================================================

# a new argument cell whose header hd only has the tag, quantity and flags
# of an argument (h.arg for any such header)
def wbd.h_arg_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hroom2: {Hp.Room(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Con{R.Alloc.cell(st), L}) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hchs: {Hp.Chs(Con{Hp.Ch{ln, as}, chs}, x, st) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hheld_c: {Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +ef2_n: {Hp.Fd(2n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == c : U32},
  +etg_n: {Hp.Tg(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == Mc.K.arg() : U32},
  +eqn_n: {Hp.Qn(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == Mc.Img.quan(q) : U32},
  +ekn_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.known()) == k : Bool},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool}) ->
  {Hp.Chs(Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}, x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_nd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_all2 = RP.pr.fresh_chs_all(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
  +hch_as2 = K.bool.and_l(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +hch_rest2 = K.bool.and_r(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +a1 = RP.pr.fresh_own_n(x, st, L, r, v, hroom2)
  +a2 = RP.pr.make_is_cell_self(x, st, L, r, v, hroom, hrlt)
  +a3 = Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)
  +a4 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), U32.is_eq(Mc.K.arg(), Mc.K.arg()), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
  +a5 = Equal.trans(Bool, U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), U32.is_eq(Mc.Img.quan(q), Mc.Img.quan(q)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.quan(q)), Hp.Qn(m2, n), Mc.Img.quan(q), eqn_n), RP.pr.u32_eq_refl(Mc.Img.quan(q)))
  +a6 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.beq(k, k), True{},
    Equal.cong(Bool, Bool, z => Hp.V.beq(z, k), Hp.Fl(m2, n, Mc.F.known()), k, ekn_n), RP.pr.beq_refl(k))
  +a7 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), Hp.V.held.at(x, st2, c, 0n, t), True{},
    Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, t), Hp.Fd(2n, m2, n), c, ef2_n),
    RP.pr.fresh_held_at(x, st, L, r, v, c, 0n, t, hroom, hheld_c, hin_vc))
  +a8 = Equal.trans(Bool, Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), Hp.Chs.go(as, x, st2, ln), True{},
    Equal.cong(U32, Bool, z => Hp.Chs.go(as, x, st2, z), Hp.Fd(1n, m2, n), ln, ef1_n), hch_as2)
  +p2 = K.bool.and_i(Hp.V.own(x, st2, n), Lg.St.is_cell(st2, n), a1, a2)
  +p3 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n), Bool.not(Hp.Fl(m2, n, Mc.F.static())), p2, a3)
  +p4 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), p3, a4)
  +p5 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()),
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), p4, a5)
  +p6 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), p5, a6)
  +p7 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), p6, a7)
  +hch_n_go = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t),
    Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), p7, a8)
  +enodes_old = RP.pr.fresh_chs_nodes(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, hroom, hin_chs)
  +enodes2 = Equal.trans(List<&2, U32>,
    Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2),
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2)},
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)},
    Equal.cong(U32, List<&2, U32>, z => Con{n, List.append(&2, U32, Hp.Chs.nodes.go(as, m2, z), Hp.Chs.nodes(chs, m2))},
      Hp.Fd(1n, m2, n), ln, ef1_n),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
      Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2), Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), enodes_old))
  +hnm_nodes = RP.pr.all_in_not_mem_fresh(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), x, st, L, hroom,
    RP.pr.all_in_of_sub(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L,
      RP.pr.chs_nodes_sub_cells(Con{Hp.Ch{ln, as}, chs}, st), hin_chs))
  +hchs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    Hp.V.nodup(Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
      Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2), Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}, enodes2),
    K.bool.and_i(Bool.not(K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n)),
      Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)),
      Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n), False{}, hnm_nodes), hchs_nd))
  K.bool.and_i(Hp.Chs.all(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, x, st2),
    Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    K.bool.and_i(Hp.Chs.go(Con{A.Ag{q, k, t}, as}, x, st2, n), Hp.Chs.all(chs, x, st2), hch_n_go, hch_rest2), hchs_nd2)

def wbd.h_arg_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hin_rs: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hin_frs: {Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool},
  +hnb_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.build()) == False{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == [c] : List<&2, U32>},
  +ec_vc: {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}))),
    Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>},
  +erc2: {Hp.Rts.cells(rs, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +efrc2: {Hp.Frs.cells(fs, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Lg.St.reg(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Mc.R.sp())) ==
    Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  +echc_old: {Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) ==
    Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st) : List<&2, U32>}) ->
  {Hp.Cov(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +cc = Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +held2 = Hp.V.held(st2, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs})
  +held2_flat = List.append(&2, U32, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}))
  +epc = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2),
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []), vc,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, n), [c], eptrs),
    Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []),
      Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), vc,
      RP.pr.mem_app_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c)), ec_vc))
  +echc2 = Equal.trans(List<&2, U32>,
    Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2),
    Con{n, List.append(&2, U32, vc, Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2))},
    Con{n, List.append(&2, U32, vc, cc)},
    (
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2), vc, epc) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, _, Hp.Chs.cells.go(as, st2, Hp.Fd(1n, m2, n))), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(1n, m2, n), ln, ef1_n) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, _)), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
        List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, ln)), Hp.Chs.cells(chs, st2)),
        List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2))),
        RP.pr.list_app_assoc(U32, vc, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, List.append(&2, U32, vc, z)},
      Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2), cc, echc_old))
  +eheld2 = {(
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), rc, erc2) :
      {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), fc, efrc2) :
      {List.append(&2, U32, rc, List.append(&2, U32, _, Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, rc, List.append(&2, U32, fc, z)),
      Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2), Con{n, List.append(&2, U32, vc, cc)}, echc2)) : {held2 == held2_flat : List<&2, U32>}}
  +hmem_n2 = Equal.trans(Bool, K.Mem(held2, n), K.Mem(held2_flat, n), True{},
    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, n), held2, held2_flat, eheld2),
    RP.pr.mem_app_r(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), n,
      RP.pr.mem_app_r(fc, Con{n, List.append(&2, U32, vc, cc)}, n, RP.pr.mem_con_self(n, List.append(&2, U32, vc, cc)))))
  +hsub_h = Equal.trans(Bool, R.Live.sub(held1, held2), R.Live.sub(held1, held2_flat), True{},
    Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(held1, z), held2, held2_flat, eheld2),
    RP.pr.live_sub_app_i(List.append(&2, U32, vc, rc), List.append(&2, U32, fc, cc), held2_flat,
      RP.pr.live_sub_app_i(vc, rc, held2_flat,
        RP.pr.live_sub_to_app_r(vc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_r(vc, fc, Con{n, List.append(&2, U32, vc, cc)},
            RP.pr.live_sub_con(vc, n, List.append(&2, U32, vc, cc),
              RP.pr.live_sub_to_app_l(vc, vc, cc, RP.pr.live_sub_refl(vc))))),
        RP.pr.live_sub_to_app_l(rc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), RP.pr.live_sub_refl(rc))),
      RP.pr.live_sub_app_i(fc, cc, held2_flat,
        RP.pr.live_sub_to_app_r(fc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_l(fc, fc, Con{n, List.append(&2, U32, vc, cc)}, RP.pr.live_sub_refl(fc))),
        RP.pr.live_sub_to_app_r(cc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_r(cc, fc, Con{n, List.append(&2, U32, vc, cc)},
            RP.pr.live_sub_con(cc, n, List.append(&2, U32, vc, cc),
              RP.pr.live_sub_to_app_r(cc, vc, cc, RP.pr.live_sub_refl(cc))))))))
  +hgo_n = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)), Hp.V.st.ok(m2, n),
    K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())), Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.build()), False{}, hnb_n),
      K.bool.or_r(Hp.Fl(m2, n, Mc.F.static()), K.Mem(held2, n), hmem_n2)),
    K.bool.or_l(Bool.not(Hp.Fl(m2, n, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m2, n), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, n))) || Bool.not(U32.is_zero(Hp.Fv(m2, n)))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)))
  +hgo2 = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)) && Hp.V.st.ok(m2, n),
    Hp.Cov.go(L, m2, held2), hgo_n,
    RP.pr.fresh_cov_go(L, x, st, L, r, v, held1, held2, hroom, RP.pr.live_sub_refl(L), hclo, hsub_h, hgo))
  +hin2 = Equal.trans(Bool, Hp.V.all.in(held2, x, st2, Con{n, L}), Hp.V.all.in(held2_flat, x, st2, Con{n, L}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), held2, held2_flat, eheld2),
    RP.pr.all_in_app_i(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), x, st2, Con{n, L},
      RP.pr.fresh_all_in_mono(rc, x, st, L, r, v, hroom, hin_rs),
      RP.pr.all_in_app_i(fc, Con{n, List.append(&2, U32, vc, cc)}, x, st2, Con{n, L},
        RP.pr.fresh_all_in_mono(fc, x, st, L, r, v, hroom, hin_frs),
        K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, n), Hp.V.all.in(List.append(&2, U32, vc, cc), x, st2, Con{n, L}),
          K.bool.or_l(K.Mem(Con{n, L}, n), Hp.V.img(x, m2, n), RP.pr.mem_con_self(n, L)),
          RP.pr.all_in_app_i(vc, cc, x, st2, Con{n, L},
            RP.pr.fresh_all_in_mono(vc, x, st, L, r, v, hroom, hin_vc),
            RP.pr.fresh_all_in_mono(cc, x, st, L, r, v, hroom, hin_chs))))))
  +estat = Equal.trans(Nat, Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m2), Hp.V.stat(L, m),
    Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(L, m2)), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n),
    RP.pr.fresh_stat_go(L, x, st, L, r, v, hroom, RP.pr.live_sub_refl(L)))
  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(Con{n, L}, m2), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m), estat), hstat)
  RP.pr.mk_cov(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hgo2, hin2, hstat2)

def wbd.h_arg_hd(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +htg: {Hs.Hd.tag(hd) == Mc.K.arg() : U32},
  +hqn: {Hs.Hd.q(hd) == Mc.Img.quan(q) : U32},
  +hkn: {Hs.Hd.has(hd, Mc.F.known()) == k : Bool},
  +hnst: {Hs.Hd.has(hd, Mc.F.static()) == False{} : Bool},
  +hnbd: {Hs.Hd.has(hd, Mc.F.build()) == False{} : Bool},
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs}) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}),
    Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +hrlt = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
  +eg_n = RP.pr.fresh_get_self(st, r, v)
  +ef0_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +ef1_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +ef2_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +etg_n = Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(hd), Mc.K.arg(),
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, n), hd, ef0_n),
    htg)
  +eqn_n = Equal.trans(U32, Hp.Qn(m2, n), Hs.Hd.q(hd), Mc.Img.quan(q),
    Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m2, n), hd, ef0_n),
    hqn)
  +ekn_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.known()), Hs.Hd.has(hd, Mc.F.known()), k,
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hkn)
  +hns_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(hd, Mc.F.static()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hnst)
  +hnb_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(hd, Mc.F.build()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hnbd)
  +eptrs = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, n), [Hp.Fd(2n, m2, n)], [c],
    RP.pr.arg_ptrs(m2, n, hnb_n, etg_n),
    Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, n), c, ef2_n))
  RP.pr.h_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
    {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      RP.pr.cov_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
        {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
          +hroom2 = RP.pr.fresh_room(x, st, L, r, v, hroom, hrlt, hn)
          +hin_rts_all = RP.pr.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
          +hin_fc = RP.pr.all_in_app_r(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
          +hin_frs = RP.pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
          +hin_chs = RP.pr.all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
          +hin_vc = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
          +hin_rs = RP.pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
          +hin_c = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L, c, hin_vc,
            RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), m, c, RP.pr.next_pos(x, st, hfix)))
          +hncnt_n = Equal.trans(Bool, U32.is_lt(Hp.Tg(m2, n), 25), U32.is_lt(Mc.K.arg(), 25), False{},
            Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
          +hcnt_n = K.bool.or_l(Bool.not(Hp.V.counted(m2, n)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
            Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Bool.and(z, Bool.not(Hp.Fl(m2, n, Mc.F.static()))), Bool.not(Hp.Fl(m2, n, Mc.F.build())))),
              U32.is_lt(Hp.Tg(m2, n), 25), False{}, hncnt_n))
          +hcnt2 = K.bool.and_i(
            Bool.not(Hp.V.counted(m2, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
            Hp.Cnt.go(L, m2, Con{n, L}, rs), hcnt_n,
            RP.pr.cnt_go_arg(L, x, st, L, r, v, c, t, rs, hroom, RP.pr.live_sub_refl(L), hcnt, eptrs))
          +hclo_n = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.V.all.in([c], x, st2, Con{n, L}), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), Hp.Ptrs(m2, n), [c], eptrs),
            K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, c), True{}, RP.pr.fresh_in_mono(x, st, L, r, v, c, hroom, hin_c), {==}))
          +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.Clo.go(L, x, st2, Con{n, L}),
            hclo_n, RP.pr.fresh_clo_go(L, x, st, L, r, v, hroom, RP.pr.live_sub_refl(L), hclo))
          +hrts_c = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
            Hp.Rts(rs, x, st), hrts)
          +hheld_c = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, 0n, t), hrts_c)
          +hvis_c = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), hheld_c)
          +hrts_rs = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
            Hp.Rts(rs, x, st), hrts)
          +hrts2 = RP.pr.fresh_rts(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +esp = RP.pr.make_sp_reg(x, st, L, r, v, hroom, hr)
          +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
          +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_nd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_go2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
            Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.fresh_frs_go(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
          +hfrs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))),
            Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
              Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
              Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m2, Lg.St.reg(st, Mc.R.sp())),
                Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, m2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                RP.pr.fresh_frs_nodes(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), hroom, hin_frs))), hfrs_nd)
          +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))), hfrs_go2, hfrs_nd2)
          +hchs2 = wbd.h_arg_chs(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hrlt, hroom2, hgo, hchs, hin_chs, hin_vc, hheld_c, ef1_n, ef2_n, etg_n, eqn_n, ekn_n, hns_n)
          +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
          +ec_vc = RP.pr.fresh_vcells_eq(x, st, L, r, v, c, 0n, t, hroom, hvis_c, hin_vc)
          +erc2 = RP.pr.fresh_rts_cells(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +efrc2 = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
            Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
            Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.fresh_frs_cells(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
          +echc_old = RP.pr.fresh_chs_cells(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
          +hcov2 = wbd.h_arg_cov(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hclo, hgo, hstat, hin_vc, hin_rs, hin_frs, hin_chs, ef1_n, hns_n, hnb_n, eptrs, ec_vc, erc2, efrc2, echc_old)
          RP.pr.mk_h(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2))))


# h.arg for a header hd with the arg facts, in a state with any registers (as Wk.wk.h_arg_in)
def wbd.h_arg_in_hd(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +htg: {Hs.Hd.tag(hd) == Mc.K.arg() : U32},
  +hqn: {Hs.Hd.q(hd) == Mc.Img.quan(q) : U32},
  +hkn: {Hs.Hd.has(hd, Mc.F.known()) == k : Bool},
  +hnst: {Hs.Hd.has(hd, Mc.F.static()) == False{} : Bool},
  +hnbd: {Hs.Hd.has(hd, Mc.F.build()) == False{} : Bool},
  +hs: {Hp.H(x, Wk.wk.with_regs(cst, cregs), L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs}) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(R.Make.st(cst, r, Cr.Cir.Cell{hd, ln, c, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, Wk.wk.with_regs(R.Make.st(cst, r, Cr.Cir.Cell{hd, ln, c, 0}), cregs),
    Con{R.Alloc.cell(cst), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(cst), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +ag = {A.Ag{q, k, t} : A.Ag}
  +sw = Wk.wk.with_regs(cst, cregs)
  +hfix = Wk.wk.h_fix(x, sw, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs}, hs)
  +hnr = Wk.wk.fix_nregs(x, sw, hfix)
  +hdx_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), Lg.St.nregs(sw)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), Lg.St.nregs(sw), Mc.Mach.regs(), hnr), {==})
  +hdx_some = Lg.reg.some(sw, Mc.R.dx(), hdx_lt)
  +old_dx = Lg.St.reg(sw, Mc.R.dx())
  +efree = Wk.wk.with_regs_free(cst, cregs)
  +enext = Wk.wk.with_regs_next(cst, cregs)
  +eac = Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.free(sw)), Lg.St.next(sw), Lg.St.free(sw)),
    Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(sw), Lg.St.free(cst)),
    Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(cst), Lg.St.free(cst)),
    Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), Lg.St.next(sw), z), Lg.St.free(sw), Lg.St.free(cst), efree),
    Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), z, Lg.St.free(cst)), Lg.St.next(sw), Lg.St.next(cst), enext))
  +enx_m = Wk.wk.make_st_next_with_regs(cst, cregs, r, v)
  +hcap_sw = {(%Equal.sym(U32, Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), Lg.St.next(R.Make.st(cst, r, v)), enx_m) :
    {U32.is_le(_, 268435456) == True{} : Bool}; hcap) : {U32.is_le(Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), 268435456) == True{} : Bool}}
  +hh1 = wbd.h_arg_hd(x, sw, L, rs, fs, chs, Mc.R.dx(), q, k, t, c, ln, as, hd, htg, hqn, hkn, hnst, hnbd, hs, {==}, hcap_sw)
  +hh2 = Hp.h.set(x, R.Make.st(sw, Mc.R.dx(), v), Con{R.Alloc.cell(sw), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(sw), Con{ag, as}}, chs}, Mc.R.dx(), old_dx, hh1, {==})
  +hh3 = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(R.Make.st(cst, r, v), cregs), Lg.St.set(R.Make.st(sw, Mc.R.dx(), v), Mc.R.dx(), old_dx),
    Wk.wk.with_regs_make_st(cst, cregs, r, v, old_dx, {(%Wk.wk.with_regs_get(cst, cregs, Mc.R.dx()) : {_ == Some{old_dx} : Maybe<&2, U32>}; hdx_some) : {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>}})) :
    {Hp.H(x, _, Con{R.Alloc.cell(sw), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(sw), Con{ag, as}}, chs}) == True{} : Bool}; hh2) :
    {Hp.H(x, Wk.wk.with_regs(R.Make.st(cst, r, v), cregs), Con{R.Alloc.cell(sw), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(sw), Con{ag, as}}, chs}) == True{} : Bool}}
  %eac : {Hp.H(x, Wk.wk.with_regs(R.Make.st(cst, r, v), cregs), Con{_, L}, rs, fs, Con{Hp.Ch{_, Con{ag, as}}, chs}) == True{} : Bool}
  hh3

# the state after the two stores into the argument cell ca (field 1: the env, field 2: the first value)
def wbd.Y2(+Y0: Cr.Cir.State, +ca: U32, +ce: U32, +za: U32) -> Cr.Cir.State:
  Lg.St.store(Lg.St.store(Y0, 1n, ca, ce), 2n, ca, za)

# the new argument cell: ca's header, after it ca, the second value zb
def wbd.cell(+Y0: Cr.Cir.State, +ca: U32, +zb: U32) -> Cr.Cir.Cell:
  Cr.Cir.Cell{Hp.Fd(0n, Lg.St.cells(Y0), ca), ca, zb, 0}

# the heap of the bind of 2 values, after the two stores into ca: ca keeps the
# env (its head becomes ta), zb is the next root, the old value of ca (at wx) a root for the dec
def wbd.bind_h1(+x: Hp.Cx, +Y0: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>,
  +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +za: U32, +ta: Bk.Term, +zb: U32, +tb: Bk.Term,
  +hs: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zb, 0n, tb}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}) ->
  {Hp.H(x, Wk.wk.with_regs(wbd.Y2(Y0, ca, ce, za), cregs), L, Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(Y0), ca), 0n, ax}, rs}}, fs,
    Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(Y0), ca), rest}, chs}}) == True{} : Bool}:
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +sw = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +rts0 = {Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zb, 0n, tb}, rs}} : List<&2, Hp.Rt>}
      +can = Hp.Fd(1n, cy, ca)
      +hs1 = Wk.wk.h_move_arg(x, sw, L, rts0, fs, chs, ce, e, ca, ag, rest, hs)
      +st1 = Lg.St.store(sw, 1n, ca, ce)
      +hs2 = Wk.wk.h_replace_head(x, st1, L, Con{Hp.Rt{zb, 0n, tb}, rs}, fs, Con{Hp.Ch{can, rest}, chs}, ca, q, k, ax, e, za, ta, hs1)
      +st2 = Lg.St.store(st1, 2n, ca, za)
      +wx1 = Hp.Fd(2n, Lg.St.cells(st1), ca)
      +ewx = Equal.trans(U32, wx1, Hp.Fd(2n, Cr.Cir.Cells.set(cy, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cy, ca), ce)), ca), Hp.Fd(2n, cy, ca),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, ca), Lg.St.cells(st1), Cr.Cir.Cells.set(cy, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cy, ca), ce)),
          RP.pr.st_store_cells(sw, 1n, ca, ce)),
        Wk.wk.fd_store_other_field(cy, 1n, ca, ce, 2n, ca, {==}, {==}, {==}))
      +hs3 = Hp.h.rts_swap(x, st2, L, [], Hp.Rt{wx1, 0n, ax}, Hp.Rt{zb, 0n, tb}, rs, fs,
        Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}}, hs2)
      %ewx : {Hp.H(x, Wk.wk.with_regs(wbd.Y2(Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony}, ca, ce, za), cregs), L,
        Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{_, 0n, ax}, rs}}, fs,
        Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}}) == True{} : Bool}
      hs3

# the arg facts of the header of ca (the first argument cell of a chain)
def wbd.hd_facts(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, sw, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}, -G: Type,
  cont: @+htg: {Hs.Hd.tag(Hp.Fd(0n, Lg.St.cells(sw), ca)) == Mc.K.arg() : U32} ->
    @+hqn: {Hs.Hd.q(Hp.Fd(0n, Lg.St.cells(sw), ca)) == Mc.Img.quan(q) : U32} ->
    @+hkn: {Hs.Hd.has(Hp.Fd(0n, Lg.St.cells(sw), ca), Mc.F.known()) == k : Bool} ->
    @+hnst: {Hs.Hd.has(Hp.Fd(0n, Lg.St.cells(sw), ca), Mc.F.static()) == False{} : Bool} ->
    @+hnbd: {Hs.Hd.has(Hp.Fd(0n, Lg.St.cells(sw), ca), Mc.F.build()) == False{} : Bool} -> G) -> G:
  +ag = {A.Ag{q, k, ax} : A.Ag}
  +cy = Lg.St.cells(sw)
  +wx = Hp.Fd(2n, cy, ca)
  +chs0 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
  +hchs = Wk.wk.h_chs(x, sw, L, rs, fs, chs0, hs)
  +hall = K.bool.and_l(Hp.Chs.all(chs0, x, sw), Hp.V.nodup(Hp.Chs.nodes(chs0, cy)), hchs)
  +hall2 = K.bool.and_r(Hp.Chs.go(e, x, sw, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, sw), hall)
  +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, sw, ca), Hp.Chs.all(chs, x, sw), hall2)
  +hmem = WP.wp.p1({K.Mem(L, ca) == True{} : Bool}, {Hp.V.held.at(x, sw, wx, 0n, ax) == True{} : Bool} &
    ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), cy, wx), x, sw, L) == True{} : Bool} &
     ({Hp.V.in(x, sw, L, wx) == True{} : Bool} & {Lg.St.is_cell(sw, wx) == True{} : Bool})),
    Wk.wk.chs_con_wx_info(x, sw, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs))
  +hcov = Wk.wk.h_cov(x, sw, L, rs, fs, chs0, hs)
  +hnbd = RP.pr.cov_elim(x, sw, L, rs, fs, chs0, {Hp.Fl(cy, ca, Mc.F.build()) == False{} : Bool}, hcov,
    hcg => hin => hstat => RP.pr.cov_go_not_build(L, cy, Hp.V.held(sw, rs, fs, chs0), ca, hcg, hmem))
  cont(Wk.wk.chs_con_tg(x, sw, ag, rest, ca, hgo), Wk.wk.chs_con_qn(x, sw, ag, rest, ca, hgo),
    Wk.wk.chs_con_kn(x, sw, ag, rest, ca, hgo), Wk.wk.chs_con_nst(x, sw, ag, rest, ca, hgo), hnbd)

# register 16 is 1: the general path (prj_when_u) does not run
def wbd.skip_u(+funcs: List<&2, Cr.Cir.Func>, +St: Cr.Cir.State, +b: Nat, -K: Cr.Cir.State -> Type,
  +hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), St) == Some{1} : Maybe<&2, U32>}, q: K(St)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([WP.wp.prj_when_u()]), St, b, K, Lg.No):
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), St, 1, 0, hg, {==})
  +hz = {{==} : {U32.is_zero(Bool.to_u32(False{})) == True{} : Bool}}
  WP.wp.tot_then_nop(funcs, True{}, WP.wp.prj_when_u(), St, b, K,
    Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(16n), Mc.M.c(0)), WP.wp.prj_do_u(), Cr.Cir.Stmt.nop{}, St, b, K, Lg.No,
      Bool.to_u32(False{}), he, hz, Wk.wk.tot_nop(funcs, True{}, St, b, K, Lg.No, q)))

# after the dec of the old value: register 16 := 1, the general path is skipped,
# and the walk goes on into hb (the induction hypothesis), as WP.wp.tup_post
def wbd.post(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +e: List<&2, A.Ag>, +ce: U32, +al: U32, +ys2: List<&2, A.Ag>,
  +s5: U32, +s6: U32, +s7: U32, +s8: U32, +s9: U32, +s10: U32, +s11: U32, +s12: U32, +s13: U32, +s14: U32, +s15: U32, +s16: U32,
  +tcf: U32, +Y2: Cr.Cir.State, +L3: List<&2, U32>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg2: {Hp.V.img(x, Lg.St.cells(Y2), tcf) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, Y2, tcf, 0n), h) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y2)), Lg.St.cells(Y2), tcf), x) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, List.length(&2, U32, L3)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(h)), Wk.wk.pot(ys2))), 2n+N) == True{} : Bool},
  +hhw2: {R.Hw(st0, Y2, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst2: {Nat.is_le(R.Stat(Y2), R.Stat(st0)) == True{} : Bool},
  +hfx2: {Lg.St.fixed(Y2) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout2: {Lg.St.out(Y2) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn2: {Lg.St.outn(Y2) == Lg.St.outn(st0) : U32},
  -K: Cr.Cir.State -> Type,
  sk: @+s4: Cr.Cir.State -> @+hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s4) == Some{1} : Maybe<&2, U32>} ->
    Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
        s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
          s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, ys2), s3), Lg.No), Lg.No) -> K(s4),
  +Z: Cr.Cir.State,
  p: &L4:List<&2, U32> -> {Lg.St.regs(Z) == Lg.St.regs(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]))) : List<&2, U32>} &
      ({Hp.H(x, Wk.wk.with_regs(Z, cregs), L4, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, ys2}, chs}}) &&
        Hp.Agree(L4, Lg.St.cells(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]))), Lg.St.cells(Z)) &&
        R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(Z), Lg.St.next(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16])))) &&
        Nat.is_le(R.Stat(Z), R.Stat(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16])))) &&
        I.ImgOK.agree(x, Lg.St.cells(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]))), Lg.St.cells(Z)) == True{} : Bool} &
       ({Lg.St.fixed(Z) == Lg.St.fixed(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]))) : Lg.St.Fixed} &
        ({Lg.St.out(Z) == Lg.St.out(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]))) : List<&2, Word(8n)>} &
         {Lg.St.outn(Z) == Lg.St.outn(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, [s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]))) : U32})))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, Z, I.Cells.bytes(Hp.Cx.fi(x), N),
    K, Lg.No):
  (+L4, pr) = p
  (hregs, pr2) = pr
  (+hb, pr3) = pr2
  (hfxZ, pr4) = pr3
  (houtZ, houtnZ) = pr4
  +sc = {[s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16] : List<&2, U32>}
  +sc1 = {[s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, 1] : List<&2, U32>}
  +RSX = Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc)
  +RS1 = Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc1)
  +cst = Wk.wk.with_regs(Y2, RSX)
  +chs2 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, ys2}, chs}} : List<&2, Hp.Ch>}
  +A1 = Hp.H(x, Wk.wk.with_regs(Z, cregs), L4, rs, fs, chs2)
  +A2 = Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(Z))
  +A3 = R.Shrunk(L4, L3)
  +A4 = U32.is_eq(Lg.St.next(Z), Lg.St.next(cst))
  +A5 = Nat.is_le(R.Stat(Z), R.Stat(cst))
  +A6 = I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(Z))
  +p5 = K.bool.and_l(A1 && A2 && A3 && A4 && A5, A6, hb)
  +p4 = K.bool.and_l(A1 && A2 && A3 && A4, A5, p5)
  +p3 = K.bool.and_l(A1 && A2 && A3, A4, p4)
  +p2 = K.bool.and_l(A1 && A2, A3, p3)
  +hs = K.bool.and_l(A1, A2, p2)
  +hshr = K.bool.and_r(A1 && A2, A3, p3)
  +hnxe = K.bool.and_r(A1 && A2 && A3, A4, p4)
  +hstZ = K.bool.and_r(A1 && A2 && A3 && A4, A5, p5)
  +himgag = K.bool.and_r(A1 && A2 && A3 && A4 && A5, A6, hb)
  +hlen4 = K.bool.and_r(R.Live.sub(L4, L3), Nat.is_le(List.length(&2, U32, L4), List.length(&2, U32, L3)), hshr)
  +ereg = Equal.trans(List<&2, U32>, Lg.St.regs(Z), Lg.St.regs(cst), RSX, hregs, Wk.wk.wr_regs(Y2, RSX))
  +eZ = WP.wp.state_of_regs(Z, RSX, ereg)
  +enxZ = Equal.trans(U32, Lg.St.next(Z), Lg.St.next(cst), Lg.St.next(Y2), Wk.wk.u32_eq_ok(Lg.St.next(Z), Lg.St.next(cst), hnxe),
    Wk.wk.with_regs_next(Y2, RSX))
  +ecl = Wk.wk.with_regs_cells(Y2, RSX)
  +hag2 = {(%ecl : {I.ImgOK.agree(x, _, Lg.St.cells(Z)) == True{} : Bool}; himgag) :
    {I.ImgOK.agree(x, Lg.St.cells(Y2), Lg.St.cells(Z)) == True{} : Bool}}
  +hnx2 = {(%Equal.sym(U32, Lg.St.next(Z), Lg.St.next(Y2), enxZ) : {U32.is_le(Lg.St.next(Y2), _) == True{} : Bool};
    Wk.wk.u32_le_refl(Lg.St.next(Y2))) : {U32.is_le(Lg.St.next(Y2), Lg.St.next(Z)) == True{} : Bool}}
  +est = Wk.wk.with_regs_stat(Y2, RSX)
  +hstZ2 = {(%est : {Nat.is_le(R.Stat(Z), _) == True{} : Bool}; hstZ) : {Nat.is_le(R.Stat(Z), R.Stat(Y2)) == True{} : Bool}}
  +hst = Wk.wk.nat_le_trans(R.Stat(Z), R.Stat(Y2), R.Stat(st0), hstZ2, hst2)
  +hhw = Wk.wk.hw_trans(st0, Y2, Z, Hp.Cx.fi(x), N, N, N, hhw2, Wk.wk.hw_same_next(Y2, Z, Hp.Cx.fi(x), N, enxZ),
    N.le_refl(N), N.le_refl(N))
  +hfx = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Z), Lg.St.fixed(cst), Lg.St.fixed(st0), hfxZ,
    Equal.trans(Lg.St.Fixed, Lg.St.fixed(cst), Lg.St.fixed(Y2), Lg.St.fixed(st0), Wk.wk.with_regs_fixed(Y2, RSX), hfx2))
  +hout = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Z), Lg.St.out(cst), Lg.St.out(st0), houtZ,
    Equal.trans(List<&2, Word(8n)>, Lg.St.out(cst), Lg.St.out(Y2), Lg.St.out(st0), Wk.wk.with_regs_out(Y2, RSX), hout2))
  +houtn = Equal.trans(U32, Lg.St.outn(Z), Lg.St.outn(cst), Lg.St.outn(st0), houtnZ,
    Equal.trans(U32, Lg.St.outn(cst), Lg.St.outn(Y2), Lg.St.outn(st0), Wk.wk.with_regs_outn(Y2, RSX), houtn2))
  +hn = hn4(List.length(&2, U32, L4), hlen4)
  +hlt = Wk.wk.nat_lt_of_le_succ(Pg.Term.size(h), Pg.Term.size(Bk.Term.Prj{h}), N.le_refl(1n+Pg.Term.size(h)))
  +funcs = R.Funcs(extra)
  +B = I.Cells.bytes(Hp.Cx.fi(x), N)
  -Qh = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, ys2), s3) : Cr.Cir.State -> Type}
  -KF = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, Qh, Lg.No) : Cr.Cir.State -> Type}
  -G = Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, Wk.wk.with_regs(Z, RSX), B, K, Lg.No)
  tg = Wk.wk.pair_t_elim({Hp.V.img(x, Lg.St.cells(Z), tcf) == True{} : Bool},
    {Hp.V.is(Hp.V.at(x, Z, tcf, 0n), h) == True{} : Bool} &
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Z)), Lg.St.cells(Z), tcf), x) == True{} : Bool},
    G, Wk.wk.img_keep(x, Y2, Z, tcf, h, h307, himg2, hat2, hwin2, hag2, hnx2),
    himgZ => pz =>
      Wk.wk.pair_t_elim({Hp.V.is(Hp.V.at(x, Z, tcf, 0n), h) == True{} : Bool},
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Z)), Lg.St.cells(Z), tcf), x) == True{} : Bool},
        G, pz,
        hatZ => hwinZ => (
          t = ih(h, hlt, Z, L4, tcf, ce, e, al, ys2, sc1, hs, {==}, himgZ, hatZ, hwinZ, hn, hhw, hst, hfx, hout, houtn)
          tk = wbd.skip_u(funcs, Wk.wk.with_regs(Z, RS1), B, KF, Wk.wk.wr_g(True{}, Z, RS1, 16n), t)
          tn = Wk.wk.tot_nop(funcs, True{}, Wk.wk.with_regs(Z, RS1), B, K, Lg.No, sk(Wk.wk.with_regs(Z, RS1), Wk.wk.wr_g(True{}, Z, RS1, 16n), tk))
          Wk.wk.set_wr(funcs, True{}, 16n, Mc.M.c(1), Cr.Cir.Stmt.nop{}, Z, RSX, B, K, 1, {==}, {==}, tn))))
  WP.wp.tot_coerce(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, Z, Wk.wk.with_regs(Z, RSX), B, K, Lg.No,
    Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Z, RSX), Z, eZ), tg)

def wbd.u32_add_two(+a: U32) -> {U32.add(a, 2) == U32.inc(U32.inc(a)) : U32}:
  Equal.trans(U32, U32.add(a, 2), U32.add(2, a), U32.inc(U32.inc(a)), U32.add_comm(a, 2),
    Equal.trans(U32, U32.add(U32.inc(1), a), U32.inc(U32.add(1, a)), U32.inc(U32.inc(a)),
      Z.inc.add(1, a), Equal.cong(U32, U32, z => U32.inc(z), U32.add(1, a), U32.inc(a),
        Equal.trans(U32, U32.add(1, a), U32.add(a, 1), U32.inc(a), U32.add_comm(1, a), Wk.wk.u32_add_one(a)))))

# the bind statements after the value cells are made: ca takes the env (field 1)
# and the first value (field 2, from register 12), a new argument cell (register 10)
# takes the second value (register 11) and comes before ca; then the walk goes on in X
def wbd.s_bind2_w(+X: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(12n)),
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)},
    Mc.M.set(2n, Mc.M.g(10n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))),
    Mc.M.set(0n, X),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

# the bind of 2 values ta (cell za, register 12) and tb (cell zb, register 11) into
# the env, then the walk of hb in the env tb, ta, e with the args rest (by the IH)
def wbd.bind2_w(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +hb: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{hb}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +wx: U32, +wq: U32,
  +r8: U32, +r9: U32, +r10: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  +za: U32, +ta: Bk.Term, +zb: U32, +tb: Bk.Term,
  +Y0: Cr.Cir.State, +L: List<&2, U32>,
  +hY: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zb, 0n, tb}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwx: {Hp.Fd(2n, Lg.St.cells(Y0), ca) == wx : U32},
  +X: Cr.Cir.Expr, +tcf: U32,
  hX: @+Y: Cr.Cir.State -> @+hfx: {Hp.Fix(x, Wk.wk.with_regs(Y, cregs)) == True{} : Bool} ->
    @+hag: {I.ImgOK.agree(x, Lg.St.cells(Y0), Lg.St.cells(Y)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(Y0), Lg.St.next(Y)) == True{} : Bool} ->
    {Cr.Cir.eval.in(True{}, X, Wk.wk.with_regs(Y, [tc, Hp.Fd(1n, Lg.St.cells(Y0), ca), R.Alloc.cell(Y0), U32.from_nat(2n+List.length(&2, A.Ag, e)), 0,
      ca, wx, wq, r8, r9, R.Alloc.cell(Y0), zb, za, r13, r14, r15, r16])) == Some{tcf} : Maybe<&2, U32>},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgf: {Hp.V.img(x, Lg.St.cells(Y0), tcf) == True{} : Bool},
  +hatf: {Hp.V.is(Hp.V.at(x, Y0, tcf, 0n), hb) == True{} : Bool},
  +hwinf: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y0)), Lg.St.cells(Y0), tcf), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(hb)), Wk.wk.pot(rest))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Y0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Y0), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Y0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Y0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Y0) == Lg.St.outn(st0) : U32},
  -K: Cr.Cir.State -> Type,
  sk: @+s4: Cr.Cir.State -> @+hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s4) == Some{1} : Maybe<&2, U32>} ->
    Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
        s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
          s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
            A.AM.walk(Hp.Cx.ds(x), hb, Con{A.Ag{q, k, tb}, Con{A.Ag{q, k, ta}, e}}, rest), s3), Lg.No), Lg.No) -> K(s4)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wbd.s_bind2_w(X),
    Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, r10, zb, za, r13, r14, r15, r16]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    K, Lg.No):
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +Y0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +n = List.length(&2, A.Ag, e)
      +nn = U32.from_nat(n)
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +e2 = {Con{A.Ag{q, k, tb}, Con{A.Ag{q, k, ta}, e}} : List<&2, A.Ag>}
      +can = Hp.Fd(1n, cy, ca)
      +rts0 = {Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zb, 0n, tb}, rs}} : List<&2, Hp.Rt>}
      +chs0 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, r10, zb, za, r13, r14, r15, r16] : List<&2, U32>}
      +YR1 = {[tc, can, ce, nn, 0, ca, wx, wq, r8, r9, r10, zb, za, r13, r14, r15, r16] : List<&2, U32>}
      +Y1s = Lg.St.store(Y0l, 1n, ca, ce)
      +Y2 = wbd.Y2(Y0l, ca, ce, za)
      +Ys2 = Wk.wk.with_regs(Y2, YR1)
      +cell = wbd.cell(Y0l, ca, zb)
      +hd = Hp.Fd(0n, cy, ca)
      +al = R.Alloc.cell(Ys2)
      +Y3 = R.Make.st(Ys2, 10n, cell)
      +YR3 = {[tc, can, ce, nn, 0, ca, wx, wq, r8, r9, al, zb, za, r13, r14, r15, r16] : List<&2, U32>}
      +YR4 = {[tc, can, al, nn, 0, ca, wx, wq, r8, r9, al, zb, za, r13, r14, r15, r16] : List<&2, U32>}
      +YR5 = {[tc, can, al, U32.from_nat(2n+n), 0, ca, wx, wq, r8, r9, al, zb, za, r13, r14, r15, r16] : List<&2, U32>}
      +YR6 = {[tcf, can, al, U32.from_nat(2n+n), 0, ca, wx, wq, r8, r9, al, zb, za, r13, r14, r15, r16] : List<&2, U32>}
      +chs2 = {Con{Hp.Ch{al, e2}, Con{Hp.Ch{can, rest}, chs}} : List<&2, Hp.Ch>}
      # the facts of ca
      +hgo = WP.wp.hgo_ca(x, sw, L, rts0, fs, chs, ce, e, ca, ag, rest, hY)
      +hca0 = Wk.wk.chs_con_cell(x, sw, ag, rest, ca, hgo)
      +hown = Wk.wk.chs_con_own(x, sw, ag, rest, ca, hgo)
      +hfix0 = Wk.wk.h_fix(x, sw, L, rts0, fs, chs0, hY)
      +him_ca = Wk.wk.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), ca, Wk.wk.fix_im_lt_fi(x, sw, hfix0),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, ny), hown))
      +hcaS = {hca0 : {Lg.St.is_cell(Wk.wk.with_regs(Y0l, YR1), ca) == True{} : Bool}}
      +hca1 = {hca0 : {Lg.St.is_cell(Wk.wk.with_regs(Y1s, YR1), ca) == True{} : Bool}}
      +hca2 = {hca0 : {Lg.St.is_cell(Ys2, ca) == True{} : Bool}}
      # the heap after the stores
      +hs1 = wbd.bind_h1(x, Y0l, cregs, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, za, ta, zb, tb, hY)
      +hs1w = {hs1 : {Hp.H(x, Wk.wk.with_regs(Ys2, cregs), L, Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{Hp.Fd(2n, cy, ca), 0n, ax}, rs}}, fs,
        Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}}) == True{} : Bool}}
      +rts1 = {Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{Hp.Fd(2n, cy, ca), 0n, ax}, rs}} : List<&2, Hp.Rt>}
      +chs1 = {Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}} : List<&2, Hp.Ch>}
      +hroom2 = Wk.wk.h_room(x, Wk.wk.with_regs(Ys2, cregs), L, rts1, fs, chs1, hs1w)
      +hfix2 = Wk.wk.h_fix(x, Wk.wk.with_regs(Ys2, cregs), L, rts1, fs, chs1, hs1w)
      # the header read of the make
      +m1 = Cr.Cir.Cells.set(cy, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cy, ca), ce))
      +ehd = Equal.trans(U32, Hp.Fd(0n, Cr.Cir.Cells.set(m1, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m1, ca), za)), ca), Hp.Fd(0n, m1, ca), hd,
        Wk.wk.fd_store_other_field(m1, 2n, ca, za, 0n, ca, {==}, {==}, {==}),
        Wk.wk.fd_store_other_field(cy, 1n, ca, ce, 0n, ca, {==}, {==}, {==}))
      +h0r = Wk.wk.eval_field(True{}, 0n, Mc.M.g(5n), Ys2, ca, Wk.wk.wr_g(True{}, Y2, YR1, 5n), hca2)
      +h0 = {(%ehd : {Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(5n)), Ys2) == Some{_} : Maybe<&2, U32>}; h0r) :
        {Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(5n)), Ys2) == Some{hd} : Maybe<&2, U32>}}
      # the image and the memory bookkeeping
      +hag1 = I.img.store(x, cy, ca, 1n, ce,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(1n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +hag2 = I.img.store(x, m1, ca, 2n, za,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(2n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +hag12 = {Wk.wk.imgok_agree_trans(x, cy, m1, Lg.St.cells(Ys2), hag1, hag2) : {I.ImgOK.agree(x, cy, Lg.St.cells(Ys2)) == True{} : Bool}}
      +hag3m = WP.wp.p2({Hp.Agree(L, Lg.St.cells(Ys2), Lg.St.cells(Y3)) == True{} : Bool}, {I.ImgOK.agree(x, Lg.St.cells(Ys2), Lg.St.cells(Y3)) == True{} : Bool},
        Wk.wk.agree_make_in(x, Ys2, cregs, L, 10n, cell, hroom2))
      +hag3 = {Wk.wk.imgok_agree_trans(x, cy, Lg.St.cells(Ys2), Lg.St.cells(Y3), hag12, hag3m) : {I.ImgOK.agree(x, Lg.St.cells(Y0l), Lg.St.cells(Y3)) == True{} : Bool}}
      +hnx3 = {Wk.wk.make_st_next_le(x, Ys2, cregs, 10n, cell, hfix2) : {U32.is_le(Lg.St.next(Y0l), Lg.St.next(Y3)) == True{} : Bool}}
      +hw3 = Wk.wk.hw_make_in(x, Ys2, cregs, L, 10n, cell, hroom2)
      +hw02 = {Wk.wk.hw_same_next(Y0l, Ys2, Hp.Cx.fi(x), N, {==}) : {R.Hw(Y0l, Ys2, Hp.Cx.fi(x), N) == True{} : Bool}}
      +hw03 = Wk.wk.hw_trans(Y0l, Ys2, Y3, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hw02, hw3, N.le_refl(N),
        N.toLe(1n+List.length(&2, U32, L), N, hB))
      +hhw3 = Wk.wk.hw_trans(st0, Y0l, Y3, Hp.Cx.fi(x), N, N, N, hhwY, hw03, N.le_refl(N), N.le_refl(N))
      +est1 = Wk.wk.stat_store_non0(Y0l, 1n, ca, ce, {==}, {==})
      +est2 = Wk.wk.stat_store_non0(Y1s, 2n, ca, za, {==}, {==})
      +est12 = {Equal.trans(Nat, R.Stat(Y2), R.Stat(Y1s), R.Stat(Y0l), est2, est1) : {R.Stat(Ys2) == R.Stat(Y0l) : Nat}}
      +efx = {Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(Y1s), Lg.St.fixed(Y0l), Lg.fixed.store(Y1s, 2n, ca, za), Lg.fixed.store(Y0l, 1n, ca, ce)) :
        {Lg.St.fixed(Ys2) == Lg.St.fixed(Y0l) : Lg.St.Fixed}}
      +hfx3 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y3), Lg.St.fixed(Ys2), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Ys2, 10n, cell),
        Equal.trans(Lg.St.Fixed, Lg.St.fixed(Ys2), Lg.St.fixed(Y0l), Lg.St.fixed(st0), efx, hfxY))
      +hout3 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y3), Lg.St.out(Ys2), Lg.St.out(st0), Wk.wk.make_st_out(Ys2, 10n, cell), houtY)
      +houtn3 = Equal.trans(U32, Lg.St.outn(Y3), Lg.St.outn(Ys2), Lg.St.outn(st0), Wk.wk.make_st_outn(Ys2, 10n, cell), houtnY)
      -IMF = {Hp.V.img(x, Lg.St.cells(Y3), tcf) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, Y3, tcf, 0n), hb) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y3)), Lg.St.cells(Y3), tcf), x) == True{} : Bool}
      +himg3 = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y3, tcf, hb, h307, himgf, hatf, hwinf, hag3, hnx3))
      +hat3 = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y3, tcf, hb, h307, himgf, hatf, hwinf, hag3, hnx3)))
      +hwin3 = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y3, tcf, hb, h307, himgf, hatf, hwinf, hag3, hnx3)))
      # the register steps after the make
      +eY3 = WP.wp.state_of_regs(Y3, YR3, WP.wp.regs_make(Ys2, 10n, cell))
      +en2 = Equal.trans(U32, U32.add(nn, 2), U32.inc(U32.inc(nn)), U32.from_nat(2n+n), wbd.u32_add_two(nn), {==})
      +he3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.add(Mc.M.g(3n), Mc.M.c(2)), Wk.wk.with_regs(Y3, YR4)),
        Some{U32.add(nn, 2)}, Some{U32.from_nat(2n+n)},
        Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(3n), Mc.M.c(2), Wk.wk.with_regs(Y3, YR4), nn, 2, Wk.wk.wr_g(True{}, Y3, YR4, 3n), {==}),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(nn, 2), U32.from_nat(2n+n), en2))
      -HDC = {Hs.Hd.tag(hd) == Mc.K.arg() : U32}
      +RST3 = Mc.M.do([Mc.M.set(2n, Mc.M.g(10n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))])
      -Qm = {s1 => Lg.Tot.go(funcs, True{}, RST3, s1, B, K, Lg.No) : Cr.Cir.State -> Type}
      +MK = {Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)} : Cr.Cir.Stmt}
      -G = Lg.Tot.go(funcs, True{}, wbd.s_bind2_w(X), Wk.wk.with_regs(Y0l, YR), B, K, Lg.No)
      wbd.hd_facts(x, sw, L, rts0, fs, chs, ce, e, ca, q, k, ax, rest, hY, G, htg => hqn => hkn => hnst => hnbd => (
        tm = Wk.wk.make4_in(funcs, True{}, x, Ys2, cregs, L, 10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0),
          hd, ca, zb, 0, Qm, hroom2, {==}, h0, Wk.wk.wr_g(True{}, Y2, YR1, 5n), Wk.wk.wr_g(True{}, Y2, YR1, 11n), {==},
          hcap => (
            +hs4 = wbd.h_arg_in_hd(x, Ys2, cregs, L, Con{Hp.Rt{Hp.Fd(2n, cy, ca), 0n, ax}, rs}, fs, Con{Hp.Ch{can, rest}, chs}, 10n,
              q, k, tb, zb, ca, Con{A.Ag{q, k, ta}, e}, hd, htg, hqn, hkn, hnst, hnbd, hs1w, hcap)
            +hs4w = {(%hwx : {Hp.H(x, Wk.wk.with_regs(Y3, cregs), Con{al, L}, Con{Hp.Rt{_, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hs4) :
              {Hp.H(x, Wk.wk.with_regs(Y3, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
            +hst3a = Wk.wk.stat_make_in(x, Ys2, cregs, 10n, cell, hfix2, hnst)
            +hst3b = {(%est12 : {Nat.is_le(R.Stat(Y3), _) == True{} : Bool}; hst3a) : {Nat.is_le(R.Stat(Y3), R.Stat(Y0l)) == True{} : Bool}}
            +hst3 = Wk.wk.nat_le_trans(R.Stat(Y3), R.Stat(Y0l), R.Stat(st0), hst3b, hstY)
            +cst = Wk.wk.with_regs(Y3, YR6)
            +hsdec = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(cst, cregs), Wk.wk.with_regs(Y3, cregs), Wk.wk.with_regs_idem(Y3, YR6, cregs)) :
                {Hp.H(x, _, Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hs4w) :
              {Hp.H(x, Wk.wk.with_regs(cst, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
            +hr6 = {Wk.wk.wr_reg(Y3, YR6, 6n) : {Lg.Reg(cst, 6n) == Some{wx} : Maybe<&2, U32>}}
            +hfix3 = Wk.wk.h_fix(x, Wk.wk.with_regs(Y3, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2, hs4w)
            +heX = hX(Y3, hfix3, hag3, hnx3)
            -QD = {st2 => &L4:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
              ({Hp.H(x, Wk.wk.with_regs(st2, cregs), L4, rs, fs, chs2) && Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(st2)) &&
                R.Shrunk(L4, Con{al, L}) && U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
                I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
               ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
                ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32}))) :
              Cr.Cir.State -> Type}
            -K16 = {s => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, s, B, K, Lg.No) : Cr.Cir.State -> Type}
            tdec = Wk.wk.dec_in(dec_fn, extra, x, cst, cregs, Con{al, L}, rs, fs, chs2, 6n, wx, 0n, ax, B, hsdec, hr6)
            twk = Lg.tot.wk.go(funcs, True{}, Mc.M.dec(6n), cst, B, B, QD, K16, Lg.No, Lg.No, Wk.wk.nat_le_refl(B),
              Z => pz => wbd.post(extra, x, cregs, rs, fs, chs, st0, N, hb, ih, e2, al, can, rest,
                ca, wx, wq, r8, r9, al, zb, za, r13, r14, r15, r16, tcf, Y3, Con{al, L}, h307, himg3, hat3, hwin3, hn4,
                hhw3, hst3, hfx3, hout3, houtn3, K, sk, Z, pz),
              k0 => y => hh => hh, tdec)
            t6 = Lg.tot.seq.go(funcs, True{}, Mc.M.dec(6n), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, cst, B, K, Lg.No, twk)
            t5 = WP.wp.set_seq_wr(funcs, True{}, 0n, X, Mc.M.do([Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), Y3, YR5, B, K, tcf, heX, {==}, t6)
            t4 = WP.wp.set_seq_wr(funcs, True{}, 3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2)), Mc.M.do([Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
              Y3, YR4, B, K, U32.from_nat(2n+n), he3, {==}, t5)
            t3 = WP.wp.set_seq_wr(funcs, True{}, 2n, Mc.M.g(10n), Mc.M.do([Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
              Y3, YR3, B, K, al, Wk.wk.wr_g(True{}, Y3, YR3, 10n), {==}, t4)
            WP.wp.tot_coerce(funcs, True{}, RST3, Y3, Wk.wk.with_regs(Y3, YR3), B, K, Lg.No, Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Y3, YR3), Y3, eY3), t3)))
        tm2 = Lg.tot.wk.go(funcs, True{}, MK, Ys2, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B, Qm, Qm,
          Lg.No, Lg.No, WP.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, hB), y => qq => qq, k0 => y => hh => hh, tm)
        tmk = Lg.tot.seq.go(funcs, True{}, MK, RST3, Ys2, B, K, Lg.No, tm2)
        tst2 = WP.wp.store_seq_wr(funcs, Y1s, YR1, 2n, Mc.M.g(5n), Mc.M.g(12n), Cr.Cir.Stmt.seq{MK, RST3}, B, K, ca, za,
          Wk.wk.wr_g(True{}, Y1s, YR1, 5n), Wk.wk.wr_g(True{}, Y1s, YR1, 12n), hca1, tmk)
        tst1 = WP.wp.store_seq_wr(funcs, Y0l, YR1, 1n, Mc.M.g(5n), Mc.M.g(2n),
          Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(12n)), Cr.Cir.Stmt.seq{MK, RST3}}, B, K, ca, ce,
          Wk.wk.wr_g(True{}, Y0l, YR1, 5n), Wk.wk.wr_g(True{}, Y0l, YR1, 2n), hcaS, tst2)
        +ef1 = Wk.wk.eval_field(True{}, 1n, Mc.M.g(5n), Wk.wk.with_regs(Y0l, YR), ca, Wk.wk.wr_g(True{}, Y0l, YR, 5n), hca0)
        WP.wp.set_seq_wr(funcs, True{}, 1n, Mc.M.f(1n, Mc.M.g(5n)),
          Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(12n)), Cr.Cir.Stmt.seq{MK, RST3}}},
          Y0l, YR, B, K, can, ef1, {==}, tst1)))

# the bind statements after the value cells are made: ca takes the env (field 1)
# and the first value (field 2, from register 11), a new argument cell (register 10)
# takes the second value (register 12) and comes before ca; then the walk goes on in X
def wbd.s_bind2_c(+X: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0)},
    Mc.M.set(2n, Mc.M.g(10n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))),
    Mc.M.set(0n, X),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

# the bind of 2 values ta (cell za, register 11) and tb (cell zb, register 12) into
# the env, then the walk of hb in the env tb, ta, e with the args rest (by the IH)
def wbd.bind2_c(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +hb: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{hb}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +wx: U32, +wq: U32,
  +r8: U32, +r9: U32, +r10: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  +za: U32, +ta: Bk.Term, +zb: U32, +tb: Bk.Term,
  +Y0: Cr.Cir.State, +L: List<&2, U32>,
  +hY: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zb, 0n, tb}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwx: {Hp.Fd(2n, Lg.St.cells(Y0), ca) == wx : U32},
  +X: Cr.Cir.Expr, +tcf: U32,
  hX: @+Y: Cr.Cir.State -> @+hfx: {Hp.Fix(x, Wk.wk.with_regs(Y, cregs)) == True{} : Bool} ->
    @+hag: {I.ImgOK.agree(x, Lg.St.cells(Y0), Lg.St.cells(Y)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(Y0), Lg.St.next(Y)) == True{} : Bool} ->
    {Cr.Cir.eval.in(True{}, X, Wk.wk.with_regs(Y, [tc, Hp.Fd(1n, Lg.St.cells(Y0), ca), R.Alloc.cell(Y0), U32.from_nat(2n+List.length(&2, A.Ag, e)), 0,
      ca, wx, wq, r8, r9, R.Alloc.cell(Y0), za, zb, r13, r14, r15, r16])) == Some{tcf} : Maybe<&2, U32>},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgf: {Hp.V.img(x, Lg.St.cells(Y0), tcf) == True{} : Bool},
  +hatf: {Hp.V.is(Hp.V.at(x, Y0, tcf, 0n), hb) == True{} : Bool},
  +hwinf: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y0)), Lg.St.cells(Y0), tcf), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(hb)), Wk.wk.pot(rest))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Y0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Y0), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Y0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Y0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Y0) == Lg.St.outn(st0) : U32},
  -K: Cr.Cir.State -> Type,
  sk: @+s4: Cr.Cir.State -> @+hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s4) == Some{1} : Maybe<&2, U32>} ->
    Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
        s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
          s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
            A.AM.walk(Hp.Cx.ds(x), hb, Con{A.Ag{q, k, tb}, Con{A.Ag{q, k, ta}, e}}, rest), s3), Lg.No), Lg.No) -> K(s4)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wbd.s_bind2_c(X),
    Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, r10, za, zb, r13, r14, r15, r16]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    K, Lg.No):
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +Y0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +n = List.length(&2, A.Ag, e)
      +nn = U32.from_nat(n)
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +e2 = {Con{A.Ag{q, k, tb}, Con{A.Ag{q, k, ta}, e}} : List<&2, A.Ag>}
      +can = Hp.Fd(1n, cy, ca)
      +rts0 = {Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zb, 0n, tb}, rs}} : List<&2, Hp.Rt>}
      +chs0 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, r10, za, zb, r13, r14, r15, r16] : List<&2, U32>}
      +YR1 = {[tc, can, ce, nn, 0, ca, wx, wq, r8, r9, r10, za, zb, r13, r14, r15, r16] : List<&2, U32>}
      +Y1s = Lg.St.store(Y0l, 1n, ca, ce)
      +Y2 = wbd.Y2(Y0l, ca, ce, za)
      +Ys2 = Wk.wk.with_regs(Y2, YR1)
      +cell = wbd.cell(Y0l, ca, zb)
      +hd = Hp.Fd(0n, cy, ca)
      +al = R.Alloc.cell(Ys2)
      +Y3 = R.Make.st(Ys2, 10n, cell)
      +YR3 = {[tc, can, ce, nn, 0, ca, wx, wq, r8, r9, al, za, zb, r13, r14, r15, r16] : List<&2, U32>}
      +YR4 = {[tc, can, al, nn, 0, ca, wx, wq, r8, r9, al, za, zb, r13, r14, r15, r16] : List<&2, U32>}
      +YR5 = {[tc, can, al, U32.from_nat(2n+n), 0, ca, wx, wq, r8, r9, al, za, zb, r13, r14, r15, r16] : List<&2, U32>}
      +YR6 = {[tcf, can, al, U32.from_nat(2n+n), 0, ca, wx, wq, r8, r9, al, za, zb, r13, r14, r15, r16] : List<&2, U32>}
      +chs2 = {Con{Hp.Ch{al, e2}, Con{Hp.Ch{can, rest}, chs}} : List<&2, Hp.Ch>}
      # the facts of ca
      +hgo = WP.wp.hgo_ca(x, sw, L, rts0, fs, chs, ce, e, ca, ag, rest, hY)
      +hca0 = Wk.wk.chs_con_cell(x, sw, ag, rest, ca, hgo)
      +hown = Wk.wk.chs_con_own(x, sw, ag, rest, ca, hgo)
      +hfix0 = Wk.wk.h_fix(x, sw, L, rts0, fs, chs0, hY)
      +him_ca = Wk.wk.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), ca, Wk.wk.fix_im_lt_fi(x, sw, hfix0),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, ny), hown))
      +hcaS = {hca0 : {Lg.St.is_cell(Wk.wk.with_regs(Y0l, YR1), ca) == True{} : Bool}}
      +hca1 = {hca0 : {Lg.St.is_cell(Wk.wk.with_regs(Y1s, YR1), ca) == True{} : Bool}}
      +hca2 = {hca0 : {Lg.St.is_cell(Ys2, ca) == True{} : Bool}}
      # the heap after the stores
      +hs1 = wbd.bind_h1(x, Y0l, cregs, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, za, ta, zb, tb, hY)
      +hs1w = {hs1 : {Hp.H(x, Wk.wk.with_regs(Ys2, cregs), L, Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{Hp.Fd(2n, cy, ca), 0n, ax}, rs}}, fs,
        Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}}) == True{} : Bool}}
      +rts1 = {Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{Hp.Fd(2n, cy, ca), 0n, ax}, rs}} : List<&2, Hp.Rt>}
      +chs1 = {Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}} : List<&2, Hp.Ch>}
      +hroom2 = Wk.wk.h_room(x, Wk.wk.with_regs(Ys2, cregs), L, rts1, fs, chs1, hs1w)
      +hfix2 = Wk.wk.h_fix(x, Wk.wk.with_regs(Ys2, cregs), L, rts1, fs, chs1, hs1w)
      # the header read of the make
      +m1 = Cr.Cir.Cells.set(cy, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cy, ca), ce))
      +ehd = Equal.trans(U32, Hp.Fd(0n, Cr.Cir.Cells.set(m1, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m1, ca), za)), ca), Hp.Fd(0n, m1, ca), hd,
        Wk.wk.fd_store_other_field(m1, 2n, ca, za, 0n, ca, {==}, {==}, {==}),
        Wk.wk.fd_store_other_field(cy, 1n, ca, ce, 0n, ca, {==}, {==}, {==}))
      +h0r = Wk.wk.eval_field(True{}, 0n, Mc.M.g(5n), Ys2, ca, Wk.wk.wr_g(True{}, Y2, YR1, 5n), hca2)
      +h0 = {(%ehd : {Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(5n)), Ys2) == Some{_} : Maybe<&2, U32>}; h0r) :
        {Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(5n)), Ys2) == Some{hd} : Maybe<&2, U32>}}
      # the image and the memory bookkeeping
      +hag1 = I.img.store(x, cy, ca, 1n, ce,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(1n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +hag2 = I.img.store(x, m1, ca, 2n, za,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(2n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +hag12 = {Wk.wk.imgok_agree_trans(x, cy, m1, Lg.St.cells(Ys2), hag1, hag2) : {I.ImgOK.agree(x, cy, Lg.St.cells(Ys2)) == True{} : Bool}}
      +hag3m = WP.wp.p2({Hp.Agree(L, Lg.St.cells(Ys2), Lg.St.cells(Y3)) == True{} : Bool}, {I.ImgOK.agree(x, Lg.St.cells(Ys2), Lg.St.cells(Y3)) == True{} : Bool},
        Wk.wk.agree_make_in(x, Ys2, cregs, L, 10n, cell, hroom2))
      +hag3 = {Wk.wk.imgok_agree_trans(x, cy, Lg.St.cells(Ys2), Lg.St.cells(Y3), hag12, hag3m) : {I.ImgOK.agree(x, Lg.St.cells(Y0l), Lg.St.cells(Y3)) == True{} : Bool}}
      +hnx3 = {Wk.wk.make_st_next_le(x, Ys2, cregs, 10n, cell, hfix2) : {U32.is_le(Lg.St.next(Y0l), Lg.St.next(Y3)) == True{} : Bool}}
      +hw3 = Wk.wk.hw_make_in(x, Ys2, cregs, L, 10n, cell, hroom2)
      +hw02 = {Wk.wk.hw_same_next(Y0l, Ys2, Hp.Cx.fi(x), N, {==}) : {R.Hw(Y0l, Ys2, Hp.Cx.fi(x), N) == True{} : Bool}}
      +hw03 = Wk.wk.hw_trans(Y0l, Ys2, Y3, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hw02, hw3, N.le_refl(N),
        N.toLe(1n+List.length(&2, U32, L), N, hB))
      +hhw3 = Wk.wk.hw_trans(st0, Y0l, Y3, Hp.Cx.fi(x), N, N, N, hhwY, hw03, N.le_refl(N), N.le_refl(N))
      +est1 = Wk.wk.stat_store_non0(Y0l, 1n, ca, ce, {==}, {==})
      +est2 = Wk.wk.stat_store_non0(Y1s, 2n, ca, za, {==}, {==})
      +est12 = {Equal.trans(Nat, R.Stat(Y2), R.Stat(Y1s), R.Stat(Y0l), est2, est1) : {R.Stat(Ys2) == R.Stat(Y0l) : Nat}}
      +efx = {Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(Y1s), Lg.St.fixed(Y0l), Lg.fixed.store(Y1s, 2n, ca, za), Lg.fixed.store(Y0l, 1n, ca, ce)) :
        {Lg.St.fixed(Ys2) == Lg.St.fixed(Y0l) : Lg.St.Fixed}}
      +hfx3 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y3), Lg.St.fixed(Ys2), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Ys2, 10n, cell),
        Equal.trans(Lg.St.Fixed, Lg.St.fixed(Ys2), Lg.St.fixed(Y0l), Lg.St.fixed(st0), efx, hfxY))
      +hout3 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y3), Lg.St.out(Ys2), Lg.St.out(st0), Wk.wk.make_st_out(Ys2, 10n, cell), houtY)
      +houtn3 = Equal.trans(U32, Lg.St.outn(Y3), Lg.St.outn(Ys2), Lg.St.outn(st0), Wk.wk.make_st_outn(Ys2, 10n, cell), houtnY)
      -IMF = {Hp.V.img(x, Lg.St.cells(Y3), tcf) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, Y3, tcf, 0n), hb) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y3)), Lg.St.cells(Y3), tcf), x) == True{} : Bool}
      +himg3 = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y3, tcf, hb, h307, himgf, hatf, hwinf, hag3, hnx3))
      +hat3 = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y3, tcf, hb, h307, himgf, hatf, hwinf, hag3, hnx3)))
      +hwin3 = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Y0l, Y3, tcf, hb, h307, himgf, hatf, hwinf, hag3, hnx3)))
      # the register steps after the make
      +eY3 = WP.wp.state_of_regs(Y3, YR3, WP.wp.regs_make(Ys2, 10n, cell))
      +en2 = Equal.trans(U32, U32.add(nn, 2), U32.inc(U32.inc(nn)), U32.from_nat(2n+n), wbd.u32_add_two(nn), {==})
      +he3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.add(Mc.M.g(3n), Mc.M.c(2)), Wk.wk.with_regs(Y3, YR4)),
        Some{U32.add(nn, 2)}, Some{U32.from_nat(2n+n)},
        Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(3n), Mc.M.c(2), Wk.wk.with_regs(Y3, YR4), nn, 2, Wk.wk.wr_g(True{}, Y3, YR4, 3n), {==}),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(nn, 2), U32.from_nat(2n+n), en2))
      -HDC = {Hs.Hd.tag(hd) == Mc.K.arg() : U32}
      +RST3 = Mc.M.do([Mc.M.set(2n, Mc.M.g(10n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))])
      -Qm = {s1 => Lg.Tot.go(funcs, True{}, RST3, s1, B, K, Lg.No) : Cr.Cir.State -> Type}
      +MK = {Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0)} : Cr.Cir.Stmt}
      -G = Lg.Tot.go(funcs, True{}, wbd.s_bind2_c(X), Wk.wk.with_regs(Y0l, YR), B, K, Lg.No)
      wbd.hd_facts(x, sw, L, rts0, fs, chs, ce, e, ca, q, k, ax, rest, hY, G, htg => hqn => hkn => hnst => hnbd => (
        tm = Wk.wk.make4_in(funcs, True{}, x, Ys2, cregs, L, 10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0),
          hd, ca, zb, 0, Qm, hroom2, {==}, h0, Wk.wk.wr_g(True{}, Y2, YR1, 5n), Wk.wk.wr_g(True{}, Y2, YR1, 12n), {==},
          hcap => (
            +hs4 = wbd.h_arg_in_hd(x, Ys2, cregs, L, Con{Hp.Rt{Hp.Fd(2n, cy, ca), 0n, ax}, rs}, fs, Con{Hp.Ch{can, rest}, chs}, 10n,
              q, k, tb, zb, ca, Con{A.Ag{q, k, ta}, e}, hd, htg, hqn, hkn, hnst, hnbd, hs1w, hcap)
            +hs4w = {(%hwx : {Hp.H(x, Wk.wk.with_regs(Y3, cregs), Con{al, L}, Con{Hp.Rt{_, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hs4) :
              {Hp.H(x, Wk.wk.with_regs(Y3, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
            +hst3a = Wk.wk.stat_make_in(x, Ys2, cregs, 10n, cell, hfix2, hnst)
            +hst3b = {(%est12 : {Nat.is_le(R.Stat(Y3), _) == True{} : Bool}; hst3a) : {Nat.is_le(R.Stat(Y3), R.Stat(Y0l)) == True{} : Bool}}
            +hst3 = Wk.wk.nat_le_trans(R.Stat(Y3), R.Stat(Y0l), R.Stat(st0), hst3b, hstY)
            +cst = Wk.wk.with_regs(Y3, YR6)
            +hsdec = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(cst, cregs), Wk.wk.with_regs(Y3, cregs), Wk.wk.with_regs_idem(Y3, YR6, cregs)) :
                {Hp.H(x, _, Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hs4w) :
              {Hp.H(x, Wk.wk.with_regs(cst, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
            +hr6 = {Wk.wk.wr_reg(Y3, YR6, 6n) : {Lg.Reg(cst, 6n) == Some{wx} : Maybe<&2, U32>}}
            +hfix3 = Wk.wk.h_fix(x, Wk.wk.with_regs(Y3, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2, hs4w)
            +heX = hX(Y3, hfix3, hag3, hnx3)
            -QD = {st2 => &L4:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
              ({Hp.H(x, Wk.wk.with_regs(st2, cregs), L4, rs, fs, chs2) && Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(st2)) &&
                R.Shrunk(L4, Con{al, L}) && U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
                I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
               ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
                ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32}))) :
              Cr.Cir.State -> Type}
            -K16 = {s => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, s, B, K, Lg.No) : Cr.Cir.State -> Type}
            tdec = Wk.wk.dec_in(dec_fn, extra, x, cst, cregs, Con{al, L}, rs, fs, chs2, 6n, wx, 0n, ax, B, hsdec, hr6)
            twk = Lg.tot.wk.go(funcs, True{}, Mc.M.dec(6n), cst, B, B, QD, K16, Lg.No, Lg.No, Wk.wk.nat_le_refl(B),
              Z => pz => wbd.post(extra, x, cregs, rs, fs, chs, st0, N, hb, ih, e2, al, can, rest,
                ca, wx, wq, r8, r9, al, za, zb, r13, r14, r15, r16, tcf, Y3, Con{al, L}, h307, himg3, hat3, hwin3, hn4,
                hhw3, hst3, hfx3, hout3, houtn3, K, sk, Z, pz),
              k0 => y => hh => hh, tdec)
            t6 = Lg.tot.seq.go(funcs, True{}, Mc.M.dec(6n), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, cst, B, K, Lg.No, twk)
            t5 = WP.wp.set_seq_wr(funcs, True{}, 0n, X, Mc.M.do([Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), Y3, YR5, B, K, tcf, heX, {==}, t6)
            t4 = WP.wp.set_seq_wr(funcs, True{}, 3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2)), Mc.M.do([Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
              Y3, YR4, B, K, U32.from_nat(2n+n), he3, {==}, t5)
            t3 = WP.wp.set_seq_wr(funcs, True{}, 2n, Mc.M.g(10n), Mc.M.do([Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
              Y3, YR3, B, K, al, Wk.wk.wr_g(True{}, Y3, YR3, 10n), {==}, t4)
            WP.wp.tot_coerce(funcs, True{}, RST3, Y3, Wk.wk.with_regs(Y3, YR3), B, K, Lg.No, Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Y3, YR3), Y3, eY3), t3)))
        tm2 = Lg.tot.wk.go(funcs, True{}, MK, Ys2, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B, Qm, Qm,
          Lg.No, Lg.No, WP.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, hB), y => qq => qq, k0 => y => hh => hh, tm)
        tmk = Lg.tot.seq.go(funcs, True{}, MK, RST3, Ys2, B, K, Lg.No, tm2)
        tst2 = WP.wp.store_seq_wr(funcs, Y1s, YR1, 2n, Mc.M.g(5n), Mc.M.g(11n), Cr.Cir.Stmt.seq{MK, RST3}, B, K, ca, za,
          Wk.wk.wr_g(True{}, Y1s, YR1, 5n), Wk.wk.wr_g(True{}, Y1s, YR1, 11n), hca1, tmk)
        tst1 = WP.wp.store_seq_wr(funcs, Y0l, YR1, 1n, Mc.M.g(5n), Mc.M.g(2n),
          Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), Cr.Cir.Stmt.seq{MK, RST3}}, B, K, ca, ce,
          Wk.wk.wr_g(True{}, Y0l, YR1, 5n), Wk.wk.wr_g(True{}, Y0l, YR1, 2n), hcaS, tst2)
        +ef1 = Wk.wk.eval_field(True{}, 1n, Mc.M.g(5n), Wk.wk.with_regs(Y0l, YR), ca, Wk.wk.wr_g(True{}, Y0l, YR, 5n), hca0)
        WP.wp.set_seq_wr(funcs, True{}, 1n, Mc.M.f(1n, Mc.M.g(5n)),
          Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), Cr.Cir.Stmt.seq{MK, RST3}}},
          Y0l, YR, B, K, can, ef1, {==}, tst1)))


# the heap of the bind of 1 value, after the two stores into ca: ca keeps the
# env (its head becomes ta), the old value of ca (at wx) a root for the dec
def wbd.bind_h0(+x: Hp.Cx, +Y0: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>,
  +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +za: U32, +ta: Bk.Term,
  +hs: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{za, 0n, ta}, rs}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}) ->
  {Hp.H(x, Wk.wk.with_regs(wbd.Y2(Y0, ca, ce, za), cregs), L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(Y0), ca), 0n, ax}, rs}, fs,
    Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(Y0), ca), rest}, chs}}) == True{} : Bool}:
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +sw = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +rts0 = {Con{Hp.Rt{za, 0n, ta}, rs} : List<&2, Hp.Rt>}
      +can = Hp.Fd(1n, cy, ca)
      +hs1 = Wk.wk.h_move_arg(x, sw, L, rts0, fs, chs, ce, e, ca, ag, rest, hs)
      +st1 = Lg.St.store(sw, 1n, ca, ce)
      +hs2 = Wk.wk.h_replace_head(x, st1, L, rs, fs, Con{Hp.Ch{can, rest}, chs}, ca, q, k, ax, e, za, ta, hs1)
      +wx1 = Hp.Fd(2n, Lg.St.cells(st1), ca)
      +ewx = Equal.trans(U32, wx1, Hp.Fd(2n, Cr.Cir.Cells.set(cy, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cy, ca), ce)), ca), Hp.Fd(2n, cy, ca),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, ca), Lg.St.cells(st1), Cr.Cir.Cells.set(cy, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cy, ca), ce)),
          RP.pr.st_store_cells(sw, 1n, ca, ce)),
        Wk.wk.fd_store_other_field(cy, 1n, ca, ce, 2n, ca, {==}, {==}, {==}))
      %ewx : {Hp.H(x, Wk.wk.with_regs(wbd.Y2(Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony}, ca, ce, za), cregs), L,
        Con{Hp.Rt{_, 0n, ax}, rs}, fs,
        Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}}) == True{} : Bool}
      hs2

# the bind statements of 1 value: ca takes the env (field 1) and the value
# (field 2, from register 11) and becomes the env; then the walk goes on in X
def wbd.s_bind1(+X: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Mc.M.set(2n, Mc.M.g(5n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
    Mc.M.set(0n, X),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

# the bind of 1 value ta (cell za, register 11) into the env; kont gets the
# heap after the dec (the env ta, e at ca; the args rest at Fd(1, ca)) and the facts of the stores
def wbd.bind1(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +wx: U32, +wq: U32,
  +r8: U32, +r9: U32, +r10: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32, +r16: U32, +za: U32, +ta: Bk.Term,
  +Y0: Cr.Cir.State, +L: List<&2, U32>, +B: Nat, -K: Cr.Cir.State -> Type,
  +hY: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{za, 0n, ta}, rs}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwx: {Hp.Fd(2n, Lg.St.cells(Y0), ca) == wx : U32},
  +X: Cr.Cir.Expr, +tcf: U32,
  +hX: {Cr.Cir.eval.in(True{}, X, Wk.wk.with_regs(wbd.Y2(Y0, ca, ce, za), [tc, Hp.Fd(1n, Lg.St.cells(Y0), ca), ca, U32.from_nat(1n+List.length(&2, A.Ag, e)), 0,
      ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16])) == Some{tcf} : Maybe<&2, U32>},
  kont: @+Z: Cr.Cir.State ->
    @pz: (&L4:List<&2, U32> -> {Lg.St.regs(Z) == [tcf, Hp.Fd(1n, Lg.St.cells(Y0), ca), ca, U32.from_nat(1n+List.length(&2, A.Ag, e)), 0,
      ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16] : List<&2, U32>} &
      ({Hp.H(x, Wk.wk.with_regs(Z, cregs), L4, rs, fs, Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(Y0), ca), rest}, chs}}) &&
        Hp.Agree(L4, Lg.St.cells(wbd.Y2(Y0, ca, ce, za)), Lg.St.cells(Z)) &&
        R.Shrunk(L4, L) && U32.is_eq(Lg.St.next(Z), Lg.St.next(Y0)) && Nat.is_le(R.Stat(Z), R.Stat(wbd.Y2(Y0, ca, ce, za))) &&
        I.ImgOK.agree(x, Lg.St.cells(wbd.Y2(Y0, ca, ce, za)), Lg.St.cells(Z)) == True{} : Bool} &
       ({Lg.St.fixed(Z) == Lg.St.fixed(wbd.Y2(Y0, ca, ce, za)) : Lg.St.Fixed} &
        ({Lg.St.out(Z) == Lg.St.out(wbd.Y2(Y0, ca, ce, za)) : List<&2, Word(8n)>} & {Lg.St.outn(Z) == Lg.St.outn(wbd.Y2(Y0, ca, ce, za)) : U32})))) ->
    @+hag: {I.ImgOK.agree(x, Lg.St.cells(Y0), Lg.St.cells(wbd.Y2(Y0, ca, ce, za))) == True{} : Bool} ->
    @+est: {R.Stat(wbd.Y2(Y0, ca, ce, za)) == R.Stat(Y0) : Nat} ->
    @+efx: {Lg.St.fixed(wbd.Y2(Y0, ca, ce, za)) == Lg.St.fixed(Y0) : Lg.St.Fixed} ->
    Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, Z, B, K, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wbd.s_bind1(X),
    Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16]), B, K, Lg.No):
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +Y0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +n = List.length(&2, A.Ag, e)
      +nn = U32.from_nat(n)
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +can = Hp.Fd(1n, cy, ca)
      +rts0 = {Con{Hp.Rt{za, 0n, ta}, rs} : List<&2, Hp.Rt>}
      +chs0 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +chs2 = {Con{Hp.Ch{ca, Con{A.Ag{q, k, ta}, e}}, Con{Hp.Ch{can, rest}, chs}} : List<&2, Hp.Ch>}
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16] : List<&2, U32>}
      +YR1 = {[tc, can, ce, nn, 0, ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16] : List<&2, U32>}
      +YR3 = {[tc, can, ca, nn, 0, ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16] : List<&2, U32>}
      +YR5 = {[tc, can, ca, U32.from_nat(1n+n), 0, ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16] : List<&2, U32>}
      +YR6 = {[tcf, can, ca, U32.from_nat(1n+n), 0, ca, wx, wq, r8, r9, r10, za, r12, r13, r14, r15, r16] : List<&2, U32>}
      +Y1s = Lg.St.store(Y0l, 1n, ca, ce)
      +Y2 = wbd.Y2(Y0l, ca, ce, za)
      +hgo = WP.wp.hgo_ca(x, sw, L, rts0, fs, chs, ce, e, ca, ag, rest, hY)
      +hca0 = Wk.wk.chs_con_cell(x, sw, ag, rest, ca, hgo)
      +hown = Wk.wk.chs_con_own(x, sw, ag, rest, ca, hgo)
      +hfix0 = Wk.wk.h_fix(x, sw, L, rts0, fs, chs0, hY)
      +him_ca = Wk.wk.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), ca, Wk.wk.fix_im_lt_fi(x, sw, hfix0),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, ny), hown))
      +hcaS = {hca0 : {Lg.St.is_cell(Wk.wk.with_regs(Y0l, YR1), ca) == True{} : Bool}}
      +hca1 = {hca0 : {Lg.St.is_cell(Wk.wk.with_regs(Y1s, YR1), ca) == True{} : Bool}}
      +hs1 = wbd.bind_h0(x, Y0l, cregs, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, za, ta, hY)
      +m1 = Cr.Cir.Cells.set(cy, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cy, ca), ce))
      +hag1 = I.img.store(x, cy, ca, 1n, ce,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(1n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +hag2 = I.img.store(x, m1, ca, 2n, za,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(2n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +hag12 = {Wk.wk.imgok_agree_trans(x, cy, m1, Lg.St.cells(Y2), hag1, hag2) : {I.ImgOK.agree(x, Lg.St.cells(Y0l), Lg.St.cells(Y2)) == True{} : Bool}}
      +est1 = Wk.wk.stat_store_non0(Y0l, 1n, ca, ce, {==}, {==})
      +est2 = Wk.wk.stat_store_non0(Y1s, 2n, ca, za, {==}, {==})
      +est12 = {Equal.trans(Nat, R.Stat(Y2), R.Stat(Y1s), R.Stat(Y0l), est2, est1) : {R.Stat(Y2) == R.Stat(Y0l) : Nat}}
      +efx = {Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(Y1s), Lg.St.fixed(Y0l), Lg.fixed.store(Y1s, 2n, ca, za), Lg.fixed.store(Y0l, 1n, ca, ce)) :
        {Lg.St.fixed(Y2) == Lg.St.fixed(Y0l) : Lg.St.Fixed}}
      +hs1w = {(%hwx : {Hp.H(x, Wk.wk.with_regs(Y2, cregs), L, Con{Hp.Rt{_, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hs1) :
        {Hp.H(x, Wk.wk.with_regs(Y2, cregs), L, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
      +cst = Wk.wk.with_regs(Y2, YR6)
      +hsdec = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(cst, cregs), Wk.wk.with_regs(Y2, cregs), Wk.wk.with_regs_idem(Y2, YR6, cregs)) :
          {Hp.H(x, _, L, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hs1w) :
        {Hp.H(x, Wk.wk.with_regs(cst, cregs), L, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
      +hr6 = {Wk.wk.wr_reg(Y2, YR6, 6n) : {Lg.Reg(cst, 6n) == Some{wx} : Maybe<&2, U32>}}
      -QD = {st2 => &L4:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
        ({Hp.H(x, Wk.wk.with_regs(st2, cregs), L4, rs, fs, chs2) && Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(st2)) &&
          R.Shrunk(L4, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
          I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
         ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
          ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32}))) :
        Cr.Cir.State -> Type}
      -K16 = {s => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, s, B, K, Lg.No) : Cr.Cir.State -> Type}
      tdec = Wk.wk.dec_in(dec_fn, extra, x, cst, cregs, L, rs, fs, chs2, 6n, wx, 0n, ax, B, hsdec, hr6)
      twk = Lg.tot.wk.go(funcs, True{}, Mc.M.dec(6n), cst, B, B, QD, K16, Lg.No, Lg.No, Wk.wk.nat_le_refl(B),
        Z => pz => kont(Z, pz, hag12, est12, efx), k0 => y => hh => hh, tdec)
      t6 = Lg.tot.seq.go(funcs, True{}, Mc.M.dec(6n), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, cst, B, K, Lg.No, twk)
      t5 = WP.wp.set_seq_wr(funcs, True{}, 0n, X, Mc.M.do([Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), Y2, YR5, B, K, tcf, hX, {==}, t6)
      +he3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.add(Mc.M.g(3n), Mc.M.c(1)), Wk.wk.with_regs(Y2, YR3)),
        Some{U32.add(nn, 1)}, Some{U32.from_nat(1n+n)},
        Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(3n), Mc.M.c(1), Wk.wk.with_regs(Y2, YR3), nn, 1, Wk.wk.wr_g(True{}, Y2, YR3, 3n), {==}),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(nn, 1), U32.from_nat(1n+n), Wk.wk.u32_add_one(nn)))
      t4 = WP.wp.set_seq_wr(funcs, True{}, 3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1)), Mc.M.do([Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
        Y2, YR3, B, K, U32.from_nat(1n+n), he3, {==}, t5)
      t3 = WP.wp.set_seq_wr(funcs, True{}, 2n, Mc.M.g(5n), Mc.M.do([Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
        Y2, YR1, B, K, ca, Wk.wk.wr_g(True{}, Y2, YR1, 5n), {==}, t4)
      +RST = {Mc.M.do([Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]) : Cr.Cir.Stmt}
      tst2 = WP.wp.store_seq_wr(funcs, Y1s, YR1, 2n, Mc.M.g(5n), Mc.M.g(11n), RST, B, K, ca, za,
        Wk.wk.wr_g(True{}, Y1s, YR1, 5n), Wk.wk.wr_g(True{}, Y1s, YR1, 11n), hca1, t3)
      tst1 = WP.wp.store_seq_wr(funcs, Y0l, YR1, 1n, Mc.M.g(5n), Mc.M.g(2n),
        Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), RST}, B, K, ca, ce,
        Wk.wk.wr_g(True{}, Y0l, YR1, 5n), Wk.wk.wr_g(True{}, Y0l, YR1, 2n), hcaS, tst2)
      +ef1 = Wk.wk.eval_field(True{}, 1n, Mc.M.g(5n), Wk.wk.with_regs(Y0l, YR), ca, Wk.wk.wr_g(True{}, Y0l, YR, 5n), hca0)
      WP.wp.set_seq_wr(funcs, True{}, 1n, Mc.M.f(1n, Mc.M.g(5n)),
        Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), RST}},
        Y0l, YR, B, K, can, ef1, {==}, tst1)

# the heap of a new argument cell before ca (header hd, the value za) and the
# store of zt into ca: the args ta, tt, rest at the new cell, the old value of ca a root
def wbd.push_h(+x: Hp.Cx, +Y0: Cr.Cir.State, +YR: List<&2, U32>, +cregs: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +za: U32, +ta: Bk.Term, +zt: U32, +tt: Bk.Term, +hd: U32,
  +htg: {Hs.Hd.tag(hd) == Mc.K.arg() : U32},
  +hqn: {Hs.Hd.q(hd) == Mc.Img.quan(q) : U32},
  +hkn: {Hs.Hd.has(hd, Mc.F.known()) == k : Bool},
  +hnst: {Hs.Hd.has(hd, Mc.F.static()) == False{} : Bool},
  +hnbd: {Hs.Hd.has(hd, Mc.F.build()) == False{} : Bool},
  +hY: {Hp.H(x, Wk.wk.with_regs(Wk.wk.with_regs(Y0, YR), cregs), L2, Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zt, 0n, tt}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(R.Make.st(Wk.wk.with_regs(Y0, YR), 10n, Cr.Cir.Cell{hd, ca, za, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, Wk.wk.with_regs(Lg.St.store(R.Make.st(Wk.wk.with_regs(Y0, YR), 10n, Cr.Cir.Cell{hd, ca, za, 0}), 2n, ca, zt), cregs),
    Con{R.Alloc.cell(Wk.wk.with_regs(Y0, YR)), L2},
    Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(Wk.wk.with_regs(Y0, YR)), ca), 0n, ax}, rs}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{R.Alloc.cell(Wk.wk.with_regs(Y0, YR)),
      Con{A.Ag{q, k, ta}, Con{A.Ag{q, k, tt}, rest}}}, chs}}) == True{} : Bool}:
  match Y0:
    case Cr.Cir.State{_, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +sw = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +ag = {A.Ag{q, k, ta} : A.Ag}
      +tw = ax
      +cell = {Cr.Cir.Cell{hd, ca, za, 0} : Cr.Cir.Cell}
      +al = R.Alloc.cell(sw)
      +wx2 = Hp.Fd(2n, cy, ca)
      +xs = {Con{A.Ag{q, k, tt}, rest} : List<&2, A.Ag>}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}} : List<&2, Hp.Ch>}
      +rts1 = {Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zt, 0n, tt}, rs}} : List<&2, Hp.Rt>}
      +hroom = Wk.wk.h_room(x, swc, L2, rts1, fs, chs1, hY)
      +hnot = WP.wp.p1({K.Mem(L2, al) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), al) == True{} : Bool},
        Wk.wk.alloc_not_in_L(x, swc, L2, hroom))
      +hmem = WP.wp.mem_ca(x, swc, L2, rts1, fs, chs, ce, e, ca, q, k, tw, rest, hY)
      +hne = WP.wp.mem_ne(L2, ca, al, hmem, hnot)
      +ecomm = Wk.wk.make_store_comm(sw, 10n, cell, 2n, ca, zt, hne)
      +ha = Hp.h.rts_swap(x, swc, L2, [], Hp.Rt{za, 0n, ta}, Hp.Rt{zt, 0n, tt}, rs, fs, chs1, hY)
      +hb = Hp.h.chs_swap(x, swc, L2, Con{Hp.Rt{zt, 0n, tt}, Con{Hp.Rt{za, 0n, ta}, rs}}, fs, [],
        Hp.Ch{ce, e}, Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs, ha)
      +hc = Wk.wk.h_replace_head(x, swc, L2, Con{Hp.Rt{za, 0n, ta}, rs}, fs, Con{Hp.Ch{ce, e}, chs}, ca, q, k, tw, rest, zt, tt, hb)
      +sts = Lg.St.store(swc, 2n, ca, zt)
      +hdd = Hp.h.rts_swap(x, sts, L2, [], Hp.Rt{wx2, 0n, tw}, Hp.Rt{za, 0n, ta}, rs, fs,
        Con{Hp.Ch{ca, xs}, Con{Hp.Ch{ce, e}, chs}}, hc)
      +cst = Lg.St.store(sw, 2n, ca, zt)
      +enx = Equal.trans(U32, Lg.St.next(R.Make.st(cst, 10n, cell)), Lg.St.next(Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, zt)),
        Lg.St.next(R.Make.st(sw, 10n, cell)),
        Equal.cong(Cr.Cir.State, U32, z => Lg.St.next(z), R.Make.st(cst, 10n, cell), Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, zt),
          Equal.sym(Cr.Cir.State, Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, zt), R.Make.st(cst, 10n, cell), ecomm)),
        RP.pr.st_store_next(R.Make.st(sw, 10n, cell), 2n, ca, zt))
      +hcap2 = {(%Equal.sym(U32, Lg.St.next(R.Make.st(cst, 10n, cell)), Lg.St.next(R.Make.st(sw, 10n, cell)), enx) :
          {U32.is_le(_, 268435456) == True{} : Bool}; hcap) :
        {U32.is_le(Lg.St.next(R.Make.st(cst, 10n, cell)), 268435456) == True{} : Bool}}
      +he = wbd.h_arg_in_hd(x, cst, cregs, L2, Con{Hp.Rt{wx2, 0n, tw}, rs}, fs, Con{Hp.Ch{ce, e}, chs}, 10n, q, k, ta, za, ca, xs, hd, htg, hqn, hkn, hnst, hnbd, hdd, hcap2)
      +hf = Hp.h.chs_swap(x, Wk.wk.with_regs(R.Make.st(cst, 10n, cell), cregs), Con{al, L2}, Con{Hp.Rt{wx2, 0n, tw}, rs}, fs, [],
        Hp.Ch{al, Con{ag, xs}}, Hp.Ch{ce, e}, chs, he)
      (%Equal.sym(Cr.Cir.State, Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, zt), R.Make.st(cst, 10n, cell), ecomm) :
        {Hp.H(x, Wk.wk.with_regs(_, cregs), Con{al, L2}, Con{Hp.Rt{wx2, 0n, tw}, rs}, fs,
          Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, Con{ag, xs}}, chs}}) == True{} : Bool};
        hf)

# a new argument cell before ca (ca's header, the value za of register 11), the
# store of zt (register 14) into ca, then the walk goes on in X with the args ta, tt, rest
def wbd.s_push(+X: Cr.Cir.Expr) -> Cr.Cir.Stmt:
  Mc.M.do([
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)},
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)),
    Mc.M.set(1n, Mc.M.g(10n)),
    Mc.M.set(0n, X),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

# the arg ax at ca splits into ta (cell za, register 11) and tt (cell zt, register
# 14): a new argument cell for ta before ca, ca takes tt; then the walk of hb in e
# with the args ta, tt, rest (by the IH)
def wbd.push(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +hb: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{hb}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +wx: U32, +wq: U32,
  +r8: U32, +r9: U32, +r10: U32, +r12: U32, +r13: U32, +r15: U32, +r16: U32,
  +za: U32, +ta: Bk.Term, +zt: U32, +tt: Bk.Term,
  +Y0: Cr.Cir.State, +L: List<&2, U32>,
  +hY: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zt, 0n, tt}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwx: {Hp.Fd(2n, Lg.St.cells(Y0), ca) == wx : U32},
  +X: Cr.Cir.Expr, +tcf: U32,
  hX: @+Y: Cr.Cir.State -> @+hfx: {Hp.Fix(x, Wk.wk.with_regs(Y, cregs)) == True{} : Bool} ->
    @+hag: {I.ImgOK.agree(x, Lg.St.cells(Y0), Lg.St.cells(Y)) == True{} : Bool} ->
    @+hnx: {U32.is_le(Lg.St.next(Y0), Lg.St.next(Y)) == True{} : Bool} ->
    {Cr.Cir.eval.in(True{}, X, Wk.wk.with_regs(Y, [tc, R.Alloc.cell(Y0), ce, U32.from_nat(List.length(&2, A.Ag, e)), 0,
      ca, wx, wq, r8, r9, R.Alloc.cell(Y0), za, r12, r13, zt, r15, r16])) == Some{tcf} : Maybe<&2, U32>},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgf: {Hp.V.img(x, Lg.St.cells(Y0), tcf) == True{} : Bool},
  +hatf: {Hp.V.is(Hp.V.at(x, Y0, tcf, 0n), hb) == True{} : Bool},
  +hwinf: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y0)), Lg.St.cells(Y0), tcf), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(hb)), Wk.wk.pot(Con{A.Ag{q, k, ta}, Con{A.Ag{q, k, tt}, rest}}))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Y0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Y0), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Y0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Y0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Y0) == Lg.St.outn(st0) : U32},
  -K: Cr.Cir.State -> Type,
  sk: @+s4: Cr.Cir.State -> @+hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s4) == Some{1} : Maybe<&2, U32>} ->
    Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
        s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
          s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
            A.AM.walk(Hp.Cx.ds(x), hb, e, Con{A.Ag{q, k, ta}, Con{A.Ag{q, k, tt}, rest}}), s3), Lg.No), Lg.No) -> K(s4)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wbd.s_push(X),
    Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, r10, za, r12, r13, zt, r15, r16]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    K, Lg.No):
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, r10, za, r12, r13, zt, r15, r16] : List<&2, U32>}
      +Y0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +Ys = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +ys2 = {Con{A.Ag{q, k, ta}, Con{A.Ag{q, k, tt}, rest}} : List<&2, A.Ag>}
      +hd = Hp.Fd(0n, cy, ca)
      +cell = {Cr.Cir.Cell{hd, ca, za, 0} : Cr.Cir.Cell}
      +al = R.Alloc.cell(Ys)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +chs2 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, ys2}, chs}} : List<&2, Hp.Ch>}
      +rts1 = {Con{Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zt, 0n, tt}, rs}} : List<&2, Hp.Rt>}
      +hroom = Wk.wk.h_room(x, swc, L, rts1, fs, chs1, hY)
      +hfixY = Wk.wk.h_fix(x, swc, L, rts1, fs, chs1, hY)
      +hgo = WP.wp.hgo_ca(x, swc, L, rts1, fs, chs, ce, e, ca, ag, rest, hY)
      +hcaY = Wk.wk.chs_con_cell(x, swc, ag, rest, ca, hgo)
      +hown = Wk.wk.chs_con_own(x, swc, ag, rest, ca, hgo)
      +h0 = {Wk.wk.eval_field(True{}, 0n, Mc.M.g(5n), Ys, ca, Wk.wk.wr_g(True{}, Y0l, YR, 5n), hcaY) :
        {Cr.Cir.eval.in(True{}, Mc.M.f(0n, Mc.M.g(5n)), Ys) == Some{hd} : Maybe<&2, U32>}}
      # the state after the make
      +Y1 = R.Make.st(Ys, 10n, cell)
      +YR1 = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, al, za, r12, r13, zt, r15, r16] : List<&2, U32>}
      +eY1 = WP.wp.state_of_regs(Y1, YR1, WP.wp.regs_make(Ys, 10n, cell))
      +hle1 = Wk.wk.make_st_next_le(x, Ys, cregs, 10n, cell, hfixY)
      +hca1 = WP.wp.cell_wr(Y1, YR1, ca, WP.wp.is_cell_mk(Ys, 10n, cell, ca, hle1, hcaY))
      +Y2 = Lg.St.store(Y1, 2n, ca, zt)
      +YR2 = {[tc, al, ce, nn, 0, ca, wx, wq, r8, r9, al, za, r12, r13, zt, r15, r16] : List<&2, U32>}
      +YR3 = {[tcf, al, ce, nn, 0, ca, wx, wq, r8, r9, al, za, r12, r13, zt, r15, r16] : List<&2, U32>}
      +cst = Wk.wk.with_regs(Y2, YR3)
      # the heap
      +estore_nx = RP.pr.st_store_next(Y1, 2n, ca, zt)
      +hnx12 = {(%Equal.sym(U32, Lg.St.next(Y2), Lg.St.next(Y1), estore_nx) : {U32.is_le(Lg.St.next(Ys), _) == True{} : Bool}; hle1) :
        {U32.is_le(Lg.St.next(Ys), Lg.St.next(Y2)) == True{} : Bool}}
      +estore_out = RP.pr.st_store_out(Y1, 2n, ca, zt)
      +hag1 = WP.wp.p2({Hp.Agree(L, cy, Lg.St.cells(Y1)) == True{} : Bool}, {I.ImgOK.agree(x, cy, Lg.St.cells(Y1)) == True{} : Bool},
        Wk.wk.agree_make_in(x, Ys, cregs, L, 10n, cell, hroom))
      +him_ca = Wk.wk.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), ca, Wk.wk.fix_im_lt_fi(x, swc, hfixY),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, Lg.St.next(swc)), hown))
      +hag12r = I.img.store(x, Lg.St.cells(Y1), ca, 2n, zt,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(2n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +SET = Cr.Cir.Cells.set(Lg.St.cells(Y1), ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(Y1), ca), zt))
      +hag12 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(Y2), SET, RP.pr.st_store_cells(Y1, 2n, ca, zt)) :
          {I.ImgOK.agree(x, Lg.St.cells(Y1), _) == True{} : Bool}; hag12r) :
        {I.ImgOK.agree(x, Lg.St.cells(Y1), Lg.St.cells(Y2)) == True{} : Bool}}
      +hagY2 = Wk.wk.imgok_agree_trans(x, cy, Lg.St.cells(Y1), Lg.St.cells(Y2), hag1, hag12)
      +hw1 = Wk.wk.hw_make_in(x, Ys, cregs, L, 10n, cell, hroom)
      +hw01 = Wk.wk.hw_trans(st0, Ys, Y1, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hhwY, hw1, N.le_refl(N),
        N.toLe(1n+List.length(&2, U32, L), N, hB))
      +hhw2 = Wk.wk.hw_trans(st0, Y1, Y2, Hp.Cx.fi(x), N, N, N, hw01, Wk.wk.hw_same_next(Y1, Y2, Hp.Cx.fi(x), N, estore_nx),
        N.le_refl(N), N.le_refl(N))
      +est2 = Wk.wk.stat_store_non0(Y1, 2n, ca, zt, {==}, {==})
      +hfx2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(Y1), Lg.St.fixed(st0), Lg.fixed.store(Y1, 2n, ca, zt),
        Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y1), Lg.St.fixed(Ys), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Ys, 10n, cell), hfxY))
      +hout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y2), Lg.St.out(Y1), Lg.St.out(st0), estore_out,
        Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y1), Lg.St.out(Ys), Lg.St.out(st0), Wk.wk.make_st_out(Ys, 10n, cell), houtY))
      +houtn2 = Equal.trans(U32, Lg.St.outn(Y2), Lg.St.outn(Y1), Lg.St.outn(st0), RP.pr.st_store_outn(Y1, 2n, ca, zt),
        Equal.trans(U32, Lg.St.outn(Y1), Lg.St.outn(Ys), Lg.St.outn(st0), Wk.wk.make_st_outn(Ys, 10n, cell), houtnY))
      -IMF = {Hp.V.img(x, Lg.St.cells(Y2), tcf) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, Y2, tcf, 0n), hb) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y2)), Lg.St.cells(Y2), tcf), x) == True{} : Bool}
      +himg2 = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_keep(x, Ys, Y2, tcf, hb, h307, himgf, hatf, hwinf, hagY2, hnx12))
      +hat2 = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Ys, Y2, tcf, hb, h307, himgf, hatf, hwinf, hagY2, hnx12)))
      +hwin2 = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Ys, Y2, tcf, hb, h307, himgf, hatf, hwinf, hagY2, hnx12)))
      -QD = {st2 => &L4:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
        ({Hp.H(x, Wk.wk.with_regs(st2, cregs), L4, rs, fs, chs2) && Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(st2)) &&
          R.Shrunk(L4, Con{al, L}) && U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
          I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
         ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
          ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32}))) :
        Cr.Cir.State -> Type}
      -K16 = {s => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, s, B, K, Lg.No) : Cr.Cir.State -> Type}
      +RST = Mc.M.do([Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)), Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))])
      -Qm = {s1 => Lg.Tot.go(funcs, True{}, RST, s1, B, K, Lg.No) : Cr.Cir.State -> Type}
      +MK = {Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)} : Cr.Cir.Stmt}
      -G = Lg.Tot.go(funcs, True{}, wbd.s_push(X), Ys, B, K, Lg.No)
      wbd.hd_facts(x, swc, L, rts1, fs, chs, ce, e, ca, q, k, ax, rest, hY, G, htg => hqn => hkn => hnst => hnbd => (
        tm = Wk.wk.make4_in(funcs, True{}, x, Ys, cregs, L, 10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0),
          hd, ca, za, 0, Qm, hroom, {==}, h0, Wk.wk.wr_g(True{}, Y0l, YR, 5n), Wk.wk.wr_g(True{}, Y0l, YR, 11n), {==},
          hcap => (
            +hsY2 = wbd.push_h(x, Y0l, YR, cregs, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, za, ta, zt, tt, hd,
              htg, hqn, hkn, hnst, hnbd, hY, hcap)
            +hsY2w = {(%hwx : {Hp.H(x, Wk.wk.with_regs(Y2, cregs), Con{al, L}, Con{Hp.Rt{_, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hsY2) :
              {Hp.H(x, Wk.wk.with_regs(Y2, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
            +hsdec = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(cst, cregs), Wk.wk.with_regs(Y2, cregs), Wk.wk.with_regs_idem(Y2, YR3, cregs)) :
                {Hp.H(x, _, Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hsY2w) :
              {Hp.H(x, Wk.wk.with_regs(cst, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
            +hr6 = {Wk.wk.wr_reg(Y2, YR3, 6n) : {Lg.Reg(cst, 6n) == Some{wx} : Maybe<&2, U32>}}
            +hst1 = Wk.wk.stat_make_in(x, Ys, cregs, 10n, cell, hfixY, hnst)
            +hst2 = {(%Equal.sym(Nat, R.Stat(Y2), R.Stat(Y1), est2) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool};
                Wk.wk.nat_le_trans(R.Stat(Y1), R.Stat(Ys), R.Stat(st0), hst1, hstY)) :
              {Nat.is_le(R.Stat(Y2), R.Stat(st0)) == True{} : Bool}}
            +hfix2 = Wk.wk.h_fix(x, Wk.wk.with_regs(Y2, cregs), Con{al, L}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2, hsY2w)
            +heX = hX(Y2, hfix2, hagY2, hnx12)
            tdec = Wk.wk.dec_in(dec_fn, extra, x, cst, cregs, Con{al, L}, rs, fs, chs2, 6n, wx, 0n, ax, B, hsdec, hr6)
            twk = Lg.tot.wk.go(funcs, True{}, Mc.M.dec(6n), cst, B, B, QD, K16, Lg.No, Lg.No, Wk.wk.nat_le_refl(B),
              Z => pz => wbd.post(extra, x, cregs, rs, fs, chs, st0, N, hb, ih, e, ce, al, ys2,
                ca, wx, wq, r8, r9, al, za, r12, r13, zt, r15, r16, tcf, Y2, Con{al, L}, h307, himg2, hat2, hwin2, hn4,
                hhw2, hst2, hfx2, hout2, houtn2, K, sk, Z, pz),
              k0 => y => hh => hh, tdec)
            t6 = Lg.tot.seq.go(funcs, True{}, Mc.M.dec(6n), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, cst, B, K, Lg.No, twk)
            t4 = WP.wp.set_seq_wr(funcs, True{}, 0n, X, Mc.M.do([Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), Y2, YR2, B, K, tcf, heX, {==}, t6)
            t3 = WP.wp.set_seq_wr(funcs, True{}, 1n, Mc.M.g(10n), Mc.M.do([Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
              Y2, YR1, B, K, al, Wk.wk.wr_g(True{}, Y2, YR1, 10n), {==}, t4)
            t1 = WP.wp.store_seq_wr(funcs, Y1, YR1, 2n, Mc.M.g(5n), Mc.M.g(14n),
              Mc.M.do([Mc.M.set(1n, Mc.M.g(10n)), Mc.M.set(0n, X), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
              B, K, ca, zt, Wk.wk.wr_g(True{}, Y1, YR1, 5n), Wk.wk.wr_g(True{}, Y1, YR1, 14n), hca1, t3)
            WP.wp.tot_coerce(funcs, True{}, RST, Y1, Wk.wk.with_regs(Y1, YR1), B, K, Lg.No, Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Y1, YR1), Y1, eY1), t1)))
        tm2 = Lg.tot.wk.go(funcs, True{}, MK, Ys, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B, Qm, Qm,
          Lg.No, Lg.No, WP.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N, hB), y => qq => qq, k0 => y => hh => hh, tm)
        Lg.tot.seq.go(funcs, True{}, MK, RST, Ys, B, K, Lg.No, tm2)))


# CASE2 (the bind of the head and two new argument cells)
# -------------------------------------------------------

# a store does not move the allocation cell
def wbd.alloc_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {R.Alloc.cell(Lg.St.store(st, k, c, v)) == R.Alloc.cell(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the allocation cell does not look at the registers
def wbd.alloc_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {R.Alloc.cell(Wk.wk.with_regs(st, regs)) == R.Alloc.cell(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# Room after a make, in a state with any registers (as wbd.h_arg_in_hd)
def wbd.room_make_in(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hroom: {Hp.Room(x, Wk.wk.with_regs(cst, cregs), L) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(R.Make.st(cst, r, v)), 268435456) == True{} : Bool}) ->
  {Hp.Room(x, Wk.wk.with_regs(R.Make.st(cst, r, v), cregs), Con{R.Alloc.cell(cst), L}) == True{} : Bool}:
  +sw = Wk.wk.with_regs(cst, cregs)
  +hfix = K.bool.and_r(Hp.Part(x, sw, L), Hp.Fix(x, sw), hroom)
  +hnr = Wk.wk.fix_nregs(x, sw, hfix)
  +hdx_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), Lg.St.nregs(sw)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), Lg.St.nregs(sw), Mc.Mach.regs(), hnr), {==})
  +hdx_some = Lg.reg.some(sw, Mc.R.dx(), hdx_lt)
  +old_dx = Lg.St.reg(sw, Mc.R.dx())
  +efree = Wk.wk.with_regs_free(cst, cregs)
  +enext = Wk.wk.with_regs_next(cst, cregs)
  +eac = Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.free(sw)), Lg.St.next(sw), Lg.St.free(sw)),
    Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(sw), Lg.St.free(cst)),
    Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(cst), Lg.St.free(cst)),
    Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), Lg.St.next(sw), z), Lg.St.free(sw), Lg.St.free(cst), efree),
    Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), z, Lg.St.free(cst)), Lg.St.next(sw), Lg.St.next(cst), enext))
  +enx_m = Wk.wk.make_st_next_with_regs(cst, cregs, r, v)
  +hcap_sw = {(%Equal.sym(U32, Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), Lg.St.next(R.Make.st(cst, r, v)), enx_m) :
    {U32.is_le(_, 268435456) == True{} : Bool}; hcap) : {U32.is_le(Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), 268435456) == True{} : Bool}}
  +L1 = {Con{R.Alloc.cell(sw), L} : List<&2, U32>}
  +hr1 = RP.pr.fresh_room(x, sw, L, Mc.R.dx(), v, hroom, {==}, hcap_sw)
  +hr2 = Equal.trans(Bool, Hp.Room(x, Lg.St.set(R.Make.st(sw, Mc.R.dx(), v), Mc.R.dx(), old_dx), L1), Hp.Room(x, R.Make.st(sw, Mc.R.dx(), v), L1), True{},
    RP.pr.room_set_eq(x, R.Make.st(sw, Mc.R.dx(), v), L1, Mc.R.dx(), old_dx), hr1)
  +hr3 = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(R.Make.st(cst, r, v), cregs), Lg.St.set(R.Make.st(sw, Mc.R.dx(), v), Mc.R.dx(), old_dx),
    Wk.wk.with_regs_make_st(cst, cregs, r, v, old_dx, {(%Wk.wk.with_regs_get(cst, cregs, Mc.R.dx()) : {_ == Some{old_dx} : Maybe<&2, U32>}; hdx_some) : {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>}})) :
    {Hp.Room(x, _, L1) == True{} : Bool}; hr2) :
    {Hp.Room(x, Wk.wk.with_regs(R.Make.st(cst, r, v), cregs), L1) == True{} : Bool}}
  %eac : {Hp.Room(x, Wk.wk.with_regs(R.Make.st(cst, r, v), cregs), Con{_, L}) == True{} : Bool}
  hr3

# the statements of CASE2 after register 15 takes ca's header: a new argument
# cell for () before ca's next, a new argument cell for zb (register 12) before it,
# ca takes the env and za (register 11); then the walk goes on in register 14
def wbd.s_bindp() -> Cr.Cir.Stmt:
  Mc.M.do([
    Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.f(1n, Mc.M.g(5n)), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)},
    Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.g(10n), Mc.M.g(12n), Mc.M.c(0)},
    Mc.M.set(1n, Mc.M.g(10n)),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Mc.M.set(2n, Mc.M.g(5n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
    Mc.M.set(0n, Mc.M.g(14n)),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

# the bind of ta (cell za, register 11) into ca, which becomes the env, and two new
# argument cells for tb (cell zb, register 12) and () before ca's next; then the walk
# of hb (register 14) in the env ta, e with the args tb, (), rest (by the IH)
def wbd.bindp(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +hb: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{hb}),
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +wx: U32, +wq: U32,
  +r8: U32, +r9: U32, +r10: U32, +r13: U32, +r14: U32, +r16: U32,
  +za: U32, +ta: Bk.Term, +zb: U32, +tb: Bk.Term,
  +Y0: Cr.Cir.State, +L: List<&2, U32>,
  +hY: {Hp.H(x, Wk.wk.with_regs(Y0, cregs), L, Con{Hp.Rt{Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()}}, Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{za, 0n, ta}, rs}}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwx: {Hp.Fd(2n, Lg.St.cells(Y0), ca) == wx : U32},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgf: {Hp.V.img(x, Lg.St.cells(Y0), r14) == True{} : Bool},
  +hatf: {Hp.V.is(Hp.V.at(x, Y0, r14, 0n), hb) == True{} : Bool},
  +hwinf: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y0)), Lg.St.cells(Y0), r14), x) == True{} : Bool},
  +hB: {Nat.is_le(2n+List.length(&2, U32, L), N) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, 2n+List.length(&2, U32, L)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(hb)), Wk.wk.pot(Con{A.Ag{q, k, tb}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Y0, Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Y0), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Y0) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Y0) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Y0) == Lg.St.outn(st0) : U32},
  -K: Cr.Cir.State -> Type,
  sk: @+s4: Cr.Cir.State -> @+hg: {Cr.Cir.eval.in(True{}, Mc.M.g(16n), s4) == Some{1} : Maybe<&2, U32>} ->
    Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
        s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
          s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
            A.AM.walk(Hp.Cx.ds(x), hb, Con{A.Ag{q, k, ta}, e}, Con{A.Ag{q, k, tb}, Con{A.Ag{q, k, Bk.Term.Lab{Pg.Program.name.unit()}}, rest}}), s3), Lg.No), Lg.No) -> K(s4)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wbd.s_bindp(),
    Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq, r8, r9, r10, za, zb, r13, r14, Hp.Fd(0n, Lg.St.cells(Y0), ca), r16]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    K, Lg.No):
  match Y0:
    case Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +n = List.length(&2, A.Ag, e)
      +nn = U32.from_nat(n)
      +hd = Hp.Fd(0n, cy, ca)
      +can = Hp.Fd(1n, cy, ca)
      +lun = Mc.I.lab(Mc.N.unit())
      +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, r10, za, zb, r13, r14, hd, r16] : List<&2, U32>}
      +Y0l = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +Ys = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +ag = {A.Ag{q, k, ax} : A.Ag}
      +agu = {A.Ag{q, k, tu} : A.Ag}
      +ys2 = {Con{A.Ag{q, k, tb}, Con{agu, rest}} : List<&2, A.Ag>}
      +e2 = {Con{A.Ag{q, k, ta}, e} : List<&2, A.Ag>}
      +rts0 = {Con{Hp.Rt{lun, 0n, tu}, Con{Hp.Rt{zb, 0n, tb}, Con{Hp.Rt{za, 0n, ta}, rs}}} : List<&2, Hp.Rt>}
      +chs0 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +c1 = {Cr.Cir.Cell{hd, can, lun, 0} : Cr.Cir.Cell}
      +a1 = R.Alloc.cell(Ys)
      +c2 = {Cr.Cir.Cell{hd, a1, zb, 0} : Cr.Cir.Cell}
      +L2 = {Con{a1, L} : List<&2, U32>}
      # the facts of ca
      +hroom = Wk.wk.h_room(x, swc, L, rts0, fs, chs0, hY)
      +hfixY = Wk.wk.h_fix(x, swc, L, rts0, fs, chs0, hY)
      +hgo = WP.wp.hgo_ca(x, swc, L, rts0, fs, chs, ce, e, ca, ag, rest, hY)
      +hcaY = Wk.wk.chs_con_cell(x, swc, ag, rest, ca, hgo)
      +hown = Wk.wk.chs_con_own(x, swc, ag, rest, ca, hgo)
      +him_ca = Wk.wk.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), ca, Wk.wk.fix_im_lt_fi(x, swc, hfixY),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, ny), hown))
      +hmem = WP.wp.mem_ca(x, swc, L, rts0, fs, chs, ce, e, ca, q, k, ax, rest, hY)
      +hnot1 = WP.wp.p1({K.Mem(L, a1) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), a1) == True{} : Bool}, Wk.wk.alloc_not_in_L(x, swc, L, hroom))
      +hne1 = WP.wp.mem_ne(L, ca, a1, hmem, hnot1)
      +h10 = {Wk.wk.wr_g(True{}, Y0l, YR, 15n) : {Cr.Cir.eval.in(True{}, Mc.M.g(15n), Ys) == Some{hd} : Maybe<&2, U32>}}
      +h11 = {Wk.wk.eval_field(True{}, 1n, Mc.M.g(5n), Ys, ca, Wk.wk.wr_g(True{}, Y0l, YR, 5n), hcaY) :
        {Cr.Cir.eval.in(True{}, Mc.M.f(1n, Mc.M.g(5n)), Ys) == Some{can} : Maybe<&2, U32>}}
      # the state after the first make
      +Y1 = R.Make.st(Ys, 10n, c1)
      +YR1 = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, a1, za, zb, r13, r14, hd, r16] : List<&2, U32>}
      +er1 = {WP.wp.regs_make(Ys, 10n, c1) : {Lg.St.regs(Y1) == YR1 : List<&2, U32>}}
      +eY1 = WP.wp.state_of_regs(Y1, YR1, er1)
      +hle1 = Wk.wk.make_st_next_le(x, Ys, cregs, 10n, c1, hfixY)
      +hca1 = WP.wp.is_cell_mk(Ys, 10n, c1, ca, hle1, hcaY)
      +h20 = {(%eY1 : {Cr.Cir.eval.in(True{}, Mc.M.g(15n), _) == Some{hd} : Maybe<&2, U32>}; Wk.wk.wr_g(True{}, Y1, YR1, 15n)) :
        {Cr.Cir.eval.in(True{}, Mc.M.g(15n), Y1) == Some{hd} : Maybe<&2, U32>}}
      +h21 = {(%eY1 : {Cr.Cir.eval.in(True{}, Mc.M.g(10n), _) == Some{a1} : Maybe<&2, U32>}; Wk.wk.wr_g(True{}, Y1, YR1, 10n)) :
        {Cr.Cir.eval.in(True{}, Mc.M.g(10n), Y1) == Some{a1} : Maybe<&2, U32>}}
      +h22 = {(%eY1 : {Cr.Cir.eval.in(True{}, Mc.M.g(12n), _) == Some{zb} : Maybe<&2, U32>}; Wk.wk.wr_g(True{}, Y1, YR1, 12n)) :
        {Cr.Cir.eval.in(True{}, Mc.M.g(12n), Y1) == Some{zb} : Maybe<&2, U32>}}
      +hr2 = {(%Equal.sym(List<&2, U32>, Lg.St.regs(Y1), YR1, er1) : {Nat.is_lt(10n, List.length(&2, U32, _)) == True{} : Bool}; {==}) :
        {Nat.is_lt(10n, Lg.St.nregs(Y1)) == True{} : Bool}}
      # the state after the second make
      +Y2 = R.Make.st(Y1, 10n, c2)
      +a2 = R.Alloc.cell(Y1)
      +YR2 = {[tc, ca, ce, nn, 0, ca, wx, wq, r8, r9, a2, za, zb, r13, r14, hd, r16] : List<&2, U32>}
      +YR3 = {[tc, a2, ce, nn, 0, ca, wx, wq, r8, r9, a2, za, zb, r13, r14, hd, r16] : List<&2, U32>}
      +YR4 = {[tc, a2, ca, nn, 0, ca, wx, wq, r8, r9, a2, za, zb, r13, r14, hd, r16] : List<&2, U32>}
      +YR5 = {[tc, a2, ca, U32.from_nat(1n+n), 0, ca, wx, wq, r8, r9, a2, za, zb, r13, r14, hd, r16] : List<&2, U32>}
      +YR6 = {[r14, a2, ca, U32.from_nat(1n+n), 0, ca, wx, wq, r8, r9, a2, za, zb, r13, r14, hd, r16] : List<&2, U32>}
      +er2r = WP.wp.regs_make(Y1, 10n, c2)
      +er2 = {(%er1 : {Lg.St.regs(Y2) == List.set(&2, U32, _, 10n, a2) : List<&2, U32>}; er2r) : {Lg.St.regs(Y2) == YR2 : List<&2, U32>}}
      +eY2 = WP.wp.state_of_regs(Y2, YR2, er2)
      +Y2a = Lg.St.store(Y2, 1n, ca, ce)
      +T = Lg.St.store(Y2a, 2n, ca, za)
      +L3 = {Con{a2, L2} : List<&2, U32>}
      +chs2 = {Con{Hp.Ch{ca, e2}, Con{Hp.Ch{a2, ys2}, chs}} : List<&2, Hp.Ch>}
      +B0 = wbd.Y2(Ys, ca, ce, za)
      +C1 = R.Make.st(B0, 10n, c1)
      +Y1a = Lg.St.store(Y1, 1n, ca, ce)
      +Ys1 = Lg.St.store(Ys, 1n, ca, ce)
      # the makes commute with the stores into ca
      +ecA = Wk.wk.make_store_comm(Ys, 10n, c1, 1n, ca, ce, hne1)
      +ecB = Wk.wk.make_store_comm(Ys1, 10n, c1, 2n, ca, za, hne1)
      +E1 = Equal.trans(Cr.Cir.State, Lg.St.store(Y1a, 2n, ca, za), Lg.St.store(R.Make.st(Ys1, 10n, c1), 2n, ca, za), C1,
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 2n, ca, za), Y1a, R.Make.st(Ys1, 10n, c1), ecA), ecB)
      +ea2 = Equal.trans(U32, R.Alloc.cell(C1), R.Alloc.cell(Lg.St.store(Y1a, 2n, ca, za)), a2,
        Equal.cong(Cr.Cir.State, U32, z => R.Alloc.cell(z), C1, Lg.St.store(Y1a, 2n, ca, za), Equal.sym(Cr.Cir.State, Lg.St.store(Y1a, 2n, ca, za), C1, E1)),
        Equal.trans(U32, R.Alloc.cell(Lg.St.store(Y1a, 2n, ca, za)), R.Alloc.cell(Y1a), a2, wbd.alloc_store(Y1a, 2n, ca, za), wbd.alloc_store(Y1, 1n, ca, ce)))
      +enC1 = Equal.trans(U32, Lg.St.next(C1), Lg.St.next(Lg.St.store(Y1a, 2n, ca, za)), Lg.St.next(Y1),
        Equal.cong(Cr.Cir.State, U32, z => Lg.St.next(z), C1, Lg.St.store(Y1a, 2n, ca, za), Equal.sym(Cr.Cir.State, Lg.St.store(Y1a, 2n, ca, za), C1, E1)),
        Equal.trans(U32, Lg.St.next(Lg.St.store(Y1a, 2n, ca, za)), Lg.St.next(Y1a), Lg.St.next(Y1), RP.pr.st_store_next(Y1a, 2n, ca, za), RP.pr.st_store_next(Y1, 1n, ca, ce)))
      +enT = Equal.trans(U32, Lg.St.next(T), Lg.St.next(Y2a), Lg.St.next(Y2), RP.pr.st_store_next(Y2a, 2n, ca, za), RP.pr.st_store_next(Y2, 1n, ca, ce))
      # the heap of the first make, after the stores (ca is the env)
      +rA = Hp.h.rts_swap(x, swc, L, [Hp.Rt{lun, 0n, tu}], Hp.Rt{zb, 0n, tb}, Hp.Rt{za, 0n, ta}, rs, fs, chs0, hY)
      +rB = Hp.h.rts_swap(x, swc, L, [], Hp.Rt{lun, 0n, tu}, Hp.Rt{za, 0n, ta}, Con{Hp.Rt{zb, 0n, tb}, rs}, fs, chs0, rA)
      +hB0 = wbd.bind_h0(x, Ys, cregs, L, Con{Hp.Rt{lun, 0n, tu}, Con{Hp.Rt{zb, 0n, tb}, rs}}, fs, chs, ce, e, ca, q, k, ax, rest, za, ta, rB)
      +chsB = {Con{Hp.Ch{ca, e2}, Con{Hp.Ch{can, rest}, chs}} : List<&2, Hp.Ch>}
      +sB0 = Wk.wk.with_regs(B0, cregs)
      +hB0w = {(%hwx : {Hp.H(x, sB0, L, Con{Hp.Rt{_, 0n, ax}, Con{Hp.Rt{lun, 0n, tu}, Con{Hp.Rt{zb, 0n, tb}, rs}}}, fs, chsB) == True{} : Bool}; hB0) :
        {Hp.H(x, sB0, L, Con{Hp.Rt{wx, 0n, ax}, Con{Hp.Rt{lun, 0n, tu}, Con{Hp.Rt{zb, 0n, tb}, rs}}}, fs, chsB) == True{} : Bool}}
      +rC = Hp.h.rts_swap(x, sB0, L, [], Hp.Rt{wx, 0n, ax}, Hp.Rt{lun, 0n, tu}, Con{Hp.Rt{zb, 0n, tb}, rs}, fs, chsB, hB0w)
      +rD = Hp.h.chs_swap(x, sB0, L, Con{Hp.Rt{lun, 0n, tu}, Con{Hp.Rt{wx, 0n, ax}, Con{Hp.Rt{zb, 0n, tb}, rs}}}, fs, [],
        Hp.Ch{ca, e2}, Hp.Ch{can, rest}, chs, rC)
      -G = Lg.Tot.go(funcs, True{}, wbd.s_bindp(), Ys, B, K, Lg.No)
      wbd.hd_facts(x, swc, L, rts0, fs, chs, ce, e, ca, q, k, ax, rest, hY, G, htg => hqn => hkn => hnst => hnbd => (
        +RST1 = Mc.M.do([Mc.M.set(1n, Mc.M.g(10n)), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
          Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, Mc.M.g(14n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))])
        +MK2 = {Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.g(10n), Mc.M.g(12n), Mc.M.c(0)} : Cr.Cir.Stmt}
        +MK1 = {Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.f(1n, Mc.M.g(5n)), Mc.M.c(lun), Mc.M.c(0)} : Cr.Cir.Stmt}
        -Qm2 = {s1 => Lg.Tot.go(funcs, True{}, RST1, s1, B, K, Lg.No) : Cr.Cir.State -> Type}
        -Qm1 = {s1 => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{MK2, RST1}, s1, B, K, Lg.No) : Cr.Cir.State -> Type}
        tm = Wk.wk.make4_in(funcs, True{}, x, Ys, cregs, L, 10n, Mc.M.g(15n), Mc.M.f(1n, Mc.M.g(5n)), Mc.M.c(lun), Mc.M.c(0),
          hd, can, lun, 0, Qm1, hroom, {==}, h10, h11, {==}, {==},
          hcap1 => (
            +hroom1 = wbd.room_make_in(x, Ys, cregs, L, 10n, c1, hroom, hcap1)
            +sY1 = Wk.wk.with_regs(Y1, cregs)
            +hfix1 = K.bool.and_r(Hp.Part(x, sY1, L2), Hp.Fix(x, sY1), hroom1)
            +hnot2r = WP.wp.p1({K.Mem(L2, R.Alloc.cell(sY1)) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sY1)) == True{} : Bool},
              Wk.wk.alloc_not_in_L(x, sY1, L2, hroom1))
            +hnot2 = {(%wbd.alloc_wr(Y1, cregs) : {K.Mem(L2, _) == False{} : Bool}; hnot2r) : {K.Mem(L2, a2) == False{} : Bool}}
            +hne2 = WP.wp.mem_ne(L2, ca, a2, K.bool.or_r(U32.is_eq(a1, ca), K.Mem(L, ca), hmem), hnot2)
            +hne2a = {(%Equal.sym(U32, R.Alloc.cell(Y1a), a2, wbd.alloc_store(Y1, 1n, ca, ce)) : {U32.is_eq(_, ca) == False{} : Bool}; hne2) :
              {U32.is_eq(R.Alloc.cell(Y1a), ca) == False{} : Bool}}
            +ecC = Wk.wk.make_store_comm(Y1, 10n, c2, 1n, ca, ce, hne2)
            +ecD = Wk.wk.make_store_comm(Y1a, 10n, c2, 2n, ca, za, hne2a)
            +ET = Equal.trans(Cr.Cir.State, T, Lg.St.store(R.Make.st(Y1a, 10n, c2), 2n, ca, za), R.Make.st(C1, 10n, c2),
              Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 2n, ca, za), Y2a, R.Make.st(Y1a, 10n, c2), ecC),
              Equal.trans(Cr.Cir.State, Lg.St.store(R.Make.st(Y1a, 10n, c2), 2n, ca, za), R.Make.st(Lg.St.store(Y1a, 2n, ca, za), 10n, c2), R.Make.st(C1, 10n, c2),
                ecD, Equal.cong(Cr.Cir.State, Cr.Cir.State, z => R.Make.st(z, 10n, c2), Lg.St.store(Y1a, 2n, ca, za), C1, E1)))
            +hcapC1 = {(%Equal.sym(U32, Lg.St.next(C1), Lg.St.next(Y1), enC1) : {U32.is_le(_, 268435456) == True{} : Bool}; hcap1) :
              {U32.is_le(Lg.St.next(C1), 268435456) == True{} : Bool}}
            +hdC1 = wbd.h_arg_in_hd(x, B0, cregs, L, Con{Hp.Rt{wx, 0n, ax}, Con{Hp.Rt{zb, 0n, tb}, rs}}, fs, Con{Hp.Ch{ca, e2}, chs}, 10n,
              q, k, tu, lun, can, rest, hd, htg, hqn, hkn, hnst, hnbd, rD, hcapC1)
            +sC1 = Wk.wk.with_regs(C1, cregs)
            +chsC1 = {Con{Hp.Ch{a1, Con{agu, rest}}, Con{Hp.Ch{ca, e2}, chs}} : List<&2, Hp.Ch>}
            +rE = Hp.h.rts_swap(x, sC1, L2, [], Hp.Rt{wx, 0n, ax}, Hp.Rt{zb, 0n, tb}, rs, fs, chsC1, hdC1)
            +hle2 = Wk.wk.make_st_next_le(x, Y1, cregs, 10n, c2, hfix1)
            +hca2 = WP.wp.is_cell_mk(Y1, 10n, c2, ca, hle2, hca1)
            +hca2a = Equal.trans(Bool, Lg.St.is_cell(Y2a, ca), Lg.St.is_cell(Y2, ca), True{}, RP.pr.st_is_cell_store(Y2, 1n, ca, ce, ca), hca2)
            # the bookkeeping of T
            +hag1 = WP.wp.p2({Hp.Agree(L, Lg.St.cells(Ys), Lg.St.cells(Y1)) == True{} : Bool}, {I.ImgOK.agree(x, Lg.St.cells(Ys), Lg.St.cells(Y1)) == True{} : Bool},
              Wk.wk.agree_make_in(x, Ys, cregs, L, 10n, c1, hroom))
            +hag2 = WP.wp.p2({Hp.Agree(L2, Lg.St.cells(Y1), Lg.St.cells(Y2)) == True{} : Bool}, {I.ImgOK.agree(x, Lg.St.cells(Y1), Lg.St.cells(Y2)) == True{} : Bool},
              Wk.wk.agree_make_in(x, Y1, cregs, L2, 10n, c2, hroom1))
            +SET3 = Cr.Cir.Cells.set(Lg.St.cells(Y2), ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(Y2), ca), ce))
            +hag3r = I.img.store(x, Lg.St.cells(Y2), ca, 1n, ce,
              K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(1n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
            +hag3 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(Y2a), SET3, RP.pr.st_store_cells(Y2, 1n, ca, ce)) :
                {I.ImgOK.agree(x, Lg.St.cells(Y2), _) == True{} : Bool}; hag3r) :
              {I.ImgOK.agree(x, Lg.St.cells(Y2), Lg.St.cells(Y2a)) == True{} : Bool}}
            +SET4 = Cr.Cir.Cells.set(Lg.St.cells(Y2a), ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(Y2a), ca), za))
            +hag4r = I.img.store(x, Lg.St.cells(Y2a), ca, 2n, za,
              K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(2n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
            +hag4 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(T), SET4, RP.pr.st_store_cells(Y2a, 2n, ca, za)) :
                {I.ImgOK.agree(x, Lg.St.cells(Y2a), _) == True{} : Bool}; hag4r) :
              {I.ImgOK.agree(x, Lg.St.cells(Y2a), Lg.St.cells(T)) == True{} : Bool}}
            +hagT = Wk.wk.imgok_agree_trans(x, cy, Lg.St.cells(Y2a), Lg.St.cells(T),
              Wk.wk.imgok_agree_trans(x, cy, Lg.St.cells(Y2), Lg.St.cells(Y2a),
                Wk.wk.imgok_agree_trans(x, cy, Lg.St.cells(Y1), Lg.St.cells(Y2), hag1, hag2), hag3), hag4)
            +hle2T = {(%Equal.sym(U32, Lg.St.next(T), Lg.St.next(Y2), enT) : {U32.is_le(Lg.St.next(Y1), _) == True{} : Bool}; hle2) :
              {U32.is_le(Lg.St.next(Y1), Lg.St.next(T)) == True{} : Bool}}
            +hnxT = RP.pr.u32_le_trans(Lg.St.next(Ys), Lg.St.next(Y1), Lg.St.next(T), hle1, hle2T)
            +hw1 = Wk.wk.hw_make_in(x, Ys, cregs, L, 10n, c1, hroom)
            +hw2 = Wk.wk.hw_make_in(x, Y1, cregs, L2, 10n, c2, hroom1)
            +hLN = N.toLe(2n+List.length(&2, U32, L), N, hB)
            +hw01 = Wk.wk.hw_trans(st0, Ys, Y1, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L), N, hhwY, hw1, N.le_refl(N),
              N.weaken(1n+List.length(&2, U32, L), N, hLN))
            +hw02 = Wk.wk.hw_trans(st0, Y1, Y2, Hp.Cx.fi(x), N, 2n+List.length(&2, U32, L), N, hw01, hw2, N.le_refl(N), hLN)
            +hwT = Wk.wk.hw_trans(st0, Y2, T, Hp.Cx.fi(x), N, N, N, hw02, Wk.wk.hw_same_next(Y2, T, Hp.Cx.fi(x), N, enT), N.le_refl(N), N.le_refl(N))
            +hst1 = Wk.wk.stat_make_in(x, Ys, cregs, 10n, c1, hfixY, hnst)
            +hst2 = Wk.wk.stat_make_in(x, Y1, cregs, 10n, c2, hfix1, hnst)
            +est34 = Equal.trans(Nat, R.Stat(T), R.Stat(Y2a), R.Stat(Y2), Wk.wk.stat_store_non0(Y2a, 2n, ca, za, {==}, {==}),
              Wk.wk.stat_store_non0(Y2, 1n, ca, ce, {==}, {==}))
            +hstT = {(%Equal.sym(Nat, R.Stat(T), R.Stat(Y2), est34) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool};
                Wk.wk.nat_le_trans(R.Stat(Y2), R.Stat(Y1), R.Stat(st0), hst2, Wk.wk.nat_le_trans(R.Stat(Y1), R.Stat(Ys), R.Stat(st0), hst1, hstY))) :
              {Nat.is_le(R.Stat(T), R.Stat(st0)) == True{} : Bool}}
            +hfxT = Equal.trans(Lg.St.Fixed, Lg.St.fixed(T), Lg.St.fixed(Y2a), Lg.St.fixed(st0), Lg.fixed.store(Y2a, 2n, ca, za),
              Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2a), Lg.St.fixed(Y2), Lg.St.fixed(st0), Lg.fixed.store(Y2, 1n, ca, ce),
                Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(Y1), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Y1, 10n, c2),
                  Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y1), Lg.St.fixed(Ys), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Ys, 10n, c1), hfxY))))
            +houtT = Equal.trans(List<&2, Word(8n)>, Lg.St.out(T), Lg.St.out(Y2a), Lg.St.out(st0), RP.pr.st_store_out(Y2a, 2n, ca, za),
              Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y2a), Lg.St.out(Y2), Lg.St.out(st0), RP.pr.st_store_out(Y2, 1n, ca, ce),
                Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y2), Lg.St.out(Y1), Lg.St.out(st0), Wk.wk.make_st_out(Y1, 10n, c2),
                  Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y1), Lg.St.out(Ys), Lg.St.out(st0), Wk.wk.make_st_out(Ys, 10n, c1), houtY))))
            +houtnT = Equal.trans(U32, Lg.St.outn(T), Lg.St.outn(Y2a), Lg.St.outn(st0), RP.pr.st_store_outn(Y2a, 2n, ca, za),
              Equal.trans(U32, Lg.St.outn(Y2a), Lg.St.outn(Y2), Lg.St.outn(st0), RP.pr.st_store_outn(Y2, 1n, ca, ce),
                Equal.trans(U32, Lg.St.outn(Y2), Lg.St.outn(Y1), Lg.St.outn(st0), Wk.wk.make_st_outn(Y1, 10n, c2),
                  Equal.trans(U32, Lg.St.outn(Y1), Lg.St.outn(Ys), Lg.St.outn(st0), Wk.wk.make_st_outn(Ys, 10n, c1), houtnY))))
            -IMF = {Hp.V.img(x, Lg.St.cells(T), r14) == True{} : Bool}
            -ATF = {Hp.V.is(Hp.V.at(x, T, r14, 0n), hb) == True{} : Bool}
            -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(T)), Lg.St.cells(T), r14), x) == True{} : Bool}
            +himgT = WP.wp.p1(IMF, ATF & WNF, Wk.wk.img_keep(x, Ys, T, r14, hb, h307, himgf, hatf, hwinf, hagT, hnxT))
            +hatT = WP.wp.p1(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Ys, T, r14, hb, h307, himgf, hatf, hwinf, hagT, hnxT)))
            +hwinT = WP.wp.p2(ATF, WNF, WP.wp.p2(IMF, ATF & WNF, Wk.wk.img_keep(x, Ys, T, r14, hb, h307, himgf, hatf, hwinf, hagT, hnxT)))
            -Qm2b = {s1 => Lg.Tot.go(funcs, True{}, RST1, s1, B, K, Lg.No) : Cr.Cir.State -> Type}
            tm2 = Wk.wk.make4_in(funcs, True{}, x, Y1, cregs, L2, 10n, Mc.M.g(15n), Mc.M.g(10n), Mc.M.g(12n), Mc.M.c(0),
              hd, a1, zb, 0, Qm2b, hroom1, hr2, h20, h21, h22, {==},
              hcap2 => (
                +enC2 = Equal.trans(U32, Lg.St.next(R.Make.st(C1, 10n, c2)), Lg.St.next(T), Lg.St.next(Y2),
                  Equal.cong(Cr.Cir.State, U32, z => Lg.St.next(z), R.Make.st(C1, 10n, c2), T, Equal.sym(Cr.Cir.State, T, R.Make.st(C1, 10n, c2), ET)), enT)
                +hcapC2 = {(%Equal.sym(U32, Lg.St.next(R.Make.st(C1, 10n, c2)), Lg.St.next(Y2), enC2) : {U32.is_le(_, 268435456) == True{} : Bool}; hcap2) :
                  {U32.is_le(Lg.St.next(R.Make.st(C1, 10n, c2)), 268435456) == True{} : Bool}}
                +hdC2 = wbd.h_arg_in_hd(x, C1, cregs, L2, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, Con{Hp.Ch{ca, e2}, chs}, 10n,
                  q, k, tb, zb, a1, Con{agu, rest}, hd, htg, hqn, hkn, hnst, hnbd, rE, hcapC2)
                +sC2 = Wk.wk.with_regs(R.Make.st(C1, 10n, c2), cregs)
                +rF = Hp.h.chs_swap(x, sC2, Con{R.Alloc.cell(C1), L2}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, [],
                  Hp.Ch{R.Alloc.cell(C1), ys2}, Hp.Ch{ca, e2}, chs, hdC2)
                +rG = {(%ea2 : {Hp.H(x, sC2, Con{_, L2}, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, Con{Hp.Ch{ca, e2}, Con{Hp.Ch{_, ys2}, chs}}) == True{} : Bool}; rF) :
                  {Hp.H(x, sC2, L3, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
                +hsT = {(%Equal.sym(Cr.Cir.State, T, R.Make.st(C1, 10n, c2), ET) : {Hp.H(x, Wk.wk.with_regs(_, cregs), L3, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; rG) :
                  {Hp.H(x, Wk.wk.with_regs(T, cregs), L3, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
                +cst = Wk.wk.with_regs(T, YR6)
                +hsdec = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(cst, cregs), Wk.wk.with_regs(T, cregs), Wk.wk.with_regs_idem(T, YR6, cregs)) :
                    {Hp.H(x, _, L3, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}; hsT) :
                  {Hp.H(x, Wk.wk.with_regs(cst, cregs), L3, Con{Hp.Rt{wx, 0n, ax}, rs}, fs, chs2) == True{} : Bool}}
                +hr6 = {Wk.wk.wr_reg(T, YR6, 6n) : {Lg.Reg(cst, 6n) == Some{wx} : Maybe<&2, U32>}}
                -QD = {st2 => &L4:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
                  ({Hp.H(x, Wk.wk.with_regs(st2, cregs), L4, rs, fs, chs2) && Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(st2)) &&
                    R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
                    I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
                   ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
                    ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32}))) :
                  Cr.Cir.State -> Type}
                -K16 = {s => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, s, B, K, Lg.No) : Cr.Cir.State -> Type}
                tdec = Wk.wk.dec_in(dec_fn, extra, x, cst, cregs, L3, rs, fs, chs2, 6n, wx, 0n, ax, B, hsdec, hr6)
                twk = Lg.tot.wk.go(funcs, True{}, Mc.M.dec(6n), cst, B, B, QD, K16, Lg.No, Lg.No, Wk.wk.nat_le_refl(B),
                  Z => pz => wbd.post(extra, x, cregs, rs, fs, chs, st0, N, hb, ih, e2, ca, a2, ys2,
                    ca, wx, wq, r8, r9, a2, za, zb, r13, r14, hd, r16, r14, T, L3, h307, himgT, hatT, hwinT, hn4,
                    hwT, hstT, hfxT, houtT, houtnT, K, sk, Z, pz),
                  k0 => y => hh => hh, tdec)
                t6 = Lg.tot.seq.go(funcs, True{}, Mc.M.dec(6n), Cr.Cir.Stmt.seq{Mc.M.set(16n, Mc.M.c(1)), Cr.Cir.Stmt.nop{}}, cst, B, K, Lg.No, twk)
                t5 = WP.wp.set_seq_wr(funcs, True{}, 0n, Mc.M.g(14n), Mc.M.do([Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]), T, YR5, B, K, r14,
                  Wk.wk.wr_g(True{}, T, YR5, 14n), {==}, t6)
                +he3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.add(Mc.M.g(3n), Mc.M.c(1)), Wk.wk.with_regs(T, YR4)),
                  Some{U32.add(nn, 1)}, Some{U32.from_nat(1n+n)},
                  Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(3n), Mc.M.c(1), Wk.wk.with_regs(T, YR4), nn, 1, Wk.wk.wr_g(True{}, T, YR4, 3n), {==}),
                  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(nn, 1), U32.from_nat(1n+n), Wk.wk.u32_add_one(nn)))
                t4 = WP.wp.set_seq_wr(funcs, True{}, 3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1)), Mc.M.do([Mc.M.set(0n, Mc.M.g(14n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
                  T, YR4, B, K, U32.from_nat(1n+n), he3, {==}, t5)
                t3 = WP.wp.set_seq_wr(funcs, True{}, 2n, Mc.M.g(5n), Mc.M.do([Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, Mc.M.g(14n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]),
                  T, YR3, B, K, ca, Wk.wk.wr_g(True{}, T, YR3, 5n), {==}, t4)
                +RST2 = {Mc.M.do([Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, Mc.M.g(14n)), Mc.M.dec(6n), Mc.M.set(16n, Mc.M.c(1))]) : Cr.Cir.Stmt}
                tst2 = WP.wp.store_seq_wr(funcs, Y2a, YR3, 2n, Mc.M.g(5n), Mc.M.g(11n), RST2, B, K, ca, za,
                  Wk.wk.wr_g(True{}, Y2a, YR3, 5n), Wk.wk.wr_g(True{}, Y2a, YR3, 11n), WP.wp.cell_wr(Y2a, YR3, ca, hca2a), t3)
                tst1 = WP.wp.store_seq_wr(funcs, Y2, YR3, 1n, Mc.M.g(5n), Mc.M.g(2n), Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), RST2}, B, K, ca, ce,
                  Wk.wk.wr_g(True{}, Y2, YR3, 5n), Wk.wk.wr_g(True{}, Y2, YR3, 2n), WP.wp.cell_wr(Y2, YR3, ca, hca2), tst2)
                ts1 = WP.wp.set_seq_wr(funcs, True{}, 1n, Mc.M.g(10n),
                  Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)), Cr.Cir.Stmt.seq{Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)), RST2}},
                  Y2, YR2, B, K, a2, Wk.wk.wr_g(True{}, Y2, YR2, 10n), {==}, tst1)
                WP.wp.tot_coerce(funcs, True{}, RST1, Y2, Wk.wk.with_regs(Y2, YR2), B, K, Lg.No, Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Y2, YR2), Y2, eY2), ts1)))
            tm2w = Lg.tot.wk.go(funcs, True{}, MK2, Y1, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L2)), B, Qm2b, Qm2b,
              Lg.No, Lg.No, WP.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L2), N, hB), y => qq => qq, k0 => y => hh => hh, tm2)
            Lg.tot.seq.go(funcs, True{}, MK2, RST1, Y1, B, K, Lg.No, tm2w)))
        tmw = Lg.tot.wk.go(funcs, True{}, MK1, Ys, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B, Qm1, Qm1,
          Lg.No, Lg.No, WP.wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L), N,
            Wk.wk.fromT(Nat.is_le(1n+List.length(&2, U32, L), N), N.weaken(1n+List.length(&2, U32, L), N, N.toLe(2n+List.length(&2, U32, L), N, hB)))),
          y => qq => qq, k0 => y => hh => hh, tm)
        Lg.tot.seq.go(funcs, True{}, MK1, Cr.Cir.Stmt.seq{MK2, RST1}, Ys, B, K, Lg.No, tmw)))
