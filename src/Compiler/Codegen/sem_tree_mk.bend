# tree helper tmk (owner treeG1a2): the frame of a node's scrutinee facts across a step that
# keeps the roots (a make, or a non-tail value into nr), and the make-and-own bind nodes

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
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_vm.bend as VM
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_tree_main.bend as STM
import ./sem_bit_root.bend as SBR
import ./sem_expr_room.bend as XR
import ./sem_unit_root.bend as UR
import ./sem_inline_prims.bend as IPr
import ../Machine/header/impl.bend as HsP
import ./sem_expr_ops3.bend as OP3
import ./sem_expr_ops2.bend as OP2
import ./sem_bridge.bend as SBr
import ./sem_prims.bend as SP
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK
import ../Machine/moves/ret.bend as Ret
import ./sem_tree.bend as ST
import ../Machine/routines/prims.bend as RP

# =============================================================================
# 1. Small facts
# =============================================================================

# a valid env register below nr, off the scratch and nr, keeps its value across a FrameBelow
def tmk.reg_eq(+ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State, +r: Nat,
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool}) -> {Lg.St.reg(st1, r) == Lg.St.reg(st, r) : U32}:
  +he = SX.sx.x3.erv(ar, nr, r, nr, SE.se.nat_le_refl(nr), hfn, hv)
  +hlt = K.bool.and_l(Nat.is_lt(r, nr), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), he)
  +hsc = K.bool.and_r(Nat.is_lt(r, nr), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), he)
  SE.se.frame_below.reg(st, st1, nr, Con{nr, SS.Scratch(ar)}, r, hF01, hlt,
    K.bool.or_f(Nat.is_eq(nr, r), K.Has(SS.Scratch(ar), r), SE.se.nat_ne_gt(nr, r, hlt), SE.se.has_scratch_false(ar, r, hsc)))

# the head cell of a read that closes keeps its fields 0, 2, 3 in the KCells view
def tmk.same_kept(g: Nat, +m: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hag: {Hp.Agree(Hp.V.cells(g, m, c), SS.KCells(m), SS.KCells(m1)) == True{} : Bool},
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) -> {Hp.V.same(SS.KCells(m), SS.KCells(m1), c) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({Hp.V.same(SS.KCells(m), SS.KCells(m1), c) == True{} : Bool}, hrc)
    case 1n+f:
      K.bool.and_l(Hp.V.same(SS.KCells(m), SS.KCells(m1), c),
        Hp.Agree(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), SS.KCells(m), SS.KCells(m1)),
        hag)

def tmk.kfd0(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(0n, SS.KCells(m), c) == Hp.Fd(0n, m, c) : U32}:
  (%Equal.sym(Cr.Cir.Cells, SS.KCells(m), VM.StripCells(m), SE.se.kcells_eq(m)) : {Hp.Fd(0n, _, c) == Hp.Fd(0n, m, c) : U32}; VM.vm.strip_fd0(m, c))

def tmk.kfd2(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(2n, SS.KCells(m), c) == Hp.Fd(2n, m, c) : U32}:
  (%Equal.sym(Cr.Cir.Cells, SS.KCells(m), VM.StripCells(m), SE.se.kcells_eq(m)) : {Hp.Fd(2n, _, c) == Hp.Fd(2n, m, c) : U32}; VM.vm.strip_fd2(m, c))

def tmk.kfd3(+m: Cr.Cir.Cells, +c: U32,
  +hnr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool},
  +hnf: {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool}) -> {Hp.Fd(3n, SS.KCells(m), c) == Hp.Fd(3n, m, c) : U32}:
  (%Equal.sym(Cr.Cir.Cells, SS.KCells(m), VM.StripCells(m), SE.se.kcells_eq(m)) : {Hp.Fd(3n, _, c) == Hp.Fd(3n, m, c) : U32}; VM.vm.strip_fd3_non_ref(m, c, hnr, hnf))

# fields 0 and 2 of a kept cell
def tmk.fd0_kept(+m: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.V.same(SS.KCells(m), SS.KCells(m1), c) == True{} : Bool}) -> {Hp.Fd(0n, m1, c) == Hp.Fd(0n, m, c) : U32}:
  Equal.trans(U32, Hp.Fd(0n, m1, c), Hp.Fd(0n, SS.KCells(m1), c), Hp.Fd(0n, m, c),
    Equal.sym(U32, Hp.Fd(0n, SS.KCells(m1), c), Hp.Fd(0n, m1, c), tmk.kfd0(m1, c)),
    Equal.trans(U32, Hp.Fd(0n, SS.KCells(m1), c), Hp.Fd(0n, SS.KCells(m), c), Hp.Fd(0n, m, c),
      SE.se.dc.v_same_fd0(SS.KCells(m), SS.KCells(m1), c, hs), tmk.kfd0(m, c)))

def tmk.fd2_kept(+m: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.V.same(SS.KCells(m), SS.KCells(m1), c) == True{} : Bool}) -> {Hp.Fd(2n, m1, c) == Hp.Fd(2n, m, c) : U32}:
  Equal.trans(U32, Hp.Fd(2n, m1, c), Hp.Fd(2n, SS.KCells(m1), c), Hp.Fd(2n, m, c),
    Equal.sym(U32, Hp.Fd(2n, SS.KCells(m1), c), Hp.Fd(2n, m1, c), tmk.kfd2(m1, c)),
    Equal.trans(U32, Hp.Fd(2n, SS.KCells(m1), c), Hp.Fd(2n, SS.KCells(m), c), Hp.Fd(2n, m, c),
      SE.se.dc.v_same_fd2(SS.KCells(m), SS.KCells(m1), c, hs), tmk.kfd2(m, c)))

# the roots' cells are all in L (from CgH with no children)
def tmk.rts_all(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}:
  +room = SS.Room(x, meta, nregs, st, L)
  +cnt = Hp.Cnt(Lg.St.cells(st), L, rs)
  +clo = Hp.Clo(x, st, L)
  +rts = SS.Rts(rs, x, meta, st)
  +frs = SS.Frs(fs, x, meta, st, sp)
  +chs = SS.Chs([], x, meta, st)
  +cov = SS.Cov(x, st, L, rs, sp, fs, [])
  +hcov = K.bool.and_r(room && cnt && clo && rts && frs && chs, cov, hh)
  +hs = SS.V.held(st, rs, sp, fs, [])
  +hallh = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), hs), Hp.V.all.in(hs, x, st, L),
    K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), hs) && Hp.V.all.in(hs, x, st, L),
      Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov))
  SE.se.all_in_app_l(Hp.Rts.cells(rs, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells([], st)), x, st, L, hallh)

# =============================================================================
# 2. One rooted cell across the step
# =============================================================================

# the facts of a rooted cell c at st1: in, all in, rooted in the new roots, and its cells agree
def tmk.cell.fin(+x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +c: U32,
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hag: {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  p: SE.se.RtIn(Con{rt, R1}, st1, c) & SE.se.RtIn(Con{rt, R1}, st1, c)) ->
  {Hp.V.in(x, st1, L1, c) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1) &&
    STM.stm.RtInB(Con{rt, R1}, st1, c) == True{} : Bool}:
  (ha, hb) = p
  +g = U32.to_nat(Lg.St.next(st))
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m = Lg.St.cells(st)
  +m1 = Lg.St.cells(st1)
  +hall1 = SE.se.rtin.all_in(Con{rt, R1}, st1, c, x, L1, hA1, ha)
  +hrc1 = SE.se.rc_le(g, g1, m1, c, 0n, hle, SE.se.kept.rc2(g, m, m1, c, 0n, hag, hrc))
  +hvin = SE.se.vin_head(g1, x, st1, L1, c, 0n, hrc1, hall1)
  K.bool.and_i(Hp.V.in(x, st1, L1, c) && Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1), STM.stm.RtInB(Con{rt, R1}, st1, c),
    K.bool.and_i(Hp.V.in(x, st1, L1, c), Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1), hvin, hall1),
    STM.stm.rtinb_of(Con{rt, R1}, st1, c, hb))

def tmk.cell.go(+x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +c: U32,
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  p: SE.se.RtIn(R0, st1, c) & {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool}) ->
  {Hp.V.in(x, st1, L1, c) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1) &&
    STM.stm.RtInB(Con{rt, R1}, st1, c) && Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool}:
  (hin1, +hag) = p
  hinR1 : SE.se.RtIn(R1, st1, c) = (%Equal.sym(List<&2, Hp.Rt>, R1, R0, eR) : SE.se.RtIn(_, st1, c); hin1)
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m1 = Lg.St.cells(st1)
  K.bool.and_i(Hp.V.in(x, st1, L1, c) && Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1) && STM.stm.RtInB(Con{rt, R1}, st1, c),
    Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), SS.KCells(Lg.St.cells(st)), SS.KCells(m1)),
    tmk.cell.fin(x, st, st1, L1, R1, rt, c, hle, hA1, hrc, hag,
      SX.sx.rtin.dup(Con{rt, R1}, st1, c, SE.se.rtin.cons(rt, R1, st1, c, hinR1))),
    hag)

# a cell rooted in R0 at st, with its read closed: its facts at st1
def tmk.cell(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +c: U32,
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hrtb: {STM.stm.RtInB(R0, st, c) == True{} : Bool}) ->
  {Hp.V.in(x, st1, L1, c) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1) &&
    STM.stm.RtInB(Con{rt, R1}, st1, c) && Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool}:
  tmk.cell.go(x, st, st1, L1, R0, R1, rt, c, eR, hle, hA1, hrc,
    SE.se.rtin.kept(R0, x, meta, st, st1, c, 0n, hle, hrc, hka, hrts, STM.stm.rtin_of_b(R0, st, c, hrtb)))

# a read at st reads the same at st1, when c's cells agree
def tmk.at_kept(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +st1: Cr.Cir.State, +c: U32, +vt: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hag: {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +e: {SS.V.at(x, meta, st, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>}) ->
  {SS.V.at(x, meta, st1, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>}:
  +g = U32.to_nat(Lg.St.next(st))
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m = Lg.St.cells(st)
  +m1 = Lg.St.cells(st1)
  +k = SS.KCells(m)
  +k1 = SS.KCells(m1)
  +h1 = VM.vm.v_tm.to_strip(g, x, meta, m, c, 0n, vt, mp, e)
  +hk1 : {Hp.V.tm(g, x, k, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>} =
    (%Equal.sym(Cr.Cir.Cells, k, VM.StripCells(m), SE.se.kcells_eq(m)) : {Hp.V.tm(g, x, _, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>}; h1)
  +hk2 : {Hp.V.tm(g, x, k1, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>} =
    Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, k1, c, 0n), Hp.V.tm(g, x, k, c, 0n), Some{vt},
      Hp.view.frame(g, x, k, k1, c, 0n, SE.se.kept.agk(g, m, m1, c, hag)), hk1)
  +hk3 : {Hp.V.tm(g1, x, k1, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>} =
    (%SE.se.nat_sub_add(g, g1, hle) : {Hp.V.tm(_, x, k1, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>};
      Hp.view.more(g, Nat.sub(g1, g), x, k1, c, 0n, vt, hk2))
  +hs3 : {Hp.V.tm(g1, x, VM.StripCells(m1), c, 0n) == Some{vt} : Maybe<&2, Bk.Term>} =
    (%SE.se.kcells_eq(m1) : {Hp.V.tm(g1, x, _, c, 0n) == Some{vt} : Maybe<&2, Bk.Term>}; hk3)
  VM.vm.v_tm.from_strip(g1, x, meta, m1, c, 0n, vt, rm1, hs3)

# =============================================================================
# 3. One scrutinee across the step
# =============================================================================

# a cell scrutinee, at a register c
def tmk.sc.cell.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +r: Nat, +c: U32, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +hrtb: {STM.stm.RtInB(R0, st, c) == True{} : Bool}) ->
  {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)) && STM.stm.RtInB(Con{rt, R1}, st1, c) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st))
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m = Lg.St.cells(st)
  +m1 = Lg.St.cells(st1)
  +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c, 0n), v), Hp.V.rc(g, m, c, 0n), hh)
  +B1 = Hp.V.in(x, st1, L1, c)
  +B2 = Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1)
  +B3 = STM.stm.RtInB(Con{rt, R1}, st1, c)
  +B4 = Hp.Agree(Hp.V.cells(g, m, c), SS.KCells(m), SS.KCells(m1))
  +hb = tmk.cell(x, meta, st, st1, L1, R0, R1, rt, c, eR, hle, hka, hrts, hA1, hrc, hrtb)
  +h123 = K.bool.and_l(B1 && B2 && B3, B4, hb)
  +hag = K.bool.and_r(B1 && B2 && B3, B4, hb)
  +h12 = K.bool.and_l(B1 && B2, B3, h123)
  +hh1 = SE.se.kept.held(x, meta, st, st1, c, 0n, v, mp, rm1, hle, hag, hh)
  +hv1 = SE.se.erv.weaken(ar, nr, 1n+nr, r, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hv)
  K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && B1 && SS.V.held.at(x, meta, st1, c, 0n, v) && B2, B3,
    K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && B1 && SS.V.held.at(x, meta, st1, c, 0n, v), B2,
      K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && B1, SS.V.held.at(x, meta, st1, c, 0n, v),
        K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r), B1, hv1, K.bool.and_l(B1, B2, h12)), hh1),
      K.bool.and_r(B1, B2, h12)),
    K.bool.and_r(B1 && B2, B3, h123))

# a cell scrutinee at the unit image cell LU: its term is unit, an image root at st1 too
def tmk.sc.cell.lu(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +RH1: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +r: Nat, +c: U32, +v: Bk.Term,
  +hh0: {SS.CgH(x, meta, nregs, st, L, R0, sp, fs, []) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, RH1, sp, fs, []) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +hlu: {U32.is_eq(c, Mc.I.lab(Mc.N.unit())) == True{} : Bool}) ->
  {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)) &&
    (STM.stm.RtInB(RH1, st1, c) || STM.stm.StB(st1, c)) == True{} : Bool}:
  +LU = Mc.I.lab(Mc.N.unit())
  +LTm : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
  +ev = STM.stm.lu_term(x, meta, nregs, st, L, R0, sp, fs, c, v, hh0, hlu, hh)
  +ec = SE.se.u32_eq_ok(c, LU, hlu)
  +m1 = Lg.St.cells(st1)
  +g1 = U32.to_nat(Lg.St.next(st1))
  +U = UR.ur.unit(x, meta, nregs, st1, L1, RH1, sp, fs, hA)
  +UI = Hp.V.img(x, m1, LU)
  +UH = SS.V.held.at(x, meta, st1, LU, 0n, LTm)
  +UA = Hp.V.all.in(Hp.V.cells(g1, m1, LU), x, st1, L1)
  +hin : {Hp.V.in(x, st1, L1, LU) == True{} : Bool} =
    K.bool.or_r(K.Mem(L1, LU), UI, K.bool.and_l(UI, UH, K.bool.and_l(UI && UH, UA, U)))
  +hv1 = SE.se.erv.weaken(ar, nr, 1n+nr, r, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hv)
  +G0 : {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, LU) && SS.V.held.at(x, meta, st1, LU, 0n, LTm) &&
      Hp.V.all.in(Hp.V.cells(g1, m1, LU), x, st1, L1)) && (STM.stm.RtInB(RH1, st1, LU) || STM.stm.StB(st1, LU)) == True{} : Bool} =
    K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, LU) && UH && UA, STM.stm.RtInB(RH1, st1, LU) || STM.stm.StB(st1, LU),
      K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, LU) && UH, UA,
        K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, LU), UH,
          K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r), Hp.V.in(x, st1, L1, LU), hv1, hin),
          K.bool.and_r(UI, UH, K.bool.and_l(UI && UH, UA, U))),
        K.bool.and_r(UI && UH, UA, U)),
      K.bool.or_r(STM.stm.RtInB(RH1, st1, LU), STM.stm.StB(st1, LU), K.bool.or_l(U32.is_eq(LU, LU), STM.stm.RtInB(SBR.sbr.Rts(), st1, LU), (%ec : {U32.is_eq(_, LU) == True{} : Bool}; hlu))))
  +G1 : {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, LU) && SS.V.held.at(x, meta, st1, LU, 0n, v) &&
      Hp.V.all.in(Hp.V.cells(g1, m1, LU), x, st1, L1)) && (STM.stm.RtInB(RH1, st1, LU) || STM.stm.StB(st1, LU)) == True{} : Bool} =
    (%Equal.sym(Bk.Term, v, LTm, ev) :
    {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, LU) && SS.V.held.at(x, meta, st1, LU, 0n, _) &&
      Hp.V.all.in(Hp.V.cells(g1, m1, LU), x, st1, L1)) && (STM.stm.RtInB(RH1, st1, LU) || STM.stm.StB(st1, LU)) == True{} : Bool}; G0)
  (%Equal.sym(U32, c, LU, ec) :
    {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, _) && SS.V.held.at(x, meta, st1, _, 0n, v) &&
      Hp.V.all.in(Hp.V.cells(g1, m1, _), x, st1, L1)) && (STM.stm.RtInB(RH1, st1, _) || STM.stm.StB(st1, _)) == True{} : Bool}; G1)

# a cell scrutinee: rooted at st (b = RtInB), or the unit image cell
# V.in of a cell whose read lies in L (gas >= 1)
def tmk.in_of_all(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32, hg: N.Le(1n, g),
  +h: {Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L) == True{} : Bool}) -> {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g hg:
    case 0n h0:
      Empty.absurd({Hp.V.in(x, st, L, c) == True{} : Bool}, h0)
    case 1n+f _:
      K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x, st, L), h)

# V7f: a cell scrutinee under a bit image cell: its facts at st1 (the bit roots are kept by ImgOK.agree)
def tmk.sc.cell.b3(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L1: List<&2, U32>, +RH1: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +r: Nat, +c: U32, +v: Bk.Term,
  +hA: {SS.CgH(x, meta, nregs, st1, L1, RH1, sp, fs, []) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +hh1: {SS.V.held.at(x, meta, st1, c, 0n, v) == True{} : Bool},
  p: SE.se.RtIn(SBR.sbr.Rts(), st1, c) & SE.se.RtIn(SBR.sbr.Rts(), st1, c)) ->
  {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)) &&
    (STM.stm.RtInB(RH1, st1, c) || STM.stm.StB(st1, c)) == True{} : Bool}:
  (i1, i2) = p
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m1 = Lg.St.cells(st1)
  +B2 = Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1)
  +hall = SE.se.rtin.all_in(SBR.sbr.Rts(), st1, c, x, L1, SBR.sbr.all_in(x, meta, nregs, st1, L1, RH1, sp, fs, hA), i1)
  +hin = tmk.in_of_all(g1, x, st1, L1, m1, c, SBR.sbr.le1(x, meta, nregs, st1, L1, RH1, sp, fs, hA), hall)
  +hbB = STM.stm.rtinb_of(SBR.sbr.Rts(), st1, c, i2)
  +hv1 = SE.se.erv.weaken(ar, nr, 1n+nr, r, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hv)
  K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) && B2,
    STM.stm.RtInB(RH1, st1, c) || STM.stm.StB(st1, c),
    K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v), B2,
      K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c), SS.V.held.at(x, meta, st1, c, 0n, v),
        K.bool.and_i(SS.EnvRegValid(ar, 1n+nr, r), Hp.V.in(x, st1, L1, c), hv1, hin), hh1), hall),
    K.bool.or_r(STM.stm.RtInB(RH1, st1, c), STM.stm.StB(st1, c),
      K.bool.or_r(U32.is_eq(c, Mc.I.lab(Mc.N.unit())), STM.stm.RtInB(SBR.sbr.Rts(), st1, c), hbB)))

def tmk.sc.cell.b2(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L1: List<&2, U32>, +RH1: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +r: Nat, +c: U32, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, RH1, sp, fs, []) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  p: SE.se.RtIn(SBR.sbr.Rts(), st1, c) &
    {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool}) ->
  {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)) &&
    (STM.stm.RtInB(RH1, st1, c) || STM.stm.StB(st1, c)) == True{} : Bool}:
  (i1, hagc) = p
  tmk.sc.cell.b3(x, meta, nregs, ar, nr, st, st1, L1, RH1, sp, fs, r, c, v, hA, hv,
    SE.se.kept.held(x, meta, st, st1, c, 0n, v, mp, rm1, hle, hagc, hh), SX.sx.rtin.dup(SBR.sbr.Rts(), st1, c, i1))

def tmk.sc.cell.nb(u: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +RH1: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +r: Nat, +c: U32, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, R0, sp, fs, []) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, RH1, sp, fs, []) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +eu: {u == U32.is_eq(c, Mc.I.lab(Mc.N.unit())) : Bool},
  +h: {u || STM.stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool}) ->
  {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)) &&
    (STM.stm.RtInB(RH1, st1, c) || STM.stm.StB(st1, c)) == True{} : Bool}:
  match u:
    case True{}:
      tmk.sc.cell.lu(x, meta, nregs, ar, nr, st, st1, L, L1, R0, RH1, sp, fs, r, c, v, hh0, hA, hv, hh,
        Equal.sym(Bool, True{}, U32.is_eq(c, Mc.I.lab(Mc.N.unit())), eu))
    case False{}:
      +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), hh)
      tmk.sc.cell.b2(x, meta, nregs, ar, nr, st, st1, L1, RH1, sp, fs, r, c, v, mp, rm1, hle, hA, hv, hh,
        SE.se.rtin.kept(SBR.sbr.Rts(), x, meta, st, st1, c, 0n, hle, hrc,
          SBR.sbr.kept(x, meta, nregs, st, st1, L, R0, sp, fs, hh0, hag), SBR.sbr.rts(x, meta, nregs, st, L, R0, sp, fs, hh0),
          STM.stm.rtin_of_b(SBR.sbr.Rts(), st, c, h)))

def tmk.sc.cell.both(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +sp: U32, +fs: List<&2, A.AF>,
  +r: Nat, +c: U32, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st, L, R0, sp, fs, []) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{rt, R1}, sp, fs, []) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool},
  +eb: {STM.stm.RtInB(R0, st, c) == b : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hrt: {b || STM.stm.StB(st, c) == True{} : Bool}) ->
  {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)) &&
    (STM.stm.RtInB(Con{rt, R1}, st1, c) || STM.stm.StB(st1, c)) == True{} : Bool}:
  match b:
    case True{}:
      +X = SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && SS.V.held.at(x, meta, st1, c, 0n, v) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)
      +B = STM.stm.RtInB(Con{rt, R1}, st1, c)
      +a = tmk.sc.cell.at(x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, r, c, v, mp, rm1, eR, hle, hka, hrts, hA1, hv, hh, eb)
      K.bool.and_i(X, B || STM.stm.StB(st1, c), K.bool.and_l(X, B, a),
        K.bool.or_l(B, STM.stm.StB(st1, c), K.bool.and_r(X, B, a)))
    case False{}:
      tmk.sc.cell.nb(U32.is_eq(c, Mc.I.lab(Mc.N.unit())), x, meta, nregs, ar, nr, st, st1, L, L1, R0, Con{rt, R1}, sp, fs, r, c, v, mp, rm1, hle, hh0, hA, hv, hh, hag, {==}, hrt)

# the goal of a nat_rem scrutinee at register c, its fields read at f0 and f2
def tmk.NatG(+x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +r: Nat, +c: U32, +sub: U32, +q: Bk.Quan, +v: Bk.Term, +f0: U32, +f2: U32) -> Bool:
  (SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && U32.is_eq(U32.and(f0, 63), Mc.T.nat()) && U32.is_le(sub, f2) &&
    C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(f2, sub)))) && El.Quan.live(q) &&
    SS.V.held.at(x, meta, st1, c, 0n, Hp.V.nat(U32.to_nat(f2))) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)) && STM.stm.RtInB(rs, st1, c)

def tmk.sc.nat.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +r: Nat, +c: U32,
  +sub: U32, +q: Bk.Quan, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +htg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.nat()) == True{} : Bool},
  +hsub: {U32.is_le(sub, Hp.Fd(2n, Lg.St.cells(st), c)) == True{} : Bool},
  +hvq: {C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), c), sub)))) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hh: {SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), c)))) == True{} : Bool},
  +hrtb: {STM.stm.RtInB(R0, st, c) == True{} : Bool}) ->
  {tmk.NatG(x, meta, ar, nr, st1, L1, Con{rt, R1}, r, c, sub, q, v, Hp.Fd(0n, Lg.St.cells(st1), c), Hp.Fd(2n, Lg.St.cells(st1), c)) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st))
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m = Lg.St.cells(st)
  +m1 = Lg.St.cells(st1)
  +t = Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))
  +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c, 0n), t), Hp.V.rc(g, m, c, 0n), hh)
  +B1 = Hp.V.in(x, st1, L1, c)
  +B2 = Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1)
  +B3 = STM.stm.RtInB(Con{rt, R1}, st1, c)
  +B4 = Hp.Agree(Hp.V.cells(g, m, c), SS.KCells(m), SS.KCells(m1))
  +hb = tmk.cell(x, meta, st, st1, L1, R0, R1, rt, c, eR, hle, hka, hrts, hA1, hrc, hrtb)
  +h123 = K.bool.and_l(B1 && B2 && B3, B4, hb)
  +hag = K.bool.and_r(B1 && B2 && B3, B4, hb)
  +h12 = K.bool.and_l(B1 && B2, B3, h123)
  +hh1 = SE.se.kept.held(x, meta, st, st1, c, 0n, t, mp, rm1, hle, hag, hh)
  +hv1 = SE.se.erv.weaken(ar, nr, 1n+nr, r, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hv)
  +hs = tmk.same_kept(g, m, m1, c, 0n, hag, hrc)
  +e0 = tmk.fd0_kept(m, m1, c, hs)
  +e2 = tmk.fd2_kept(m, m1, c, hs)
  +F0 = Hp.Fd(0n, m, c)
  +F2 = Hp.Fd(2n, m, c)
  +a1 = SS.EnvRegValid(ar, 1n+nr, r)
  +a3 = U32.is_eq(U32.and(F0, 63), Mc.T.nat())
  +a4 = U32.is_le(sub, F2)
  +a5 = C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(F2, sub))))
  +a6 = El.Quan.live(q)
  +a7 = SS.V.held.at(x, meta, st1, c, 0n, t)
  +body : {tmk.NatG(x, meta, ar, nr, st1, L1, Con{rt, R1}, r, c, sub, q, v, F0, F2) == True{} : Bool} =
    K.bool.and_i(a1 && B1 && a3 && a4 && a5 && a6 && a7 && B2, B3,
      K.bool.and_i(a1 && B1 && a3 && a4 && a5 && a6 && a7, B2,
        K.bool.and_i(a1 && B1 && a3 && a4 && a5 && a6, a7,
          K.bool.and_i(a1 && B1 && a3 && a4 && a5, a6,
            K.bool.and_i(a1 && B1 && a3 && a4, a5,
              K.bool.and_i(a1 && B1 && a3, a4,
                K.bool.and_i(a1 && B1, a3, K.bool.and_i(a1, B1, hv1, K.bool.and_l(B1, B2, h12)), htg),
                hsub), hvq), hl), hh1),
        K.bool.and_r(B1, B2, h12)),
      K.bool.and_r(B1 && B2, B3, h123))
  (%Equal.sym(U32, Hp.Fd(0n, m1, c), F0, e0) :
    {tmk.NatG(x, meta, ar, nr, st1, L1, Con{rt, R1}, r, c, sub, q, v, _, Hp.Fd(2n, m1, c)) == True{} : Bool};
    (%Equal.sym(U32, Hp.Fd(2n, m1, c), F2, e2) :
      {tmk.NatG(x, meta, ar, nr, st1, L1, Con{rt, R1}, r, c, sub, q, v, F0, _) == True{} : Bool};
      body))

# a word cell counts no pointer
def tmk.mask_word(+m: Cr.Cir.Cells, +c: U32, +et: {Hp.Tg(m, c) == Mc.T.word() : U32}) -> {Hp.V.mask(m, c) == 0 : U32}:
  +Y = U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))
  %Equal.sym(U32, Hp.Tg(m, c), Mc.T.word(), et) :
    {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()), U32.and(Hs.Tbl.mask(_), Y), Hs.Tbl.mask(_)) == 0 : U32}
  K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()), U32.and(Hs.Tbl.mask(Mc.T.word()), Y), Hs.Tbl.mask(Mc.T.word())) == 0 : U32},
    +hb => (%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, hb) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Mc.T.word()), Y), Hs.Tbl.mask(Mc.T.word())) == 0 : U32};
      Hs.mask.zero_and(Y)),
    +hb => (%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Mc.T.word()), Y), Hs.Tbl.mask(Mc.T.word())) == 0 : U32};
      {==}))

# a word cell's read closes at any depth, once a level is there (any closed read shows one)
def tmk.rc_word(g: Nat, +m: Cr.Cir.Cells, +c: U32, +c0: U32, +d0: Nat,
  +hrc0: {Hp.V.rc(g, m, c0, d0) == True{} : Bool},
  +et: {Hp.Tg(m, c) == Mc.T.word() : U32}) -> {Hp.V.rc(g, m, c, 0n) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({Hp.V.rc(0n, m, c, 0n) == True{} : Bool}, hrc0)
    case 1n+f:
      +hm = tmk.mask_word(m, c, et)
      (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.word(), et) :
        {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 3n))))) == True{} : Bool};
        (%Equal.sym(U32, Hp.V.mask(m, c), 0, hm) :
          {Bool.pick(Bool, U32.is_zero(Mc.T.word()), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
            Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(Mc.T.word(), 2n)))) &&
            Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(Mc.T.word(), 3n))))) == True{} : Bool};
          {==}))

# any cell rooted in R0 shows a level: a word cell rooted there reads closed
def tmk.rc_rt(R0: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32,
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hrtb: {STM.stm.RtInB(R0, st, c) == True{} : Bool},
  +et: {Hp.Tg(Lg.St.cells(st), c) == Mc.T.word() : U32}) ->
  {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool}:
  match R0:
    case Nil{}:
      K.bool.ff({Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool}, hrtb)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      +g = U32.to_nat(Lg.St.next(st))
      +m1 = Lg.St.cells(st)
      +P1 = Hp.V.own(x, st, c0) || Hp.V.img(x, m1, c0)
      +P2 = Cr.Cir.is_cell(c0, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +P3 = SS.V.held.at(x, meta, st, c0, d0, t0)
      +P4 = SS.Rts(rest, x, meta, st)
      +hh0 = K.bool.and_r(P1 && P2, P3, K.bool.and_l(P1 && P2 && P3, P4, hrts))
      +hrc0 = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c0, d0), t0), Hp.V.rc(g, m1, c0, d0), hh0)
      tmk.rc_word(g, m1, c, c0, d0, hrc0, et)

def tmk.fd3_kept(+m: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +c: U32,
  +hs: {Hp.V.same(SS.KCells(m), SS.KCells(m1), c) == True{} : Bool},
  +et: {Hp.Tg(m, c) == Mc.T.word() : U32}, +et1: {Hp.Tg(m1, c) == Mc.T.word() : U32}) -> {Hp.Fd(3n, m1, c) == Hp.Fd(3n, m, c) : U32}:
  +hnr : {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.word(), et) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
  +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.word(), et) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
  +hnr1 : {U32.is_eq(Hp.Tg(m1, c), Mc.T.ref()) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m1, c), Mc.T.word(), et1) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
  +hnf1 : {U32.is_eq(Hp.Tg(m1, c), Mc.K.free()) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m1, c), Mc.T.word(), et1) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
  Equal.trans(U32, Hp.Fd(3n, m1, c), Hp.Fd(3n, SS.KCells(m1), c), Hp.Fd(3n, m, c),
    Equal.sym(U32, Hp.Fd(3n, SS.KCells(m1), c), Hp.Fd(3n, m1, c), tmk.kfd3(m1, c, hnr1, hnf1)),
    Equal.trans(U32, Hp.Fd(3n, SS.KCells(m1), c), Hp.Fd(3n, SS.KCells(m), c), Hp.Fd(3n, m, c),
      SE.se.dc.v_same_fd3(SS.KCells(m), SS.KCells(m1), c, hs), tmk.kfd3(m, c, hnr, hnf)))

# the term check of a word scrutinee (tail: the word_tail form)
def tmk.WP(tail: Bool, +v: Bk.Term, +sh: U32, +w: U32, +bits: U32) -> Bool:
  match tail:
    case True{}:
      C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{},
        Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))),
        Bk.Term.Lab{Pg.Program.name.unit()}})
    case False{}:
      C.Term.is_eq(v, Hp.V.word(U32.to_nat(U32.sub(w, sh)), U32.shrn(bits, U32.to_nat(sh))))

# the goal of a word scrutinee at register c (P: its term from the fields 2 and 3)
def tmk.WordG(+x: Hp.Cx, +ar: Nat, +nr: Nat, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +r: Nat, +c: U32, +sh: U32, +q: Bk.Quan, +tail: Bool, +v: Bk.Term, +f0: U32, +f2: U32, +f3: U32) -> Bool:
  (SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) && U32.is_eq(U32.and(f0, 63), Mc.T.word()) && Hp.V.word.ok(f2, f3) &&
    U32.is_le(sh, f2) && tmk.WP(tail, v, sh, f2, f3) && El.Quan.live(q)) && STM.stm.RtInB(rs, st1, c)

def tmk.sc.word.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +r: Nat, +c: U32,
  +sh: U32, +q: Bk.Quan, +tail: Bool, +v: Bk.Term,
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +htg: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.word()) == True{} : Bool},
  +hwo: {Hp.V.word.ok(Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool},
  +hsh: {U32.is_le(sh, Hp.Fd(2n, Lg.St.cells(st), c)) == True{} : Bool},
  +hp: {tmk.WP(tail, v, sh, Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hrtb: {STM.stm.RtInB(R0, st, c) == True{} : Bool}) ->
  {tmk.WordG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, sh, q, tail, v, Hp.Fd(0n, Lg.St.cells(st1), c), Hp.Fd(2n, Lg.St.cells(st1), c), Hp.Fd(3n, Lg.St.cells(st1), c)) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st))
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m = Lg.St.cells(st)
  +m1 = Lg.St.cells(st1)
  +et = SE.se.u32_eq_ok(Hp.Tg(m, c), Mc.T.word(), htg)
  +hrc = tmk.rc_rt(R0, x, meta, st, c, hrts, hrtb, et)
  +B1 = Hp.V.in(x, st1, L1, c)
  +B2 = Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1)
  +B3 = STM.stm.RtInB(Con{rt, R1}, st1, c)
  +B4 = Hp.Agree(Hp.V.cells(g, m, c), SS.KCells(m), SS.KCells(m1))
  +hb = tmk.cell(x, meta, st, st1, L1, R0, R1, rt, c, eR, hle, hka, hrts, hA1, hrc, hrtb)
  +h123 = K.bool.and_l(B1 && B2 && B3, B4, hb)
  +hag = K.bool.and_r(B1 && B2 && B3, B4, hb)
  +h12 = K.bool.and_l(B1 && B2, B3, h123)
  +hv1 = SE.se.erv.weaken(ar, nr, 1n+nr, r, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hv)
  +hs = tmk.same_kept(g, m, m1, c, 0n, hag, hrc)
  +e0 = tmk.fd0_kept(m, m1, c, hs)
  +e2 = tmk.fd2_kept(m, m1, c, hs)
  +F0 = Hp.Fd(0n, m, c)
  +F2 = Hp.Fd(2n, m, c)
  +F3 = Hp.Fd(3n, m, c)
  +et1 : {Hp.Tg(m1, c) == Mc.T.word() : U32} =
    (%Equal.sym(U32, Hp.Fd(0n, m1, c), F0, e0) : {U32.and(_, 63) == Mc.T.word() : U32}; et)
  +e3 = tmk.fd3_kept(m, m1, c, hs, et, et1)
  +a1 = SS.EnvRegValid(ar, 1n+nr, r)
  +a3 = U32.is_eq(U32.and(F0, 63), Mc.T.word())
  +a4 = Hp.V.word.ok(F2, F3)
  +a5 = U32.is_le(sh, F2)
  +a6 = tmk.WP(tail, v, sh, F2, F3)
  +a7 = El.Quan.live(q)
  +body : {tmk.WordG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, sh, q, tail, v, F0, F2, F3) == True{} : Bool} =
    K.bool.and_i(a1 && B1 && a3 && a4 && a5 && a6 && a7, B3,
      K.bool.and_i(a1 && B1 && a3 && a4 && a5 && a6, a7,
        K.bool.and_i(a1 && B1 && a3 && a4 && a5, a6,
          K.bool.and_i(a1 && B1 && a3 && a4, a5,
            K.bool.and_i(a1 && B1 && a3, a4,
              K.bool.and_i(a1 && B1, a3, K.bool.and_i(a1, B1, hv1, K.bool.and_l(B1, B2, h12)), htg),
              hwo), hsh), hp), hl),
      K.bool.and_r(B1 && B2, B3, h123))
  (%Equal.sym(U32, Hp.Fd(0n, m1, c), F0, e0) :
    {tmk.WordG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, sh, q, tail, v, _, Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c)) == True{} : Bool};
    (%Equal.sym(U32, Hp.Fd(2n, m1, c), F2, e2) :
      {tmk.WordG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, sh, q, tail, v, F0, _, Hp.Fd(3n, m1, c)) == True{} : Bool};
      (%Equal.sym(U32, Hp.Fd(3n, m1, c), F3, e3) :
        {tmk.WordG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, sh, q, tail, v, F0, F2, _) == True{} : Bool};
        body)))

# the goal of a con_tail scrutinee at register c (mvt: the read of c at st1)
def tmk.CtG(+x: Hp.Cx, +ar: Nat, +nr: Nat, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +r: Nat, +c: U32, +q: Bk.Quan, +v: Bk.Term, mvt: Maybe<&2, Bk.Term>) -> Bool:
  (SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, c) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1) &&
    SS.ScrutValOk.con_tail(mvt, Hp.Cx.ds(x), st1, c, v) && El.Quan.live(q)) && STM.stm.RtInB(rs, st1, c)

def tmk.sc.ct.go(mvt: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +r: Nat, +c: U32, +q: Bk.Quan, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool},
  +e: {SS.V.at(x, meta, st, c, 0n) == mvt : Maybe<&2, Bk.Term>},
  +hsv: {SS.ScrutValOk.con_tail(mvt, Hp.Cx.ds(x), st, c, v) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hrtb: {STM.stm.RtInB(R0, st, c) == True{} : Bool}) ->
  {tmk.CtG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, q, v, SS.V.at(x, meta, st1, c, 0n)) == True{} : Bool}:
  match mvt:
    case None{}:
      K.bool.ff({tmk.CtG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, q, v, SS.V.at(x, meta, st1, c, 0n)) == True{} : Bool}, hsv)
    case Some{+vt}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +s1 = Hp.V.rc(g, m, c, 0n)
      +s2 = El.Eval.vals(ds, vt, False{})
      +s3 = C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}})
      +hrc = K.bool.and_l(s1, s2, K.bool.and_l(s1 && s2, s3, hsv))
      +hs2 = K.bool.and_r(s1, s2, K.bool.and_l(s1 && s2, s3, hsv))
      +hs3 = K.bool.and_r(s1 && s2, s3, hsv)
      +B1 = Hp.V.in(x, st1, L1, c)
      +B2 = Hp.V.all.in(Hp.V.cells(g1, m1, c), x, st1, L1)
      +B3 = STM.stm.RtInB(Con{rt, R1}, st1, c)
      +B4 = Hp.Agree(Hp.V.cells(g, m, c), SS.KCells(m), SS.KCells(m1))
      +hb = tmk.cell(x, meta, st, st1, L1, R0, R1, rt, c, eR, hle, hka, hrts, hA1, hrc, hrtb)
      +h123 = K.bool.and_l(B1 && B2 && B3, B4, hb)
      +hag = K.bool.and_r(B1 && B2 && B3, B4, hb)
      +h12 = K.bool.and_l(B1 && B2, B3, h123)
      +hv1 = SE.se.erv.weaken(ar, nr, 1n+nr, r, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hv)
      +hrc1 = SE.se.rc_le(g, g1, m1, c, 0n, hle, SE.se.kept.rc2(g, m, m1, c, 0n, hag, hrc))
      +e1 = tmk.at_kept(x, meta, st, st1, c, vt, mp, rm1, hle, hag, e)
      +a1 = SS.EnvRegValid(ar, 1n+nr, r)
      +sv = SS.ScrutValOk.con_tail(Some{vt}, ds, st1, c, v)
      +hsv1 : {sv == True{} : Bool} =
        K.bool.and_i(Hp.V.rc(g1, m1, c, 0n) && s2, s3, K.bool.and_i(Hp.V.rc(g1, m1, c, 0n), s2, hrc1, hs2), hs3)
      +body : {tmk.CtG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, q, v, Some{vt}) == True{} : Bool} =
        K.bool.and_i(a1 && B1 && B2 && sv && El.Quan.live(q), B3,
          K.bool.and_i(a1 && B1 && B2 && sv, El.Quan.live(q),
            K.bool.and_i(a1 && B1 && B2, sv,
              K.bool.and_i(a1 && B1, B2, K.bool.and_i(a1, B1, hv1, K.bool.and_l(B1, B2, h12)), K.bool.and_r(B1, B2, h12)),
              hsv1), hl),
          K.bool.and_r(B1 && B2, B3, h123))
      (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st1, c, 0n), Some{vt}, e1) :
        {tmk.CtG(x, ar, nr, st1, L1, Con{rt, R1}, r, c, q, v, _) == True{} : Bool}; body)

# the goal of a con_pair scrutinee at registers ch, ct (mvh, mvt: their reads at st1)
def tmk.CpG(+x: Hp.Cx, +ar: Nat, +nr: Nat, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +rh: Nat, +rt0: Nat, +ch: U32, +ct: U32, +q: Bk.Quan, +v: Bk.Term,
  mvh: Maybe<&2, Bk.Term>, mvt: Maybe<&2, Bk.Term>) -> Bool:
  +g1 = U32.to_nat(Lg.St.next(st1))
  +m1 = Lg.St.cells(st1)
  (SS.EnvRegValid(ar, 1n+nr, rh) && SS.EnvRegValid(ar, 1n+nr, rt0) && Hp.V.in(x, st1, L1, ch) && Hp.V.in(x, st1, L1, ct) &&
    Hp.V.all.in(Hp.V.cells(g1, m1, ch), x, st1, L1) && Hp.V.all.in(Hp.V.cells(g1, m1, ct), x, st1, L1) &&
    SS.ScrutValOk.con_pair(mvh, mvt, Hp.Cx.ds(x), st1, ch, ct, v) && El.Quan.live(q)) &&
    (STM.stm.RtInB(rs, st1, ch) && STM.stm.RtInB(rs, st1, ct))

def tmk.sc.cp.go(mvh: Maybe<&2, Bk.Term>, mvt: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat,
  +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt, +rh: Nat, +rt0: Nat, +ch: U32, +ct: U32,
  +q: Bk.Quan, +v: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hvh: {SS.EnvRegValid(ar, nr, rh) == True{} : Bool},
  +hvt: {SS.EnvRegValid(ar, nr, rt0) == True{} : Bool},
  +eh: {SS.V.at(x, meta, st, ch, 0n) == mvh : Maybe<&2, Bk.Term>},
  +et: {SS.V.at(x, meta, st, ct, 0n) == mvt : Maybe<&2, Bk.Term>},
  +hsv: {SS.ScrutValOk.con_pair(mvh, mvt, Hp.Cx.ds(x), st, ch, ct, v) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +hrh: {STM.stm.RtInB(R0, st, ch) == True{} : Bool},
  +hrt: {STM.stm.RtInB(R0, st, ct) == True{} : Bool}) ->
  {tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, ct, q, v, SS.V.at(x, meta, st1, ch, 0n), SS.V.at(x, meta, st1, ct, 0n)) == True{} : Bool}:
  match mvh mvt:
    case Some{+vh} Some{+vt}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +s1 = Hp.V.rc(g, m, ch, 0n)
      +s2 = Hp.V.rc(g, m, ct, 0n)
      +s3 = El.Eval.vals(ds, vh, False{})
      +s4 = El.Eval.vals(ds, vt, False{})
      +s5 = C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, vh, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}})
      +h4 = K.bool.and_l(s1 && s2 && s3 && s4, s5, hsv)
      +hs5 = K.bool.and_r(s1 && s2 && s3 && s4, s5, hsv)
      +hs4 = K.bool.and_r(s1 && s2 && s3, s4, h4)
      +h3 = K.bool.and_l(s1 && s2 && s3, s4, h4)
      +hs3 = K.bool.and_r(s1 && s2, s3, h3)
      +h2 = K.bool.and_l(s1 && s2, s3, h3)
      +hrch = K.bool.and_l(s1, s2, h2)
      +hrct = K.bool.and_r(s1, s2, h2)
      +Bh1 = Hp.V.in(x, st1, L1, ch)
      +Bh2 = Hp.V.all.in(Hp.V.cells(g1, m1, ch), x, st1, L1)
      +Bh3 = STM.stm.RtInB(Con{rt, R1}, st1, ch)
      +Bh4 = Hp.Agree(Hp.V.cells(g, m, ch), SS.KCells(m), SS.KCells(m1))
      +Bt1 = Hp.V.in(x, st1, L1, ct)
      +Bt2 = Hp.V.all.in(Hp.V.cells(g1, m1, ct), x, st1, L1)
      +Bt3 = STM.stm.RtInB(Con{rt, R1}, st1, ct)
      +Bt4 = Hp.Agree(Hp.V.cells(g, m, ct), SS.KCells(m), SS.KCells(m1))
      +hbh = tmk.cell(x, meta, st, st1, L1, R0, R1, rt, ch, eR, hle, hka, hrts, hA1, hrch, hrh)
      +hbt = tmk.cell(x, meta, st, st1, L1, R0, R1, rt, ct, eR, hle, hka, hrts, hA1, hrct, hrt)
      +hh123 = K.bool.and_l(Bh1 && Bh2 && Bh3, Bh4, hbh)
      +hagh = K.bool.and_r(Bh1 && Bh2 && Bh3, Bh4, hbh)
      +hh12 = K.bool.and_l(Bh1 && Bh2, Bh3, hh123)
      +ht123 = K.bool.and_l(Bt1 && Bt2 && Bt3, Bt4, hbt)
      +hagt = K.bool.and_r(Bt1 && Bt2 && Bt3, Bt4, hbt)
      +ht12 = K.bool.and_l(Bt1 && Bt2, Bt3, ht123)
      +le1 = SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr))
      +a1 = SS.EnvRegValid(ar, 1n+nr, rh)
      +a2 = SS.EnvRegValid(ar, 1n+nr, rt0)
      +hrch1 = SE.se.rc_le(g, g1, m1, ch, 0n, hle, SE.se.kept.rc2(g, m, m1, ch, 0n, hagh, hrch))
      +hrct1 = SE.se.rc_le(g, g1, m1, ct, 0n, hle, SE.se.kept.rc2(g, m, m1, ct, 0n, hagt, hrct))
      +eh1 = tmk.at_kept(x, meta, st, st1, ch, vh, mp, rm1, hle, hagh, eh)
      +et1 = tmk.at_kept(x, meta, st, st1, ct, vt, mp, rm1, hle, hagt, et)
      +r1 = Hp.V.rc(g1, m1, ch, 0n)
      +r2 = Hp.V.rc(g1, m1, ct, 0n)
      +sv = SS.ScrutValOk.con_pair(Some{vh}, Some{vt}, ds, st1, ch, ct, v)
      +hsv1 : {sv == True{} : Bool} =
        K.bool.and_i(r1 && r2 && s3 && s4, s5,
          K.bool.and_i(r1 && r2 && s3, s4, K.bool.and_i(r1 && r2, s3, K.bool.and_i(r1, r2, hrch1, hrct1), hs3), hs4), hs5)
      +P = a1 && a2 && Bh1 && Bt1 && Bh2 && Bt2 && sv && El.Quan.live(q)
      +hP : {P == True{} : Bool} =
        K.bool.and_i(a1 && a2 && Bh1 && Bt1 && Bh2 && Bt2 && sv, El.Quan.live(q),
          K.bool.and_i(a1 && a2 && Bh1 && Bt1 && Bh2 && Bt2, sv,
            K.bool.and_i(a1 && a2 && Bh1 && Bt1 && Bh2, Bt2,
              K.bool.and_i(a1 && a2 && Bh1 && Bt1, Bh2,
                K.bool.and_i(a1 && a2 && Bh1, Bt1,
                  K.bool.and_i(a1 && a2, Bh1,
                    K.bool.and_i(a1, a2, SE.se.erv.weaken(ar, nr, 1n+nr, rh, le1, hvh), SE.se.erv.weaken(ar, nr, 1n+nr, rt0, le1, hvt)),
                    K.bool.and_l(Bh1, Bh2, hh12)),
                  K.bool.and_l(Bt1, Bt2, ht12)),
                K.bool.and_r(Bh1, Bh2, hh12)),
              K.bool.and_r(Bt1, Bt2, ht12)),
            hsv1), hl)
      +body : {tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, ct, q, v, Some{vh}, Some{vt}) == True{} : Bool} =
        K.bool.and_i(P, Bh3 && Bt3, hP,
          K.bool.and_i(Bh3, Bt3, K.bool.and_r(Bh1 && Bh2, Bh3, hh123), K.bool.and_r(Bt1 && Bt2, Bt3, ht123)))
      (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st1, ch, 0n), Some{vh}, eh1) :
        {tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, ct, q, v, _, SS.V.at(x, meta, st1, ct, 0n)) == True{} : Bool};
        (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st1, ct, 0n), Some{vt}, et1) :
          {tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, ct, q, v, Some{vh}, _) == True{} : Bool}; body))
    case Some{_} None{}:
      K.bool.ff({tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, ct, q, v, SS.V.at(x, meta, st1, ch, 0n), SS.V.at(x, meta, st1, ct, 0n)) == True{} : Bool}, hsv)
    case None{} Some{_}:
      K.bool.ff({tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, ct, q, v, SS.V.at(x, meta, st1, ch, 0n), SS.V.at(x, meta, st1, ct, 0n)) == True{} : Bool}, hsv)
    case None{} None{}:
      K.bool.ff({tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, ct, q, v, SS.V.at(x, meta, st1, ch, 0n), SS.V.at(x, meta, st1, ct, 0n)) == True{} : Bool}, hsv)

# =============================================================================
# 4. The scrutinees across the step
# =============================================================================

def tmk.sc1(s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt,
  +nregs: Nat, +sp: U32, +fs: List<&2, A.AF>,
  +hh0: {SS.CgH(x, meta, nregs, st, L, R0, sp, fs, []) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{rt, R1}, sp, fs, []) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hok: {STM.stm.ScOk(x, meta, ar, nr, st, L, s, q, v) == True{} : Bool},
  +hrt: {STM.stm.ScRt1(s, st, R0) == True{} : Bool}) ->
  {STM.stm.ScOk(x, meta, ar, 1n+nr, st1, L1, s, q, v) && STM.stm.ScRt1(s, st1, Con{rt, R1}) == True{} : Bool}:
  match s:
    case Cg.Cg.Scrut.cell{+r}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +c = Lg.St.reg(st, r)
      +a1 = SS.EnvRegValid(ar, nr, r)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
      +a4 = Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L)
      +hv = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, hok)))
      +hh = K.bool.and_r(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, hok))
      +E = tmk.reg_eq(ar, nr, st, st1, r, hfn, hF01, hv)
      (%Equal.sym(U32, Lg.St.reg(st1, r), c, E) :
        {(SS.EnvRegValid(ar, 1n+nr, r) && Hp.V.in(x, st1, L1, _) && SS.V.held.at(x, meta, st1, _, 0n, v) &&
          Hp.V.all.in(Hp.V.cells(g1, m1, _), x, st1, L1)) && (STM.stm.RtInB(Con{rt, R1}, st1, _) || STM.stm.StB(st1, _)) == True{} : Bool};
        tmk.sc.cell.both(STM.stm.RtInB(R0, st, c), x, meta, nregs, ar, nr, st, st1, L, L1, R0, R1, rt, sp, fs, r, c, v, mp, rm1, eR, hle, hka, hrts, hA1,
          hh0, hA, hv, hh, {==}, hag, hrt))
    case Cg.Cg.Scrut.nat_rem{+r, +sub}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +c = Lg.St.reg(st, r)
      +a1 = SS.EnvRegValid(ar, nr, r)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = U32.is_eq(Hp.Tg(m, c), Mc.T.nat())
      +a4 = U32.is_le(sub, Hp.Fd(2n, m, c))
      +a5 = C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(Hp.Fd(2n, m, c), sub))))
      +a6 = El.Quan.live(q)
      +a7 = SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))))
      +a8 = Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L)
      +h7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, hok)
      +h6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, h7)
      +h5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, h6)
      +h4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, h5)
      +h3 = K.bool.and_l(a1 && a2 && a3, a4, h4)
      +h2 = K.bool.and_l(a1 && a2, a3, h3)
      +hv = K.bool.and_l(a1, a2, h2)
      +E = tmk.reg_eq(ar, nr, st, st1, r, hfn, hF01, hv)
      (%Equal.sym(U32, Lg.St.reg(st1, r), c, E) :
        {tmk.NatG(x, meta, ar, nr, st1, L1, Con{rt, R1}, r, _, sub, q, v, Hp.Fd(0n, m1, _), Hp.Fd(2n, m1, _)) == True{} : Bool};
        tmk.sc.nat.at(x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, r, c, sub, q, v, mp, rm1, eR, hle, hka, hrts, hA1, hv,
          K.bool.and_r(a1 && a2, a3, h3), K.bool.and_r(a1 && a2 && a3, a4, h4), K.bool.and_r(a1 && a2 && a3 && a4, a5, h5),
          K.bool.and_r(a1 && a2 && a3 && a4 && a5, a6, h6), K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, h7), hrt))
    case Cg.Cg.Scrut.unit{}:
      K.bool.and_i(STM.stm.ScOk(x, meta, ar, 1n+nr, st1, L1, Cg.Cg.Scrut.unit{}, q, v), True{}, hok, {==})
    case Cg.Cg.Scrut.con_tail{+r}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +c = Lg.St.reg(st, r)
      +a1 = SS.EnvRegValid(ar, nr, r)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L)
      +a4 = SS.ScrutValOk.con_tail(SS.V.at(x, meta, st, c, 0n), ds, st, c, v)
      +a5 = El.Quan.live(q)
      +h4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, hok)
      +h3 = K.bool.and_l(a1 && a2 && a3, a4, h4)
      +hv = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, h3))
      +E = tmk.reg_eq(ar, nr, st, st1, r, hfn, hF01, hv)
      (%Equal.sym(U32, Lg.St.reg(st1, r), c, E) :
        {tmk.CtG(x, ar, nr, st1, L1, Con{rt, R1}, r, _, q, v, SS.V.at(x, meta, st1, _, 0n)) == True{} : Bool};
        tmk.sc.ct.go(SS.V.at(x, meta, st, c, 0n), x, meta, ar, nr, st, st1, L1, R0, R1, rt, r, c, q, v, mp, rm1, eR, hle, hka, hrts, hA1,
          hv, {==}, K.bool.and_r(a1 && a2 && a3, a4, h4), K.bool.and_r(a1 && a2 && a3 && a4, a5, hok), hrt))
    case Cg.Cg.Scrut.con_pair{+rh, +rt0}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +ch = Lg.St.reg(st, rh)
      +ct = Lg.St.reg(st, rt0)
      +a1 = SS.EnvRegValid(ar, nr, rh)
      +a2 = SS.EnvRegValid(ar, nr, rt0)
      +a3 = Hp.V.in(x, st, L, ch)
      +a4 = Hp.V.in(x, st, L, ct)
      +a5 = Hp.V.all.in(Hp.V.cells(g, m, ch), x, st, L)
      +a6 = Hp.V.all.in(Hp.V.cells(g, m, ct), x, st, L)
      +a7 = SS.ScrutValOk.con_pair(SS.V.at(x, meta, st, ch, 0n), SS.V.at(x, meta, st, ct, 0n), ds, st, ch, ct, v)
      +a8 = El.Quan.live(q)
      +h7 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, hok)
      +h6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, h7)
      +h2 = K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, h6))))
      +hvh = K.bool.and_l(a1, a2, h2)
      +hvt = K.bool.and_r(a1, a2, h2)
      +Eh = tmk.reg_eq(ar, nr, st, st1, rh, hfn, hF01, hvh)
      +Et = tmk.reg_eq(ar, nr, st, st1, rt0, hfn, hF01, hvt)
      +hrh = K.bool.and_l(STM.stm.RtInB(R0, st, ch), STM.stm.RtInB(R0, st, ct), hrt)
      +hrt2 = K.bool.and_r(STM.stm.RtInB(R0, st, ch), STM.stm.RtInB(R0, st, ct), hrt)
      (%Equal.sym(U32, Lg.St.reg(st1, rh), ch, Eh) :
        {tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, _, Lg.St.reg(st1, rt0), q, v, SS.V.at(x, meta, st1, _, 0n), SS.V.at(x, meta, st1, Lg.St.reg(st1, rt0), 0n)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.reg(st1, rt0), ct, Et) :
          {tmk.CpG(x, ar, nr, st1, L1, Con{rt, R1}, rh, rt0, ch, _, q, v, SS.V.at(x, meta, st1, ch, 0n), SS.V.at(x, meta, st1, _, 0n)) == True{} : Bool};
          tmk.sc.cp.go(SS.V.at(x, meta, st, ch, 0n), SS.V.at(x, meta, st, ct, 0n), x, meta, ar, nr, st, st1, L1, R0, R1, rt, rh, rt0, ch, ct, q, v,
            mp, rm1, eR, hle, hka, hrts, hA1, hvh, hvt, {==}, {==}, K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, h7),
            K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6 && a7, a8, hok), hrh, hrt2)))
    case Cg.Cg.Scrut.word_tail{+r, +sh}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +c = Lg.St.reg(st, r)
      +a1 = SS.EnvRegValid(ar, nr, r)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = U32.is_eq(Hp.Tg(m, c), Mc.T.word())
      +a4 = Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c))
      +a5 = U32.is_le(sh, Hp.Fd(2n, m, c))
      +a6 = tmk.WP(True{}, v, sh, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c))
      +a7 = El.Quan.live(q)
      +h6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, hok)
      +h5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, h6)
      +h4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, h5)
      +h3 = K.bool.and_l(a1 && a2 && a3, a4, h4)
      +h2 = K.bool.and_l(a1 && a2, a3, h3)
      +hv = K.bool.and_l(a1, a2, h2)
      +E = tmk.reg_eq(ar, nr, st, st1, r, hfn, hF01, hv)
      (%Equal.sym(U32, Lg.St.reg(st1, r), c, E) :
        {tmk.WordG(x, ar, nr, st1, L1, Con{rt, R1}, r, _, sh, q, True{}, v, Hp.Fd(0n, m1, _), Hp.Fd(2n, m1, _), Hp.Fd(3n, m1, _)) == True{} : Bool};
        tmk.sc.word.at(x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, r, c, sh, q, True{}, v, eR, hle, hka, hrts, hA1, hv,
          K.bool.and_r(a1 && a2, a3, h3), K.bool.and_r(a1 && a2 && a3, a4, h4), K.bool.and_r(a1 && a2 && a3 && a4, a5, h5),
          K.bool.and_r(a1 && a2 && a3 && a4 && a5, a6, h6), K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, hok), hrt))
    case Cg.Cg.Scrut.word_val{+r, +sh}:
      +g = U32.to_nat(Lg.St.next(st))
      +g1 = U32.to_nat(Lg.St.next(st1))
      +m = Lg.St.cells(st)
      +m1 = Lg.St.cells(st1)
      +ds = Hp.Cx.ds(x)
      +c = Lg.St.reg(st, r)
      +a1 = SS.EnvRegValid(ar, nr, r)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = U32.is_eq(Hp.Tg(m, c), Mc.T.word())
      +a4 = Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c))
      +a5 = U32.is_le(sh, Hp.Fd(2n, m, c))
      +a6 = tmk.WP(False{}, v, sh, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c))
      +a7 = El.Quan.live(q)
      +h6 = K.bool.and_l(a1 && a2 && a3 && a4 && a5 && a6, a7, hok)
      +h5 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, a6, h6)
      +h4 = K.bool.and_l(a1 && a2 && a3 && a4, a5, h5)
      +h3 = K.bool.and_l(a1 && a2 && a3, a4, h4)
      +h2 = K.bool.and_l(a1 && a2, a3, h3)
      +hv = K.bool.and_l(a1, a2, h2)
      +E = tmk.reg_eq(ar, nr, st, st1, r, hfn, hF01, hv)
      (%Equal.sym(U32, Lg.St.reg(st1, r), c, E) :
        {tmk.WordG(x, ar, nr, st1, L1, Con{rt, R1}, r, _, sh, q, False{}, v, Hp.Fd(0n, m1, _), Hp.Fd(2n, m1, _), Hp.Fd(3n, m1, _)) == True{} : Bool};
        tmk.sc.word.at(x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, r, c, sh, q, False{}, v, eR, hle, hka, hrts, hA1, hv,
          K.bool.and_r(a1 && a2, a3, h3), K.bool.and_r(a1 && a2 && a3, a4, h4), K.bool.and_r(a1 && a2 && a3 && a4, a5, h5),
          K.bool.and_r(a1 && a2 && a3 && a4 && a5, a6, h6), K.bool.and_r(a1 && a2 && a3 && a4 && a5 && a6, a7, hok), hrt))

def tmk.scs.go(ss: List<&2, STM.STM.Sc>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +L: List<&2, U32>, +L1: List<&2, U32>, +R0: List<&2, Hp.Rt>, +R1: List<&2, Hp.Rt>, +rt: Hp.Rt,
  +nregs: Nat, +sp: U32, +fs: List<&2, A.AF>,
  +hh0: {SS.CgH(x, meta, nregs, st, L, R0, sp, fs, []) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{rt, R1}, sp, fs, []) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hss: {STM.stm.ScsOk(x, meta, ar, nr, st, L, ss) == True{} : Bool},
  +hsr: {STM.stm.ScRt(ss, st, R0) == True{} : Bool}) ->
  {STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss) && STM.stm.ScRt(ss, st1, Con{rt, R1}) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      +o0 = STM.stm.ScOk(x, meta, ar, nr, st, L, s, q, v)
      +o1 = STM.stm.ScsOk(x, meta, ar, nr, st, L, rest)
      +t0 = STM.stm.ScRt1(s, st, R0)
      +t1 = STM.stm.ScRt(rest, st, R0)
      +a = tmk.sc1(s, q, v, x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, nregs, sp, fs, hh0, hA, mp, rm1, hfn, hF01, eR, hle, hka, hrts, hA1, hag,
        K.bool.and_l(o0, o1, hss), K.bool.and_l(t0, t1, hsr))
      +b = tmk.scs.go(rest, x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, nregs, sp, fs, hh0, hA, mp, rm1, hfn, hF01, eR, hle, hka, hrts, hA1, hag,
        K.bool.and_r(o0, o1, hss), K.bool.and_r(t0, t1, hsr))
      +A0 = STM.stm.ScOk(x, meta, ar, 1n+nr, st1, L1, s, q, v)
      +A1 = STM.stm.ScRt1(s, st1, Con{rt, R1})
      +B0 = STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, rest)
      +B1 = STM.stm.ScRt(rest, st1, Con{rt, R1})
      K.bool.and_i(A0 && B0, A1 && B1,
        K.bool.and_i(A0, B0, K.bool.and_l(A0, A1, a), K.bool.and_l(B0, B1, b)),
        K.bool.and_i(A1, B1, K.bool.and_r(A0, A1, a), K.bool.and_r(B0, B1, b)))

# the scrutinee facts of a node, from st to st1 across a step that keeps the roots (the facts that
# sx.er.child takes); the new register nr is owned at st1
def tmk.scs.frame(ss: List<&2, STM.STM.Sc>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +v1: Bk.Term,
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hss: {STM.stm.ScsOk(x, meta, ar, nr, st, L, ss) == True{} : Bool},
  +hsr: {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool}) ->
  {STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss) && STM.stm.ScRt(ss, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller)) == True{} : Bool}:
  +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
  +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
  +rt : Hp.Rt = Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}
  +eR = SX.sx.roots.eq(st, st1, ar, nr, os, p_args, rs_caller, hF01, hin, hpl, hfn)
  +hle = SE.se.kept.hle(st, st1, R0, hk01)
  +hka = K.bool.and_l(Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))),
    U32.is_le(Lg.St.next(st), Lg.St.next(st1)), hk01)
  +hrts = SE.se.cgh.rts(x, meta, nregs, st, L, R0, sp, fs, [], hh0)
  +hA1 = tmk.rts_all(x, meta, nregs, st1, L1, Con{rt, R1}, sp, fs, hA)
  tmk.scs.go(ss, x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, nregs, sp, fs, hh0, hA, mp, rm1, hfn, hF01, eR, hle, hka, hrts, hA1, hag, hss, hsr)

# =============================================================================
# 3. The child's facts at the state after the new owned cell (nr holds v)
# =============================================================================

# the new register nr, read from its root at the head of the roots
def tmk.head(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +R1: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +v: Bk.Term,
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, R1}, sp, fs, []) == True{} : Bool}) ->
  {SS.EnvRegValid(ar, 1n+nr, nr) && Hp.V.in(x, st1, L1, Lg.St.reg(st1, nr)) && SS.V.held.at(x, meta, st1, Lg.St.reg(st1, nr), 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Lg.St.reg(st1, nr)), x, st1, L1) == True{} : Bool}:
  +c = Lg.St.reg(st1, nr)
  +a1 = SS.EnvRegValid(ar, 1n+nr, nr)
  +a2 = Hp.V.in(x, st1, L1, c)
  +a3 = SS.V.held.at(x, meta, st1, c, 0n, v)
  +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x, st1, L1)
  +vf = Bool.not(False{}) || El.Eval.vals(Hp.Cx.ds(x), v, False{})
  +hr : {a1 == True{} : Bool} =
    K.bool.or_r(Nat.is_lt(nr, ar), Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_lt(nr, 1n+nr),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)))
  +he = SE.se.op.env_ok_cons(x, meta, nregs, ar, 1n+nr, nr, False{}, v, st1, L1, Nil{}, R1, sp, fs, hr, {==}, {==}, hA)
  K.bool.and_l(a1 && a2 && a3 && a4, vf, K.bool.and_l(a1 && a2 && a3 && a4 && vf, True{}, he))

def tmk.er.tail(+r: Nat, +live: Bool, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +x: Hp.Cx, +meta: Mc.Img.Trie, h: SX.sx.ER(Con{SS.EnvItem{r, live, t}, es}, st, rs, x, meta)) -> SX.sx.ER(es, st, rs, x, meta):
  (_, p) = h
  (_, q) = p
  q

# the env's roots at st1, under the new owned root (sx.er.child's tail)
def tmk.er1(+es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +v: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +henv: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  h: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)) ->
  SX.sx.ER(es, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v}, os}, p_args, rs_caller), x, meta):
  tmk.er.tail(nr, True{}, v, es, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v}, os}, p_args, rs_caller), x, meta,
    SX.sx.er.child(es, x, meta, nregs, ar, nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v, hF01, hfn, hin, hpl,
      henv, mp, rm1, hh0, hk01, hA, hag, h))

# the child's PP at st1 (nr+1 registers, the new owned item, the same env)
def tmk.pp1(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +v: Bk.Term,
  +ep: STM.STM.EP<x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs>,
  +him: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hrm: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  hbase: SE.se.EnvRooted(es, st1, SX.sx.Roots(st1, Con{SS.OwnItem{nr, v}, os}, p_args, rs_caller), x, meta)
) -> STM.STM.PP<x, meta, nregs, ctx, 1n+nr, mrb, loop_in, st1, L1, es, Con{SS.OwnItem{nr, v}, os}, p_args, rs_caller, sp, fs, bd>:
  match ep:
    case STM.STM.EP{+har, +hnr, +hst, +hloop, +hlr, +hpo, +hos, +he0, +hh}:
      +ar = Cg.Cg.ctx.arity(ctx)
      +hlt_loop : {Nat.is_lt(Cg.Cg.r.loop(ar), nr) == True{} : Bool} =
        SE.se.nat_lt_of_succ_le(Cg.Cg.r.loop(ar), nr, SE.se.nat_le_trans(1n+Cg.Cg.r.loop(ar), Cg.Cg.r.first(ar), nr,
          SE.se.nat_le_add_l(3n, 1n+Cg.Cg.r.loop(ar)), har))
      +hlnh : {K.Has(Con{nr, SS.Scratch(ar)}, Cg.Cg.r.loop(ar)) == False{} : Bool} =
        K.bool.or_f(Nat.is_eq(nr, Cg.Cg.r.loop(ar)), K.Has(SS.Scratch(ar), Cg.Cg.r.loop(ar)),
          SE.se.nat_ne_gt(nr, Cg.Cg.r.loop(ar), hlt_loop), SX.sx.scr.loop(ar))
      +eloop = SE.se.frame_below.reg(st, st1, nr, Con{nr, SS.Scratch(ar)}, Cg.Cg.r.loop(ar), hF01, hlt_loop, hlnh)
      +h4 : {SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool} =
        %Equal.sym(U32, Lg.St.reg(st1, Cg.Cg.r.loop(ar)), Lg.St.reg(st, Cg.Cg.r.loop(ar)), eloop) :
          {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}
        hloop
      +hnd = K.bool.and_l(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
      +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
      +hle1 = SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr))
      +h7 : {SS.OwnedOk(ar, 1n+nr, Con{SS.OwnItem{nr, v}, os}) == True{} : Bool} =
        K.bool.and_i(SS.RegsNodup(Con{nr, SS.OwnItems.regs(os)}), SS.RegsInRange(Con{nr, SS.OwnItems.regs(os)}, Cg.Cg.r.first(ar), 1n+nr),
          K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)), SS.RegsNodup(SS.OwnItems.regs(os)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), SX.sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, hin)), hnd),
          K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_lt(nr, 1n+nr), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), 1n+nr),
            K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_lt(nr, 1n+nr), har, SX.sx.nat.lt_succ(nr)),
            SE.se.regs_in_range_weaken(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, 1n+nr, hle1, hin)))
      +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
      +RS2 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, R1}
      +hag01 = K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01)
      +he1 = SX.sx.env.frame(x, meta, nregs, ar, nr, 1n+nr, Con{nr, SS.Scratch(ar)}, st, st1, L, L1, es, RS2, sp, fs, hle1, he0, hF01, hag01, hA,
        SX.sx.env.dj(es, x, meta, ar, nr, st, L, he0, har), hbase)
      STM.STM.PP{
        STM.STM.EP{SE.se.nat_le_succ_r(Cg.Cg.r.first(ar), nr, har), h1n, hz1, h4, hlr, hpo, h7, he1, hA},
        hmrb, SE.se.op.img_agree_refl(x, Lg.St.cells(st1)), him, hrm, SE.se.mem_ok_self(x, st, st1, L1, bd, hD),
        SX.sx.vm.frame(x, meta, st, st1, hfa01, hvm)}

# =============================================================================
# The make-and-own prefix of a bind: the new value v is in register nr
# =============================================================================

# a Lam node's room covers one more cell and its body
def tmk.room4(+n: Nat, +s: Nat, +cap: Nat,
  +h: {Nat.is_le(Nat.add(n, Nat.mul(4n, 1n+s)), cap) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(1n+n, Nat.mul(4n, s)), cap) == True{} : Bool}:
  +m = Nat.mul(4n, s)
  +E1 = XR.xr.mul_add(4n, 1n, s)
  +h1 : {Nat.is_le(Nat.add(n, Nat.add(4n, m)), cap) == True{} : Bool} =
    (%E1 : {Nat.is_le(Nat.add(n, _), cap) == True{} : Bool}; h)
  +E2 : {Nat.add(n, Nat.add(4n, m)) == Nat.add(Nat.add(4n, n), m) : Nat} =
    Equal.trans(Nat, Nat.add(n, Nat.add(4n, m)), Nat.add(Nat.add(n, 4n), m), Nat.add(Nat.add(4n, n), m),
      Equal.sym(Nat, Nat.add(Nat.add(n, 4n), m), Nat.add(n, Nat.add(4n, m)), SE.se.nat_add_assoc(n, 4n, m)),
      Equal.cong(Nat, Nat, z => Nat.add(z, m), Nat.add(n, 4n), Nat.add(4n, n), SE.se.nat_add_comm(n, 4n)))
  +h2 : {Nat.is_le(Nat.add(Nat.add(4n, n), m), cap) == True{} : Bool} =
    (%E2 : {Nat.is_le(_, cap) == True{} : Bool}; h1)
  SE.se.nat_le_trans(Nat.add(1n+n, m), Nat.add(Nat.add(4n, n), m), cap, SE.se.nat_le_add_l(3n, Nat.add(1n+n, m)), h2)

# a Lam's room gives one cell (BdRoom, twice) and the body's room over one more cell
def tmk.room.split(+x: Hp.Cx, +L: List<&2, U32>, +A: U32, +q: Bk.Quan, +b: Bk.Term, bd: SS.Bound,
  h: SS.ERoom(L, Bk.Term.Lam{q, b}, bd), -G: Type,
  k: SE.BdRoom(x, 1n, L, bd) -> SE.BdRoom(x, 1n, L, bd) -> SS.ERoom(Con{A, L}, b, bd) -> G) -> G:
  match bd:
    case SS.Bound.any{}:
      k(Unit{}, Unit{}, Unit{})
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      +m = Nat.mul(4n, Pg.Term.size(b))
      +h1 = tmk.room4(n, Pg.Term.size(b), cap, h)
      +h2 = SE.se.nat_add_le_l(1n+n, m, cap, h1)
      k(h2, h2, h1)

# the facts of a prefix state s against the node's state st0: CgH over RH, the frame, memory, Kept over RS
def tmk.Mid(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State,
  +L: List<&2, U32>, +RH: List<&2, Hp.Rt>, +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, bd: SS.Bound) -> Bool:
  SS.CgH(x, meta, nregs, s, L, RH, sp, fs, []) && SS.FrameBelow(st0, s, nr, Con{nr, SS.Scratch(ar)}) &&
    SS.MemOk(x, st0, s, L, bd) && SS.Kept(st0, s, RS) && SS.SameFixed(st0, s) &&
    I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)) && U32.is_zero(Lg.St.reg(s, Cg.Cg.r.st(ar)))

def tmk.mid.mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State,
  +L: List<&2, U32>, +RH: List<&2, Hp.Rt>, +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, bd: SS.Bound,
  +h1: {SS.CgH(x, meta, nregs, s, L, RH, sp, fs, []) == True{} : Bool},
  +h2: {SS.FrameBelow(st0, s, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +h3: {SS.MemOk(x, st0, s, L, bd) == True{} : Bool},
  +h4: {SS.Kept(st0, s, RS) == True{} : Bool},
  +h5: {SS.SameFixed(st0, s) == True{} : Bool},
  +h6: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)) == True{} : Bool},
  +h7: {U32.is_zero(Lg.St.reg(s, Cg.Cg.r.st(ar))) == True{} : Bool}) ->
  {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RH, RS, sp, fs, bd) == True{} : Bool}:
  +c1 = SS.CgH(x, meta, nregs, s, L, RH, sp, fs, [])
  +c2 = SS.FrameBelow(st0, s, nr, Con{nr, SS.Scratch(ar)})
  +c3 = SS.MemOk(x, st0, s, L, bd)
  +c4 = SS.Kept(st0, s, RS)
  +c5 = SS.SameFixed(st0, s)
  +c6 = I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s))
  +c7 = U32.is_zero(Lg.St.reg(s, Cg.Cg.r.st(ar)))
  K.bool.and_i(c1 && c2 && c3 && c4 && c5 && c6, c7,
    K.bool.and_i(c1 && c2 && c3 && c4 && c5, c6,
      K.bool.and_i(c1 && c2 && c3 && c4, c5,
        K.bool.and_i(c1 && c2 && c3, c4,
          K.bool.and_i(c1 && c2, c3, K.bool.and_i(c1, c2, h1, h2), h3), h4), h5), h6), h7)

def tmk.mid.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State,
  +L: List<&2, U32>, +RH: List<&2, Hp.Rt>, +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, bd: SS.Bound,
  +h: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RH, RS, sp, fs, bd) == True{} : Bool}, -G: Type,
  k: @+h1:{SS.CgH(x, meta, nregs, s, L, RH, sp, fs, []) == True{} : Bool} ->
    @+h2:{SS.FrameBelow(st0, s, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool} ->
    @+h3:{SS.MemOk(x, st0, s, L, bd) == True{} : Bool} ->
    @+h4:{SS.Kept(st0, s, RS) == True{} : Bool} ->
    @+h5:{SS.SameFixed(st0, s) == True{} : Bool} ->
    @+h6:{I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s)) == True{} : Bool} ->
    @+h7:{U32.is_zero(Lg.St.reg(s, Cg.Cg.r.st(ar))) == True{} : Bool} -> G) -> G:
  +c1 = SS.CgH(x, meta, nregs, s, L, RH, sp, fs, [])
  +c2 = SS.FrameBelow(st0, s, nr, Con{nr, SS.Scratch(ar)})
  +c3 = SS.MemOk(x, st0, s, L, bd)
  +c4 = SS.Kept(st0, s, RS)
  +c5 = SS.SameFixed(st0, s)
  +c6 = I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s))
  +c7 = U32.is_zero(Lg.St.reg(s, Cg.Cg.r.st(ar)))
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  k(K.bool.and_l(c1, c2, g2), K.bool.and_r(c1, c2, g2), K.bool.and_r(c1 && c2, c3, g3), K.bool.and_r(c1 && c2 && c3, c4, g4),
    K.bool.and_r(c1 && c2 && c3 && c4, c5, g5), K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6),
    K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h))

# the post of a make-and-own prefix: some L1 holds v's root in nr, with room for the body
def tmk.MkP(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st0: Cr.Cir.State,
  +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, bd: SS.Bound, +v: Bk.Term, +body: Bk.Term, +st1: Cr.Cir.State) -> Type:
  &L1:List<&2, U32> ->
    {tmk.Mid(x, meta, nregs, ar, nr, st0, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, RS}, RS, sp, fs, bd) == True{} : Bool} &
    SS.ERoom(L1, body, bd)

# a set of a scratch register (not the status register) keeps Mid
def tmk.mid.set(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State,
  +L0: List<&2, U32>, +L: List<&2, U32>, +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +r: Nat, +w: U32,
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hw: {K.Has(Con{nr, SS.Scratch(ar)}, r) == True{} : Bool},
  +hne: {Nat.is_eq(r, Cg.Cg.r.st(ar)) == False{} : Bool},
  +h: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd) == True{} : Bool}) ->
  {tmk.Mid(x, meta, nregs, ar, nr, st0, Lg.St.set(s, r, w), L, RS, RS, sp, fs, bd) == True{} : Bool}:
  +W : List<&2, Nat> = Con{nr, SS.Scratch(ar)}
  +s1 = Lg.St.set(s, r, w)
  tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, h,
    {tmk.Mid(x, meta, nregs, ar, nr, st0, s1, L, RS, RS, sp, fs, bd) == True{} : Bool},
    +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 =>
      +ez = SE.se.tr.st_set_reg_miss(s, r, Cg.Cg.r.st(ar), w, hne)
      +hz : {U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.st(ar))) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s1, Cg.Cg.r.st(ar)), Lg.St.reg(s, Cg.Cg.r.st(ar)), ez) : {U32.is_zero(_) == True{} : Bool}; h7)
      tmk.mid.mk(x, meta, nregs, ar, nr, st0, s1, L, RS, RS, sp, fs, bd,
        SE.se.tr.cgh_set(x, meta, nregs, s, r, w, L, RS, sp, fs, [], h1),
        SE.se.op.frame_below_trans(st0, s, s1, nr, nr, W, W, W, SE.se.nat_le_refl(nr),
          K.bool.and_i(SE.se.subset_below(W, nr, W), SE.se.subset_below(W, nr, W), SX.sx.sb.refl(W, nr), SX.sx.sb.refl(W, nr)),
          h2, SE.se.frame_below.set(s, r, w, nr, W, hw)),
        SE.se.tr.memok_set_r(x, st0, s, r, w, L, bd, h3),
        SE.se.kept.trans(x, meta, nregs, st0, s, s1, L0, RS, sp, fs, hh0, h4, SE.se.kept.set(s, r, w, RS)),
        SE.se.tr.same_fixed_set_r(st0, s, r, w, h5),
        SE.se.tr.img_agree_set_r(x, Lg.St.cells(st0), s, r, w, h6),
        hz))

# MakeB of the make into nr, after a prefix state s with Mid, gives MkP
def tmk.fin.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State,
  +L0: List<&2, U32>, +L: List<&2, U32>, +RH: List<&2, Hp.Rt>, +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +body: Bk.Term, +v: Bk.Term, +hv: U32, +av: U32, +bv: U32,
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RH, RS, sp, fs, bd) == True{} : Bool},
  r2: SE.BdRoom(x, 1n, L, bd), r3: SS.ERoom(Con{R.Alloc.cell(s), L}, body, bd),
  +s1: Cr.Cir.State,
  +mpo: {SE.MakeB(x, meta, nregs, s, L, RS, sp, fs, nr, hv, av, bv, v, R.Alloc.cell(s), s1) == True{} : Bool}) ->
  tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s1):
  +A = R.Alloc.cell(s)
  +W : List<&2, Nat> = Con{nr, SS.Scratch(ar)}
  +c1 = SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, v}, RS}, sp, fs, [])
  +c2 = SS.SameFixed(s, s1)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s1))
  +c4 = Lg.St.kept(s, s1, [nr])
  +c5 = U32.is_eq(Lg.St.reg(s1, nr), A)
  +c6 = Nat.is_le(R.Stat(s1), R.Stat(s))
  +c7 = R.Hw(s, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +ck8 = SS.Kept(s, s1, RS)
  +mp_k = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mpo)
  +hk1 = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, ck8, mpo)
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, mp_k)
  +hw = K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, mp_k)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +hst = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrd = K.bool.and_r(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +hk = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +hag = K.bool.and_r(c1 && c2, c3, g3)
  +hcg = K.bool.and_l(c1, c2, g2)
  +hsf = K.bool.and_r(c1, c2, g2)
  +erd = SE.se.u32_eq_ok(Lg.St.reg(s1, nr), A, hrd)
  +hc2 : {SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{Lg.St.reg(s1, nr), 0n, v}, RS}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, nr), A, erd) :
      {SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{_, 0n, v}, RS}, sp, fs, []) == True{} : Bool}; hcg)
  +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s), Lg.St.regs(s1), [nr], 0n), U32.is_le(Lg.St.next(s), Lg.St.next(s1)), hk)
  +hfb = K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(s), Lg.St.regs(s1), nr, W, 0n), SS.SameFixed(s, s1),
    SE.se.mk.rkb(Lg.St.regs(s), Lg.St.regs(s1), nr, nr, SS.Scratch(ar), 0n, hkr), hsf)
  +ez = SE.se.mk.kept_reg(s, s1, nr, Cg.Cg.r.st(ar), hk, hne)
  tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RH, RS, sp, fs, bd, hmid, tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s1),
    +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 =>
      +hz : {U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.st(ar))) == True{} : Bool} =
        (%Equal.sym(U32, Lg.St.reg(s1, Cg.Cg.r.st(ar)), Lg.St.reg(s, Cg.Cg.r.st(ar)), ez) : {U32.is_zero(_) == True{} : Bool}; h7)
      +m1 = tmk.mid.mk(x, meta, nregs, ar, nr, st0, s1, Con{A, L}, Con{Hp.Rt{Lg.St.reg(s1, nr), 0n, v}, RS}, RS, sp, fs, bd,
        hc2,
        SE.se.op.frame_below_trans(st0, s, s1, nr, nr, W, W, W, SE.se.nat_le_refl(nr),
          K.bool.and_i(SE.se.subset_below(W, nr, W), SE.se.subset_below(W, nr, W), SX.sx.sb.refl(W, nr), SX.sx.sb.refl(W, nr)),
          h2, hfb),
        SE.se.op.mem_ok_trans(x, st0, s, s1, L, Con{A, L}, bd, h3, SE.se.mk.memok(x, s, s1, L, A, bd, r2, hst, hw)),
        SE.se.kept.trans(x, meta, nregs, st0, s, s1, L0, RS, sp, fs, hh0, h4, hk1),
        SE.se.same_fixed.trans(st0, s, s1, h5, hsf),
        SE.se.op.img_agree_trans(x, Lg.St.cells(st0), Lg.St.cells(s), Lg.St.cells(s1), h6, hag),
        hz)
      (Con{A, L}, (m1, r3)))

# the make into nr of v's new cell, after a prefix state s with Mid
def tmk.fin.make(+extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term,
  +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +hv: U32, +av: U32, +bv: U32,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(s)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(s)) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(s)) == True{} : Bool},
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(s)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd) == True{} : Bool},
  +eh: {Cr.Cir.eval.in(True{}, h, s) == Some{hv} : Maybe<&2, U32>},
  +ea: {Cr.Cir.eval.in(True{}, a, s) == Some{av} : Maybe<&2, U32>},
  +eb: {Cr.Cir.eval.in(True{}, b, s) == Some{bv} : Maybe<&2, U32>},
  +ht1: {U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool},
  +ht2: {U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool},
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(s), [], v) == True{} : Bool},
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s, st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1)):
  +A = R.Alloc.cell(s)
  +hcg : {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool} =
    tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, hmid, {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool},
      +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => h1)
  t0 = mk(x, meta, nregs, s, L, RS, [], sp, fs, nr, h, a, b, hv, av, bv, v, mp, rm, hic, hdst, hnr, hcg, eh, ea, eb, ht1, ht2, hnode)
  Pm : Cr.Cir.State -> Type = s1 => SE.MakePost(x, meta, nregs, s, L, RS, sp, fs, nr, hv, av, bv, v, A, s1)
  Pk : Cr.Cir.State -> Type = s1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s1)
  tmk.room.split(x, L, A, q, body, bd, her, SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s, Pk),
    r1 => r2 => r3 =>
      SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s, Pm, Pk,
        +s1 => mpo => tmk.fin.post(x, meta, nregs, ar, nr, st0, s, L0, L, RS, RS, sp, fs, bd, body, v, hv, av, bv, hh0, hne, hmid, r2, r3, s1, mpo),
        SE.se.exec.of_tot(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s,
          I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), Pm, SE.se.mk.bdle(x, L, bd, r1), t0)))

# a Lam's room gives its body's room
def tmk.room.body(+L: List<&2, U32>, +q: Bk.Quan, +b: Bk.Term, bd: SS.Bound,
  h: SS.ERoom(L, Bk.Term.Lam{q, b}, bd)) -> SS.ERoom(L, b, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +k = Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(b)))
      SE.se.nat_le_trans(k, 1n+k, cap, SE.se.nat_le_succ_r(k, k, SE.se.nat_le_refl(k)),
        tmk.room4(List.length(&2, U32, L), Pg.Term.size(b), cap, h))

# the set of nr to an image cell c that holds v, after a prefix state s with Mid
def tmk.fin.set(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +extra: List<&2, Cr.Cir.Func>,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term, +e: Cr.Cir.Expr, +c: U32,
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hlt: {Nat.is_lt(nr, Lg.St.nregs(s)) == True{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd) == True{} : Bool},
  +he: {Cr.Cir.eval.in(True{}, e, s) == Some{c} : Maybe<&2, U32>},
  +hc: {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool},
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.set{nr, e}, s, st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1)):
  +W : List<&2, Nat> = Con{nr, SS.Scratch(ar)}
  +s1 = Lg.St.set(s, nr, c)
  +hw : {K.Has(W, nr) == True{} : Bool} = K.bool.or_l(Nat.is_eq(nr, nr), K.Has(SS.Scratch(ar), nr), K.nat.is_eq_refl(nr))
  +ec = SE.se.tr.st_set_reg_hit(s, nr, c, hlt)
  +ez = SE.se.tr.st_set_reg_miss(s, nr, Cg.Cg.r.st(ar), c, hne)
  SE.se.exec.set(x, bd, R.Funcs(extra), nr, e, s, c, st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1), he, hlt,
    tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, hmid, tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s1),
      +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 =>
        +hz : {U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.st(ar))) == True{} : Bool} =
          (%Equal.sym(U32, Lg.St.reg(s1, Cg.Cg.r.st(ar)), Lg.St.reg(s, Cg.Cg.r.st(ar)), ez) : {U32.is_zero(_) == True{} : Bool}; h7)
        +hr0 = SE.se.cgh_static_root(x, meta, nregs, s, L, RS, sp, fs, [], c, 0n, v, h1, hc)
        +hr1 = SE.se.tr.cgh_set(x, meta, nregs, s, nr, c, L, Con{Hp.Rt{c, 0n, v}, RS}, sp, fs, [], hr0)
        +hr2 : {SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{Lg.St.reg(s1, nr), 0n, v}, RS}, sp, fs, []) == True{} : Bool} =
          (%Equal.sym(U32, Lg.St.reg(s1, nr), c, ec) : {SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{_, 0n, v}, RS}, sp, fs, []) == True{} : Bool}; hr1)
        +m1 = tmk.mid.mk(x, meta, nregs, ar, nr, st0, s1, L, Con{Hp.Rt{Lg.St.reg(s1, nr), 0n, v}, RS}, RS, sp, fs, bd,
          hr2,
          SE.se.op.frame_below_trans(st0, s, s1, nr, nr, W, W, W, SE.se.nat_le_refl(nr),
            K.bool.and_i(SE.se.subset_below(W, nr, W), SE.se.subset_below(W, nr, W), SX.sx.sb.refl(W, nr), SX.sx.sb.refl(W, nr)),
            h2, SE.se.frame_below.set(s, nr, c, nr, W, hw)),
          SE.se.tr.memok_set_r(x, st0, s, nr, c, L, bd, h3),
          SE.se.kept.trans(x, meta, nregs, st0, s, s1, L0, RS, sp, fs, hh0, h4, SE.se.kept.set(s, nr, c, RS)),
          SE.se.tr.same_fixed_set_r(st0, s, nr, c, h5),
          SE.se.tr.img_agree_set_r(x, Lg.St.cells(st0), s, nr, c, h6),
          hz)
        (L, (m1, tmk.room.body(L, q, body, bd, her)))))

# =============================================================================
# bind_nat's prefix: ta := fd2(r) - sub; nr := zero if ta == 0, else a new nat cell of ta
# =============================================================================

# the branch of the if; b = (val == 0)
def tmk.nat.br(b: Bool, +extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term, +ta: Nat, +val: U32,
  +hvm: {SX.sx.VmF(x, meta, s) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(s)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd) == True{} : Bool},
  +hr: {Lg.Reg(s, ta) == Some{val} : Maybe<&2, U32>},
  +ev: {v == Hp.V.nat(U32.to_nat(val)) : Bk.Term},
  +eb: {U32.is_eq(val, 0) == b : Bool},
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)),
      Mc.M.make(nr, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0)),
      Mc.M.set(nr, Mc.M.c(Mc.I.zero()))),
    s, st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1)):
  match b:
    case True{}:
      +hcg : {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool} =
        tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, hmid, {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool},
          +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => h1)
      +fix = SE.se.mk.room(x, meta, nregs, s, L, RS, sp, fs, hcg)
      +e0 = SE.se.u32_eq_ok(val, 0, eb)
      +ev0 : {v == Hp.V.nat(0n) : Bk.Term} = (%e0 : {v == Hp.V.nat(U32.to_nat(_)) : Bk.Term}; ev)
      +hc0 = OP3.ops3.img.root(x, meta, nregs, s, L, RS, sp, fs, Mc.I.zero(), Hp.V.nat(0n), hcg,
        OP3.ops3.fx21(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s),
          OP3.ops3.imgok_fixed(x, meta, Lg.St.cells(s), OP3.ops3.fix_imgok(x, meta, nregs, s, fix))), {==})
      +c = Mc.I.zero()
      +hc : {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, v) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool} =
        (%Equal.sym(Bk.Term, v, Hp.V.nat(0n), ev0) : {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, _) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}; hc0)
      tmk.fin.set(x, meta, nregs, extra, ar, nr, st0, s, L0, L, RS, sp, fs, bd, q, body, v, Mc.M.c(c), c,
        hh0, hne, hdst, hmid, {==}, hc, her)
    case False{}:
      +hcg : {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool} =
        tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, hmid, {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool},
          +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => h1)
      +fix = SE.se.mk.room(x, meta, nregs, s, L, RS, sp, fs, hcg)
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{Mc.M.h.nat(), 1, val, 0}
      +A = R.Alloc.cell(s)
      +fp = SE.se.mk.fix_parts(x, meta, nregs, s, fix)
      +hcn = SE.se.mk.counted_of(Cr.Cir.Cells.set(Lg.St.cells(s), A, cell), A, Mc.M.h.nat(), 1, val, 0,
        RP.pr.cells_get_set_same(Lg.St.cells(s), A, cell), {==})
      +hnd0 = OP3.ops3.node_nat(x, R.Make.st(s, 0n, cell), A, val, SE.se.mk.alloc_nz(x, s, fp),
        SE.se.mk.next_make_pos(x, s, 0n, cell, fp), SE.se.mk.cell_at(s, 0n, cell))
      +hnd : {R.Node.ok(x, R.Make.st(s, 0n, cell), A, [], v) == True{} : Bool} =
        (%Equal.sym(Bk.Term, v, Hp.V.nat(U32.to_nat(val)), ev) : {R.Node.ok(x, R.Make.st(s, 0n, cell), A, [], _) == True{} : Bool}; hnd0)
      tmk.fin.make(extra, mk, x, meta, nregs, ar, nr, st0, s, L0, L, RS, sp, fs, bd, q, body, v,
        Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0), Mc.M.h.nat(), val, 0,
        SX.sx.vm.mp(x, meta, s, hvm), SX.sx.vm.rm(x, meta, s, hvm), SX.sx.vm.ic(x, meta, s, hvm), hdst,
        SE.se.tr.cgh_nregs(x, meta, nregs, s, L, RS, sp, fs, [], hcg), hh0, hne, hmid, {==}, hr, {==}, {==}, {==},
        K.bool.and_i(Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), A, cell), A), R.Node.ok(x, R.Make.st(s, 0n, cell), A, [], v), hcn, hnd),
        her)

# MemOk of a state with itself, from the room of a term
def tmk.memok.refl(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +t: Bk.Term, bd: SS.Bound,
  h: SS.ERoom(L, t, bd), -G: Type,
  k: SS.ERoom(L, t, bd) -> @+hm:{SS.MemOk(x, st, st, L, bd) == True{} : Bool} -> G) -> G:
  match bd:
    case SS.Bound.any{}:
      k(Unit{}, SE.se.nat_le_refl(R.Stat(st)))
    case SS.Bound.fin{_, _, +cap}:
      +h2 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(t))), cap) == True{} : Bool} = h
      +hl = SE.se.nat_add_le_l(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(t)), cap, h2)
      k(h2, K.bool.and_i(Nat.is_le(List.length(&2, U32, L), cap) && R.Hw(st, st, Hp.Cx.fi(x), cap),
        Nat.is_le(R.Stat(st), R.Stat(st)),
        K.bool.and_i(Nat.is_le(List.length(&2, U32, L), cap), R.Hw(st, st, Hp.Cx.fi(x), cap), hl,
          SE.se.le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), cap))),
        SE.se.nat_le_refl(R.Stat(st))))

# Mid of the node's state with itself
def tmk.mid.init(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st0: Cr.Cir.State,
  +L0: List<&2, U32>, +RS: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hm: {SS.MemOk(x, st0, st0, L0, bd) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(st0, Cg.Cg.r.st(ar))) == True{} : Bool}) ->
  {tmk.Mid(x, meta, nregs, ar, nr, st0, st0, L0, RS, RS, sp, fs, bd) == True{} : Bool}:
  tmk.mid.mk(x, meta, nregs, ar, nr, st0, st0, L0, RS, RS, sp, fs, bd, hh0,
    SE.se.frame_below.refl(st0, nr, Con{nr, SS.Scratch(ar)}), hm, SE.se.kept.refl(st0, RS), SE.se.same_fixed.refl(st0),
    SE.se.op.img_agree_refl(x, Lg.St.cells(st0)), hz0)

# the whole bind_nat prefix, then rest from the MkP state
def tmk.nat.pre(+extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +L0: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term, +e1: Cr.Cir.Expr, +val: U32,
  +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  +hvm: {SX.sx.VmF(x, meta, st0) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(st0)) == True{} : Bool},
  +hlt: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st0)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(st0, Cg.Cg.r.st(ar))) == True{} : Bool},
  +he1: {Cr.Cir.eval.in(True{}, e1, st0) == Some{val} : Maybe<&2, U32>},
  +ev: {v == Hp.V.nat(U32.to_nat(val)) : Bk.Term},
  her: SS.ERoom(L0, Bk.Term.Lam{q, body}, bd),
  k: @s2:Cr.Cir.State -> tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s2) -> SS.Exec(x, bd, R.Funcs(extra), rest, s2, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.ta(ar), e1), Cr.Cir.Stmt.seq{
      Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)),
        Mc.M.set(nr, Mc.M.c(Mc.I.zero())),
        Mc.M.make(nr, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), rest}},
    st0, Q):
  +F = R.Funcs(extra)
  +ta = Cg.Cg.r.ta(ar)
  +s1 = Lg.St.set(st0, ta, val)
  +sif : Cr.Cir.Stmt = Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(nr, Mc.M.c(Mc.I.zero())),
    Mc.M.make(nr, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0)))
  Pk : Cr.Cir.State -> Type = s2 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s2)
  +en = SE.se.rv.st_set_nregs(st0, ta, val)
  +hlt1 : {Nat.is_lt(ta, Lg.St.nregs(s1)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st0), en) : {Nat.is_lt(ta, _) == True{} : Bool}; hlt)
  +hdst1 : {Nat.is_lt(nr, Lg.St.nregs(s1)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st0), en) : {Nat.is_lt(nr, _) == True{} : Bool}; hdst)
  +ehit = SE.se.tr.st_set_reg_hit(st0, ta, val, hlt)
  +hr1 : {Lg.Reg(s1, ta) == Some{val} : Maybe<&2, U32>} =
    (%ehit : {Lg.Reg(s1, ta) == Some{_} : Maybe<&2, U32>}; ST.st.reg_some(s1, ta, hlt1))
  +hfa1 = K.bool.and_i(SS.SameFixed(st0, s1), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s1)),
    SE.se.tr.same_fixed_set_r(st0, st0, ta, val, SE.se.same_fixed.refl(st0)),
    SE.se.tr.img_agree_set_r(x, Lg.St.cells(st0), st0, ta, val, SE.se.op.img_agree_refl(x, Lg.St.cells(st0))))
  +hvm1 = SX.sx.vm.frame(x, meta, st0, s1, hfa1, hvm)
  +hlta : {Nat.is_lt(ar, ta) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ar, ta, SE.se.nat_le_add_l(3n, 1n+ar))
  +hne_ta : {Nat.is_eq(ta, Cg.Cg.r.st(ar)) == False{} : Bool} = SE.se.nat_ne_gt(ta, ar, hlta)
  +hw_ta : {K.Has(Con{nr, SS.Scratch(ar)}, ta) == True{} : Bool} =
    K.bool.or_r(Nat.is_eq(nr, ta), K.Has(SS.Scratch(ar), ta),
      K.bool.or_l(Nat.is_eq(ta, ta), K.Has([Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar)], ta), K.nat.is_eq_refl(ta)))
  tmk.memok.refl(x, st0, L0, Bk.Term.Lam{q, body}, bd, her, SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{Mc.M.set(ta, e1), Cr.Cir.Stmt.seq{sif, rest}}, st0, Q),
    her2 => +hm0 =>
      +hmid1 = tmk.mid.set(x, meta, nregs, ar, nr, st0, st0, L0, L0, RS, sp, fs, bd, ta, val, hh0, hw_ta, hne_ta,
        tmk.mid.init(x, meta, nregs, ar, nr, st0, L0, RS, sp, fs, bd, hh0, hm0, hz0))
      SE.se.exec.seq(x, bd, F, Mc.M.set(ta, e1), Cr.Cir.Stmt.seq{sif, rest}, st0, Q,
        SE.se.exec.set(x, bd, F, ta, e1, st0, val, s => SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{sif, rest}, s, Q), he1, hlt,
          SE.se.exec.seq(x, bd, F, sif, rest, s1, Q,
            SE.se.exec.wk(x, bd, F, sif, s1, Pk, s2 => SS.Exec(x, bd, F, rest, s2, Q), k,
              SE.se.exec.if(x, bd, F, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(nr, Mc.M.c(Mc.I.zero())),
                Mc.M.make(nr, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0)), s1, Bool.to_u32(U32.is_eq(val, 0)), Pk,
                SE.se.eval_eq0(s1, ta, val, hr1),
                tmk.nat.br(U32.is_eq(val, 0), extra, mk, x, meta, nregs, ar, nr, st0, s1, L0, L0, RS, sp, fs, bd, q, body, v, ta, val,
                  hvm1, hdst1, hh0, hne, hmid1, hr1, ev, {==}, her2)))))))

# =============================================================================
# bind_word's prefix
# =============================================================================

def tmk.wsub_self(n: Nat, w: Word(n)) -> {Word.adc(n, w, w, True{}, True{}) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      match b:
        case True{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, t, t, True{}, True{}), Word.zero(p), tmk.wsub_self(p, t))
        case False{}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, t, t, True{}, True{}), Word.zero(p), tmk.wsub_self(p, t))

def tmk.u32_sub_self(a: U32) -> {U32.sub(a, a) == 0 : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, w, True{}, True{}), Word.zero(32n), tmk.wsub_self(32n, w))

def tmk.nat_le_antisym(a: Nat, b: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, a) == True{} : Bool}) ->
  {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.bool.ff({0n == 1n+q : Nat}, h2)
    case 1n+p 0n:
      K.bool.ff({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, tmk.nat_le_antisym(p, q, h1, h2))

def tmk.nat_add_sub(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  ST.st.nat_sub_add(a, b, h)

def tmk.nat_sub_le(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      SE.se.nat_le_refl(1n+p)
    case 1n+p 1n+q:
      SE.se.nat_le_succ_r(Nat.sub(p, q), p, tmk.nat_sub_le(p, q))

# w - sh as naturals, for sh <= w
def tmk.u32_sub_to_nat(+w: U32, +sh: U32, +hle: {U32.is_le(sh, w) == True{} : Bool}) ->
  {U32.to_nat(U32.sub(w, sh)) == Nat.sub(U32.to_nat(w), U32.to_nat(sh)) : Nat}:
  +nw = U32.to_nat(w)
  +ns = U32.to_nat(sh)
  K.bool.case(U32.is_le(w, sh), {U32.to_nat(U32.sub(w, sh)) == Nat.sub(nw, ns) : Nat},
    +ht =>
      +n1 = Equal.trans(Bool, Nat.is_le(nw, ns), U32.is_le(w, sh), True{}, Equal.sym(Bool, U32.is_le(w, sh), Nat.is_le(nw, ns), IPr.ip.u32_le_nat(w, sh)), ht)
      +n2 = Equal.trans(Bool, Nat.is_le(ns, nw), U32.is_le(sh, w), True{}, Equal.sym(Bool, U32.is_le(sh, w), Nat.is_le(ns, nw), IPr.ip.u32_le_nat(sh, w)), hle)
      +ew = RP.pr.u32_to_nat_inj(w, sh, tmk.nat_le_antisym(nw, ns, n1, n2))
      +X : {U32.to_nat(U32.sub(sh, sh)) == Nat.sub(ns, ns) : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.sub(sh, sh)), 0n, Nat.sub(ns, ns),
          Equal.cong(U32, Nat, z => U32.to_nat(z), U32.sub(sh, sh), 0, tmk.u32_sub_self(sh)),
          Equal.sym(Nat, Nat.sub(ns, ns), 0n, IPr.ip.nat_sub_eq_zero(ns, ns, SE.se.nat_le_refl(ns))))
      (%Equal.sym(U32, w, sh, ew) : {U32.to_nat(U32.sub(_, sh)) == Nat.sub(U32.to_nat(_), ns) : Nat}; X),
    +hf => IPr.ip.u32_sub_nat(w, sh, hf))

# a word of w bits, shifted by sh <= w, is a word of w - sh bits
def tmk.wok.sh(+w: U32, +sh: U32, +v: U32,
  +hok: {Hp.V.word.ok(w, v) == True{} : Bool},
  +hle: {U32.is_le(sh, w) == True{} : Bool}) ->
  {Hp.V.word.ok(U32.sub(w, sh), U32.shrn(v, U32.to_nat(sh))) == True{} : Bool}:
  +nw = U32.to_nat(w)
  +ns = U32.to_nat(sh)
  +d = U32.sub(w, sh)
  +h32 = K.bool.and_l(U32.is_le(w, 32), U32.is_zero(U32.shrn(v, nw)), hok)
  +hz = K.bool.and_r(U32.is_le(w, 32), U32.is_zero(U32.shrn(v, nw)), hok)
  +E = tmk.u32_sub_to_nat(w, sh, hle)
  +n2 = Equal.trans(Bool, Nat.is_le(ns, nw), U32.is_le(sh, w), True{}, Equal.sym(Bool, U32.is_le(sh, w), Nat.is_le(ns, nw), IPr.ip.u32_le_nat(sh, w)), hle)
  +n32 = Equal.trans(Bool, Nat.is_le(nw, 32n), U32.is_le(w, 32), True{}, Equal.sym(Bool, U32.is_le(w, 32), Nat.is_le(nw, U32.to_nat(32)), IPr.ip.u32_le_nat(w, 32)), h32)
  +hd32n : {Nat.is_le(U32.to_nat(d), 32n) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), Nat.sub(nw, ns), E) : {Nat.is_le(_, 32n) == True{} : Bool};
      SE.se.nat_le_trans(Nat.sub(nw, ns), nw, 32n, tmk.nat_sub_le(nw, ns), n32))
  +hd32 : {U32.is_le(d, 32) == True{} : Bool} = Equal.trans(Bool, U32.is_le(d, 32), Nat.is_le(U32.to_nat(d), 32n), True{}, IPr.ip.u32_le_nat(d, 32), hd32n)
  +ES : {U32.shrn(U32.shrn(v, ns), U32.to_nat(d)) == U32.shrn(v, nw) : U32} =
    Equal.trans(U32, U32.shrn(U32.shrn(v, ns), U32.to_nat(d)), U32.shrn(v, Nat.add(ns, U32.to_nat(d))), U32.shrn(v, nw),
      HsP.hd.shrn_add(v, ns, U32.to_nat(d)),
      Equal.cong(Nat, U32, k => U32.shrn(v, k), Nat.add(ns, U32.to_nat(d)), nw,
        Equal.trans(Nat, Nat.add(ns, U32.to_nat(d)), Nat.add(ns, Nat.sub(nw, ns)), nw,
          Equal.cong(Nat, Nat, k => Nat.add(ns, k), U32.to_nat(d), Nat.sub(nw, ns), E), tmk.nat_add_sub(ns, nw, n2))))
  K.bool.and_i(U32.is_le(d, 32), U32.is_zero(U32.shrn(U32.shrn(v, ns), U32.to_nat(d))), hd32,
    (%Equal.sym(U32, U32.shrn(U32.shrn(v, ns), U32.to_nat(d)), U32.shrn(v, nw), ES) : {U32.is_zero(_) == True{} : Bool}; hz))

def tmk.nat_not_lt(a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.bool.tf({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      tmk.nat_not_lt(p, q, h)

# a shift by sh, when w - sh is not zero (so sh < w <= 32): the Cir shift is shrn by sh
def tmk.shr_eq(+w: U32, +sh: U32, +bits: U32,
  +h32: {U32.is_le(w, 32) == True{} : Bool},
  +hle: {U32.is_le(sh, w) == True{} : Bool},
  +hnz: {U32.is_zero(U32.sub(w, sh)) == False{} : Bool}) ->
  {Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, bits, sh) == U32.shrn(bits, U32.to_nat(sh)) : U32}:
  +nw = U32.to_nat(w)
  +ns = U32.to_nat(sh)
  +d = U32.sub(w, sh)
  +n2 = Equal.trans(Bool, Nat.is_le(ns, nw), U32.is_le(sh, w), True{}, Equal.sym(Bool, U32.is_le(sh, w), Nat.is_le(ns, nw), IPr.ip.u32_le_nat(sh, w)), hle)
  +n32 = Equal.trans(Bool, Nat.is_le(nw, 32n), U32.is_le(w, 32), True{}, Equal.sym(Bool, U32.is_le(w, 32), Nat.is_le(nw, U32.to_nat(32)), IPr.ip.u32_le_nat(w, 32)), h32)
  +hlt : {Nat.is_lt(ns, nw) == True{} : Bool} =
    K.bool.case(Nat.is_lt(ns, nw), {Nat.is_lt(ns, nw) == True{} : Bool},
      +ht => ht,
      +hf =>
        +en = tmk.nat_le_antisym(ns, nw, n2, tmk.nat_not_lt(ns, nw, hf))
        +e0 : {U32.to_nat(d) == 0n : Nat} =
          Equal.trans(Nat, U32.to_nat(d), Nat.sub(nw, ns), 0n, tmk.u32_sub_to_nat(w, sh, hle),
            (%Equal.sym(Nat, ns, nw, en) : {Nat.sub(nw, _) == 0n : Nat}; IPr.ip.nat_sub_eq_zero(nw, nw, SE.se.nat_le_refl(nw))))
        +ed = SE.se.u32_to_nat_zero_eq(d, e0)
        K.bool.tf({Nat.is_lt(ns, nw) == True{} : Bool}, (%ed : {U32.is_zero(_) == False{} : Bool}; hnz)))
  +hl32n = SE.se.nat_lt_via(ns, nw, 32n, hlt, n32)
  +hl32 : {U32.is_lt(sh, 32) == True{} : Bool} = Equal.trans(Bool, U32.is_lt(sh, 32), Nat.is_lt(ns, 32n), True{}, IPr.ip.u32_lt_nat(sh, 32), hl32n)
  Equal.cong(U32, U32, z => U32.shrn(bits, U32.to_nat(z)), U32.and(sh, 31), sh, IPr.ip.u32_lt32_and31(sh, hl32))

# a set of register i leaves register j (j != i) as it was
def tmk.reg_set_miss(st: Cr.Cir.State, +i: Nat, +j: Nat, +v: U32,
  +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, i, v), j) == Lg.Reg(st, j) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, _, _, _, _, _, _, _, _, _, _}:
      SE.se.tr.regs_set_miss(regs, i, j, v, hne)

# the test of a register against a constant k
def tmk.eval_eqk(+st: Cr.Cir.State, +r: Nat, +v: U32, +k: U32,
  +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(r), Mc.M.c(k)), st) == Some{Bool.to_u32(U32.is_eq(v, k))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{v}, hr) :
    {Cr.Cir.eval.op(Cr.Cir.Op.eq{}, _, Some{k}) == Some{Bool.to_u32(U32.is_eq(v, k))} : Maybe<&2, U32>}
  {==}

# the inner branch of bind_word; b = (va == 8): nr := the cached byte, or a new word cell
def tmk.word.br2(b: Bool, +extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term, +ta: Nat, +tb: Nat, +va: U32, +vb: U32,
  +hvm: {SX.sx.VmF(x, meta, s) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(s)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd) == True{} : Bool},
  +hra: {Lg.Reg(s, ta) == Some{va} : Maybe<&2, U32>},
  +hrb: {Lg.Reg(s, tb) == Some{vb} : Maybe<&2, U32>},
  +ev: {v == Hp.V.word(U32.to_nat(va), vb) : Bk.Term},
  +hok: {Hp.V.word.ok(va, vb) == True{} : Bool},
  +eb: {U32.is_eq(va, 8) == b : Bool},
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)),
      Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb)),
      Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb)))),
    s, st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1)):
  match b:
    case True{}:
      +hcg : {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool} =
        tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, hmid, {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool},
          +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => h1)
      +fix = SE.se.mk.room(x, meta, nregs, s, L, RS, sp, fs, hcg)
      +e8 = SE.se.u32_eq_ok(va, 8, eb)
      +ev8 : {v == Hp.V.word(8n, vb) : Bk.Term} = (%e8 : {v == Hp.V.word(U32.to_nat(_), vb) : Bk.Term}; ev)
      +hok8 : {Hp.V.word.ok(8, vb) == True{} : Bool} = (%e8 : {Hp.V.word.ok(_, vb) == True{} : Bool}; hok)
      +c = U32.add(Mc.I.cache(), vb)
      +hc0 = OP3.ops3.cache_root(x, meta, nregs, s, L, vb, fix, hok8)
      +hc : {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, v) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool} =
        (%Equal.sym(Bk.Term, v, Hp.V.word(8n, vb), ev8) : {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, _) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}; hc0)
      +he = OP2.ops2.ev_op(s, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.cache()), Mc.M.g(tb), Mc.I.cache(), vb, {==}, hrb)
      tmk.fin.set(x, meta, nregs, extra, ar, nr, st0, s, L0, L, RS, sp, fs, bd, q, body, v,
        Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb)), c, hh0, hne, hdst, hmid, he, hc, her)
    case False{}:
      +hcg : {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool} =
        tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, hmid, {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool},
          +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => h1)
      +fix = SE.se.mk.room(x, meta, nregs, s, L, RS, sp, fs, hcg)
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{Mc.M.h.word(), 1, va, vb}
      +A = R.Alloc.cell(s)
      +fp = SE.se.mk.fix_parts(x, meta, nregs, s, fix)
      +hcn = SE.se.mk.counted_of(Cr.Cir.Cells.set(Lg.St.cells(s), A, cell), A, Mc.M.h.word(), 1, va, vb,
        RP.pr.cells_get_set_same(Lg.St.cells(s), A, cell), {==})
      +hnd0 = OP3.ops3.node_word(x, R.Make.st(s, 0n, cell), A, va, vb, hok, SE.se.mk.alloc_nz(x, s, fp),
        SE.se.mk.next_make_pos(x, s, 0n, cell, fp), SE.se.mk.cell_at(s, 0n, cell))
      +hnd : {R.Node.ok(x, R.Make.st(s, 0n, cell), A, [], v) == True{} : Bool} =
        (%Equal.sym(Bk.Term, v, Hp.V.word(U32.to_nat(va), vb), ev) : {R.Node.ok(x, R.Make.st(s, 0n, cell), A, [], _) == True{} : Bool}; hnd0)
      tmk.fin.make(extra, mk, x, meta, nregs, ar, nr, st0, s, L0, L, RS, sp, fs, bd, q, body, v,
        Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb), Mc.M.h.word(), va, vb,
        SX.sx.vm.mp(x, meta, s, hvm), SX.sx.vm.rm(x, meta, s, hvm), SX.sx.vm.ic(x, meta, s, hvm), hdst,
        SE.se.tr.cgh_nregs(x, meta, nregs, s, L, RS, sp, fs, [], hcg), hh0, hne, hmid, {==}, hra, hrb, {==}, {==},
        K.bool.and_i(Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), A, cell), A), R.Node.ok(x, R.Make.st(s, 0n, cell), A, [], v), hcn, hnd),
        her)

# the outer branch of bind_word; b = (va == 0): nr := the image's WNil, or the inner branch
# (vb is tb's value; it is the word's bits, and the word is ok, only when va != 0)
def tmk.word.br(b: Bool, +extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term, +ta: Nat, +tb: Nat,
  +va: U32, +vb: U32, +vbits: U32,
  +hvm: {SX.sx.VmF(x, meta, s) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(s)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd) == True{} : Bool},
  +hra: {Lg.Reg(s, ta) == Some{va} : Maybe<&2, U32>},
  +hrb: {Lg.Reg(s, tb) == Some{vb} : Maybe<&2, U32>},
  +ev: {v == Hp.V.word(U32.to_nat(va), vbits) : Bk.Term},
  hbits: {U32.is_eq(va, 0) == False{} : Bool} -> {vb == vbits : U32},
  hok: {U32.is_eq(va, 0) == False{} : Bool} -> {Hp.V.word.ok(va, vbits) == True{} : Bool},
  +eb: {U32.is_eq(va, 0) == b : Bool},
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)),
      Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
        Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb))),
      Mc.M.set(nr, Mc.M.c(Mc.I.wnil()))),
    s, st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1)):
  match b:
    case True{}:
      +hcg : {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool} =
        tmk.mid.k(x, meta, nregs, ar, nr, st0, s, L, RS, RS, sp, fs, bd, hmid, {SS.CgH(x, meta, nregs, s, L, RS, sp, fs, []) == True{} : Bool},
          +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => h1)
      +fix = SE.se.mk.room(x, meta, nregs, s, L, RS, sp, fs, hcg)
      +e0 = SE.se.u32_eq_ok(va, 0, eb)
      +ev0 : {v == Hp.V.word(0n, vbits) : Bk.Term} = (%e0 : {v == Hp.V.word(U32.to_nat(_), vbits) : Bk.Term}; ev)
      +hc0 = OP3.ops3.img.root(x, meta, nregs, s, L, RS, sp, fs, Mc.I.wnil(), Hp.V.word(0n, vbits), hcg,
        OP3.ops3.fx20(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s),
          OP3.ops3.imgok_fixed(x, meta, Lg.St.cells(s), OP3.ops3.fix_imgok(x, meta, nregs, s, fix))), {==})
      +c = Mc.I.wnil()
      +hc : {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, v) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool} =
        (%Equal.sym(Bk.Term, v, Hp.V.word(0n, vbits), ev0) : {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, _) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}; hc0)
      tmk.fin.set(x, meta, nregs, extra, ar, nr, st0, s, L0, L, RS, sp, fs, bd, q, body, v, Mc.M.c(c), c,
        hh0, hne, hdst, hmid, {==}, hc, her)
    case False{}:
      +eb2 = hbits(eb)
      +ev2 : {v == Hp.V.word(U32.to_nat(va), vb) : Bk.Term} =
        (%Equal.sym(U32, vb, vbits, eb2) : {v == Hp.V.word(U32.to_nat(va), _) : Bk.Term}; ev)
      +hok2 : {Hp.V.word.ok(va, vb) == True{} : Bool} =
        (%Equal.sym(U32, vb, vbits, eb2) : {Hp.V.word.ok(va, _) == True{} : Bool}; hok(eb))
      Pk : Cr.Cir.State -> Type = st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1)
      SE.se.exec.if(x, bd, R.Funcs(extra), Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
        Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb)), s, Bool.to_u32(U32.is_eq(va, 8)), Pk,
        tmk.eval_eqk(s, ta, va, 8, hra),
        tmk.word.br2(U32.is_eq(va, 8), extra, mk, x, meta, nregs, ar, nr, st0, s, L0, L, RS, sp, fs, bd, q, body, v, ta, tb, va, vb,
          hvm, hdst, hh0, hne, hmid, hra, hrb, ev2, hok2, {==}, her))

# the whole bind_word prefix, then rest from the MkP state
def tmk.word.pre(+extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +L0: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term,
  +e1: Cr.Cir.Expr, +e2: Cr.Cir.Expr, +va: U32, +vb: U32, +vbits: U32,
  +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  +hvm: {SX.sx.VmF(x, meta, st0) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(st0)) == True{} : Bool},
  +hlt: {Nat.is_lt(Cg.Cg.r.tb(ar), Lg.St.nregs(st0)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(st0, Cg.Cg.r.st(ar))) == True{} : Bool},
  +he1: {Cr.Cir.eval.in(True{}, e1, st0) == Some{va} : Maybe<&2, U32>},
  +he2: {Cr.Cir.eval.in(True{}, e2, Lg.St.set(st0, Cg.Cg.r.ta(ar), va)) == Some{vb} : Maybe<&2, U32>},
  +ev: {v == Hp.V.word(U32.to_nat(va), vbits) : Bk.Term},
  hbits: {U32.is_eq(va, 0) == False{} : Bool} -> {vb == vbits : U32},
  hok: {U32.is_eq(va, 0) == False{} : Bool} -> {Hp.V.word.ok(va, vbits) == True{} : Bool},
  her: SS.ERoom(L0, Bk.Term.Lam{q, body}, bd),
  k: @s3:Cr.Cir.State -> tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s3) -> SS.Exec(x, bd, R.Funcs(extra), rest, s3, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.ta(ar), e1), Cr.Cir.Stmt.seq{Mc.M.set(Cg.Cg.r.tb(ar), e2), Cr.Cir.Stmt.seq{
      Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(nr, Mc.M.c(Mc.I.wnil())),
        Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(8)), Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Cg.Cg.r.tb(ar)))),
          Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.g(Cg.Cg.r.tb(ar))))), rest}}},
    st0, Q):
  +F = R.Funcs(extra)
  +ta = Cg.Cg.r.ta(ar)
  +tb = Cg.Cg.r.tb(ar)
  +s1 = Lg.St.set(st0, ta, va)
  +s2 = Lg.St.set(s1, tb, vb)
  +sif : Cr.Cir.Stmt = Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(nr, Mc.M.c(Mc.I.wnil())),
    Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
      Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb))))
  Pk : Cr.Cir.State -> Type = s3 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s3)
  +en1 = SE.se.rv.st_set_nregs(st0, ta, va)
  +en2 = SE.se.rv.st_set_nregs(s1, tb, vb)
  +hltta : {Nat.is_lt(ta, Lg.St.nregs(st0)) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(ta, Lg.St.nregs(st0), SE.se.nat_le_trans(tb, 1n+tb, Lg.St.nregs(st0),
      SE.se.nat_le_succ_r(tb, tb, SE.se.nat_le_refl(tb)), SE.se.nat_succ_le_of_lt(tb, Lg.St.nregs(st0), hlt)))
  +hltb1 : {Nat.is_lt(tb, Lg.St.nregs(s1)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st0), en1) : {Nat.is_lt(tb, _) == True{} : Bool}; hlt)
  +hdst1 : {Nat.is_lt(nr, Lg.St.nregs(s1)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st0), en1) : {Nat.is_lt(nr, _) == True{} : Bool}; hdst)
  +hdst2 : {Nat.is_lt(nr, Lg.St.nregs(s2)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), en2) : {Nat.is_lt(nr, _) == True{} : Bool}; hdst1)
  +hltb2 : {Nat.is_lt(tb, Lg.St.nregs(s2)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), en2) : {Nat.is_lt(tb, _) == True{} : Bool}; hltb1)
  +hlta1 : {Nat.is_lt(ta, Lg.St.nregs(s1)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st0), en1) : {Nat.is_lt(ta, _) == True{} : Bool}; hltta)
  +ehita = SE.se.tr.st_set_reg_hit(st0, ta, va, hltta)
  +hra1 : {Lg.Reg(s1, ta) == Some{va} : Maybe<&2, U32>} =
    (%ehita : {Lg.Reg(s1, ta) == Some{_} : Maybe<&2, U32>}; ST.st.reg_some(s1, ta, hlta1))
  +hne_ba : {Nat.is_eq(tb, ta) == False{} : Bool} = SE.se.nat_ne_gt(tb, ta, SE.se.nat_lt_of_succ_le(ta, tb, SE.se.nat_le_refl(tb)))
  +hra2 : {Lg.Reg(s2, ta) == Some{va} : Maybe<&2, U32>} =
    (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, ta), Lg.Reg(s1, ta), tmk.reg_set_miss(s1, tb, ta, vb, hne_ba)) :
      {_ == Some{va} : Maybe<&2, U32>}; hra1)
  +ehitb = SE.se.tr.st_set_reg_hit(s1, tb, vb, hltb1)
  +hrb2 : {Lg.Reg(s2, tb) == Some{vb} : Maybe<&2, U32>} =
    (%ehitb : {Lg.Reg(s2, tb) == Some{_} : Maybe<&2, U32>}; ST.st.reg_some(s2, tb, hltb2))
  +hfa1 = K.bool.and_i(SS.SameFixed(st0, s1), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s1)),
    SE.se.tr.same_fixed_set_r(st0, st0, ta, va, SE.se.same_fixed.refl(st0)),
    SE.se.tr.img_agree_set_r(x, Lg.St.cells(st0), st0, ta, va, SE.se.op.img_agree_refl(x, Lg.St.cells(st0))))
  +hvm1 = SX.sx.vm.frame(x, meta, st0, s1, hfa1, hvm)
  +hfa2 = K.bool.and_i(SS.SameFixed(s1, s2), I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2)),
    SE.se.tr.same_fixed_set_r(s1, s1, tb, vb, SE.se.same_fixed.refl(s1)),
    SE.se.tr.img_agree_set_r(x, Lg.St.cells(s1), s1, tb, vb, SE.se.op.img_agree_refl(x, Lg.St.cells(s1))))
  +hvm2 = SX.sx.vm.frame(x, meta, s1, s2, hfa2, hvm1)
  +hlta : {Nat.is_lt(ar, ta) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ar, ta, SE.se.nat_le_add_l(3n, 1n+ar))
  +hne_ta : {Nat.is_eq(ta, Cg.Cg.r.st(ar)) == False{} : Bool} = SE.se.nat_ne_gt(ta, ar, hlta)
  +hltb : {Nat.is_lt(ar, tb) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ar, tb, SE.se.nat_le_add_l(4n, 1n+ar))
  +hne_tb : {Nat.is_eq(tb, Cg.Cg.r.st(ar)) == False{} : Bool} = SE.se.nat_ne_gt(tb, ar, hltb)
  +hw_ta : {K.Has(Con{nr, SS.Scratch(ar)}, ta) == True{} : Bool} =
    K.bool.or_r(Nat.is_eq(nr, ta), K.Has(SS.Scratch(ar), ta),
      K.bool.or_l(Nat.is_eq(ta, ta), K.Has([tb, Cg.Cg.r.tc(ar)], ta), K.nat.is_eq_refl(ta)))
  +hw_tb : {K.Has(Con{nr, SS.Scratch(ar)}, tb) == True{} : Bool} =
    K.bool.or_r(Nat.is_eq(nr, tb), K.Has(SS.Scratch(ar), tb),
      K.bool.or_r(Nat.is_eq(ta, tb), K.Has([tb, Cg.Cg.r.tc(ar)], tb),
        K.bool.or_l(Nat.is_eq(tb, tb), K.Has([Cg.Cg.r.tc(ar)], tb), K.nat.is_eq_refl(tb))))
  tmk.memok.refl(x, st0, L0, Bk.Term.Lam{q, body}, bd, her,
    SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{Mc.M.set(ta, e1), Cr.Cir.Stmt.seq{Mc.M.set(tb, e2), Cr.Cir.Stmt.seq{sif, rest}}}, st0, Q),
    her2 => +hm0 =>
      +hmid1 = tmk.mid.set(x, meta, nregs, ar, nr, st0, st0, L0, L0, RS, sp, fs, bd, ta, va, hh0, hw_ta, hne_ta,
        tmk.mid.init(x, meta, nregs, ar, nr, st0, L0, RS, sp, fs, bd, hh0, hm0, hz0))
      +hmid2 = tmk.mid.set(x, meta, nregs, ar, nr, st0, s1, L0, L0, RS, sp, fs, bd, tb, vb, hh0, hw_tb, hne_tb, hmid1)
      SE.se.exec.seq(x, bd, F, Mc.M.set(ta, e1), Cr.Cir.Stmt.seq{Mc.M.set(tb, e2), Cr.Cir.Stmt.seq{sif, rest}}, st0, Q,
        SE.se.exec.set(x, bd, F, ta, e1, st0, va, s => SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{Mc.M.set(tb, e2), Cr.Cir.Stmt.seq{sif, rest}}, s, Q), he1, hltta,
          SE.se.exec.seq(x, bd, F, Mc.M.set(tb, e2), Cr.Cir.Stmt.seq{sif, rest}, s1, Q,
            SE.se.exec.set(x, bd, F, tb, e2, s1, vb, s => SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{sif, rest}, s, Q), he2, hltb1,
              SE.se.exec.seq(x, bd, F, sif, rest, s2, Q,
                SE.se.exec.wk(x, bd, F, sif, s2, Pk, s3 => SS.Exec(x, bd, F, rest, s3, Q), k,
                  SE.se.exec.if(x, bd, F, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(nr, Mc.M.c(Mc.I.wnil())),
                    Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
                      Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb))), s2, Bool.to_u32(U32.is_eq(va, 0)), Pk,
                    SE.se.eval_eq0(s2, ta, va, hra2),
                    tmk.word.br(U32.is_eq(va, 0), extra, mk, x, meta, nregs, ar, nr, st0, s2, L0, L0, RS, sp, fs, bd, q, body, v, ta, tb,
                      va, vb, vbits, hvm2, hdst2, hh0, hne, hmid2, hra2, hrb2, ev, hbits, hok, {==}, her2)))))))))

# a U32 that is not 0 is not zero
def tmk.nz_go(z: Bool, +a: U32, +ez: {U32.is_zero(a) == z : Bool},
  +h: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_zero(a) == False{} : Bool}:
  match z:
    case True{}:
      +e = K.u32.is_zero_t(a, ez)
      +h0 : {True{} == False{} : Bool} = (%e : {U32.is_eq(_, 0) == False{} : Bool}; h)
      K.bool.ff({U32.is_zero(a) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h0))
    case False{}:
      ez

def tmk.nz(+a: U32, +h: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_zero(a) == False{} : Bool}:
  tmk.nz_go(U32.is_zero(a), a, {==}, h)

# a field read through register r, after a set of another register i
def tmk.ev_fk_set(st: Cr.Cir.State, +i: Nat, +w: U32, +r: Nat, +c: U32, +k: Nat,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hne: {Nat.is_eq(i, r) == False{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(k, Mc.M.g(r)), Lg.St.set(st, i, w)) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +s1 = Lg.St.set(s0, i, w)
      +hr1 : {Lg.Reg(s1, r) == Some{c} : Maybe<&2, U32>} =
        (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, r), Lg.Reg(s0, r), tmk.reg_set_miss(s0, i, r, w, hne)) :
          {_ == Some{c} : Maybe<&2, U32>}; hr)
      OP2.ops2.ev_fk(s1, r, c, k, hr1, hi)

# ta is no env register
def tmk.env_ne_ta(+ar: Nat, +nr: Nat, +r: Nat, +h: {SS.EnvRegValid(ar, nr, r) == True{} : Bool}) ->
  {Nat.is_eq(Cg.Cg.r.ta(ar), r) == False{} : Bool}:
  +ta = Cg.Cg.r.ta(ar)
  SE.se.dc.or_elim(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr), {Nat.is_eq(ta, r) == False{} : Bool}, h,
    +h1 => SE.se.nat_ne_gt(ta, r, SE.se.nat_lt_via(r, ar, ta, h1, SE.se.nat_le_add_l(4n, ar))),
    +h2 =>
      +hf = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), h2)
      +h55 : {Nat.is_le(5n+ar, 7n+ar) == True{} : Bool} = SE.se.nat_le_add_l(2n, ar)
      +hl : {Nat.is_lt(ta, r) == True{} : Bool} = SE.se.nat_lt_of_succ_le(ta, r, SE.se.nat_le_trans(5n+ar, 7n+ar, r, h55, hf))
      Equal.trans(Bool, Nat.is_eq(ta, r), Nat.is_eq(r, ta), False{}, K.nat.is_eq_sym(ta, r), SE.se.nat_ne_gt(r, ta, hl)))

# =============================================================================
# bind_con_tail's prefix: inc rt; nr := a new Tup{Q1, rt's term, unit}
# =============================================================================

# registers read the same from states with the same registers
def tmk.reg_of_regs(s1: Cr.Cir.State, st: Cr.Cir.State, +r: Nat,
  +he: {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}) -> {Lg.Reg(s1, r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  match s1 st:
    case Cr.Cir.State{+ra, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{+rb, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, l => List.get(&2, U32, l, r), ra, rb, he)

# the make into nr of v's new cell with the parents ps, after a prefix state s with Mid over RH
def tmk.fin.make_ps(+extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +RH: List<&2, Hp.Rt>,
  +RS: List<&2, Hp.Rt>, +ps: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +v: Bk.Term,
  +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +hv: U32, +av: U32, +bv: U32,
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(s)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(s)) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(s)) == True{} : Bool},
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(s)) == True{} : Bool},
  +hcgp: {SS.CgH(x, meta, nregs, s, L, List.append(&2, Hp.Rt, ps, RS), sp, fs, []) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, RH, RS, sp, fs, bd) == True{} : Bool},
  +eh: {Cr.Cir.eval.in(True{}, h, s) == Some{hv} : Maybe<&2, U32>},
  +ea: {Cr.Cir.eval.in(True{}, a, s) == Some{av} : Maybe<&2, U32>},
  +eb: {Cr.Cir.eval.in(True{}, b, s) == Some{bv} : Maybe<&2, U32>},
  +ht1: {U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool},
  +ht2: {U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool},
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(s), ps, v) == True{} : Bool},
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s, st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, st1)):
  +A = R.Alloc.cell(s)
  t0 = mk(x, meta, nregs, s, L, RS, ps, sp, fs, nr, h, a, b, hv, av, bv, v, mp, rm, hic, hdst, hnr, hcgp, eh, ea, eb, ht1, ht2, hnode)
  Pm : Cr.Cir.State -> Type = s1 => SE.MakePost(x, meta, nregs, s, L, RS, sp, fs, nr, hv, av, bv, v, A, s1)
  Pk : Cr.Cir.State -> Type = s1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, v, body, s1)
  tmk.room.split(x, L, A, q, body, bd, her, SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s, Pk),
    r1 => r2 => r3 =>
      SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s, Pm, Pk,
        +s1 => mpo => tmk.fin.post(x, meta, nregs, ar, nr, st0, s, L0, L, RH, RS, sp, fs, bd, body, v, hv, av, bv, hh0, hne, hmid, r2, r3, s1, mpo),
        SE.se.exec.of_tot(x, bd, R.Funcs(extra), Mc.M.make(nr, h, a, b), s,
          I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), Pm, SE.se.mk.bdle(x, L, bd, r1), t0)))

# the make of Tup{Q1, vt, unit} into nr, after the inc of rt (state s, roots RT :: RS)
def tmk.ct.mk(+extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +s: Cr.Cir.State, +L0: List<&2, U32>, +L: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +rt: Nat, +ct: U32, +vt: Bk.Term,
  +hvm: {SX.sx.VmF(x, meta, s) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(s)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hmid: {tmk.Mid(x, meta, nregs, ar, nr, st0, s, L, Con{Hp.Rt{ct, 0n, vt}, RS}, RS, sp, fs, bd) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, s, L, Con{Hp.Rt{ct, 0n, vt}, RS}, sp, fs, []) == True{} : Bool},
  +hrt: {Lg.Reg(s, rt) == Some{ct} : Maybe<&2, U32>},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), vt, False{}) == True{} : Bool},
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), s,
    st1 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, body, st1)):
  +m = Lg.St.cells(s)
  +crg = VM.CallerRegs(sp)
  +lu = Mc.I.lab(Mc.N.unit())
  +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
  +t1 = {Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +R1 = {Con{Hp.Rt{ct, 0n, vt}, RS} : List<&2, Hp.Rt>}
  +ps1 = {[Hp.Rt{ct, 0n, vt}, Hp.Rt{lu, 0n, tu}] : List<&2, Hp.Rt>}
  +mp = SX.sx.vm.mp(x, meta, s, hvm)
  +rm = SX.sx.vm.rm(x, meta, s, hvm)
  +hic = SX.sx.vm.ic(x, meta, s, hvm)
  +hlu = UR.ur.unit(x, meta, nregs, s, L, R1, sp, fs, hcg)
  +hb = SE.se.cgh_static_root(x, meta, nregs, s, L, R1, sp, fs, [], lu, 0n, tu, hcg, hlu)
  +hcg0 = SE.se.cgh_rts_swap(x, meta, nregs, s, L, [], Hp.Rt{lu, 0n, tu}, Hp.Rt{ct, 0n, vt}, RS, sp, fs, [], hb)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, s, L, Con{Hp.Rt{ct, 0n, vt}, Con{Hp.Rt{lu, 0n, tu}, RS}}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, s), hcg0)
  +hHu = VD.vmd.cgh.fwd(x, meta, nregs, crg, s, L, Con{Hp.Rt{lu, 0n, tu}, Con{Hp.Rt{ct, 0n, vt}, RS}}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, s), hb)
  +etu = OP2.ops2.hst_tm(x, crg, s, L, lu, tu, Con{Hp.Rt{ct, 0n, vt}, RS}, fs, hHu)
  +hfu = Ret.rt.tp.fv0_lab(x, m, lu, U32.to_nat(Lg.St.next(s)), Pg.Program.name.unit(), etu)
  +kn = OP2.ops2.kid(x, meta, nregs, s, L, ct, vt, RS, sp, fs, hcg)
  +k1 = SS.V.held.at(x, meta, s, ct, 0n, vt)
  +k2 = Lg.St.is_cell(s, ct)
  +k3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, ct), x, s, L)
  +hi = K.bool.and_r(k1, k2, K.bool.and_l(k1 && k2, k3, kn))
  +heldn = K.bool.and_l(k1, k2, K.bool.and_l(k1 && k2, k3, kn))
  +d1 = El.Term.is_data(vt)
  +eda1 = SE.se.cq.data_of_held(x, meta, s, ct, 0n, vt, heldn)
  +fv1 = U32.max(Hp.Fv(m, ct), Hp.Fv(m, lu))
  +efv1 : {U32.shrn(Hp.Fd(0n, m, ct), 13n) == fv1 : U32} = Equal.sym(U32, fv1, Hp.Fv(m, ct),
    Equal.trans(U32, fv1, U32.max(Hp.Fv(m, ct), 0), Hp.Fv(m, ct),
      Equal.cong(U32, U32, z => U32.max(Hp.Fv(m, ct), z), Hp.Fv(m, lu), 0, hfu), Ret.rt.u32.max_zero_r(Hp.Fv(m, ct))))
  +fl1 = U32.or(256, Bool.pick(U32, d1, 512, 0))
  +hdr1 = Mc.Img.header(Mc.T.tup(), 1, fl1, fv1)
  +he1 : {Cr.Cir.eval.in(True{}, OP2.ops2.hE(rt), s) == Some{hdr1} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, OP2.ops2.hE(rt), s), Some{OP2.ops2.rawE(Hp.Fd(0n, m, ct))}, Some{hdr1},
      OP2.ops2.ev_hE(s, rt, ct, hrt, hi),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, OP2.ops2.rawE(Hp.Fd(0n, m, ct)), hdr1, OP2.ops2.rawE_eq(Hp.Fd(0n, m, ct), d1, fv1, eda1, efv1)))
  +hfv_lt1 = Ret.rt.sp.fv_lt_524288(fv1, Ret.rt.sp.u32_max_le(Hp.Fv(m, ct), Hp.Fv(m, lu), 524287,
    Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, ct)), Ret.rt.sp.fv_le_max(Hp.Fd(0n, m, lu))))
  +etg1 = Hs.hd.tag_of(Mc.T.tup(), 1, fl1, fv1, Ret.rt.tupa.fits(Bk.Quan.Q1{}, d1, fv1, hfv_lt1))
  +htr1 : {U32.is_eq(U32.and(hdr1, 63), Mc.T.ref()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr1), Mc.T.tup(), etg1) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; {==})
  +htf1 : {U32.is_eq(U32.and(hdr1, 63), Mc.K.free()) == False{} : Bool} =
    (%Equal.sym(U32, Hs.Hd.tag(hdr1), Mc.T.tup(), etg1) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; {==})
  +hvt1 : {El.Eval.vals(Hp.Cx.ds(x), t1, False{}) == True{} : Bool} = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), vt, False{}), True{}, hv, {==})
  +hmn1 = OP2.ops2.tp.mk_node(x, SP.HSt(crg, s), L, fs, 0n, RS, ct, lu, vt, tu, Bk.Quan.Q1{}, d1, hH, OP2.ops2.and_true_sym(d1), hvt1)
  +hnode1 = OP2.ops2.mk_hst(x, crg, s, Mc.T.tup(), 1, ct, lu, ps1, t1, d1, hmn1)
  tmk.fin.make_ps(extra, mk, x, meta, nregs, ar, nr, st0, s, L0, L, R1, RS, ps1, sp, fs, bd, q, body, t1,
    OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(lu), hdr1, ct, lu, mp, rm, hic, hdst,
    SE.se.tr.cgh_nregs(x, meta, nregs, s, L, R1, sp, fs, [], hcg), hcg0, hh0, hne, hmid, he1, hrt, {==}, htr1, htf1, hnode1, her)

# after the inc of rt: the make, then rest
def tmk.ct.after(+extra: List<&2, Cr.Cir.Func>, mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +L0: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +rt: Nat, +ct: U32, +vt: Bk.Term,
  +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  +hvm: {SX.sx.VmF(x, meta, st0) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(st0)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(st0, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hrt: {Lg.Reg(st0, rt) == Some{ct} : Maybe<&2, U32>},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), vt, False{}) == True{} : Bool},
  her2: SS.ERoom(L0, Bk.Term.Lam{q, body}, bd),
  +hm0: {SS.MemOk(x, st0, st0, L0, bd) == True{} : Bool},
  k: @s2:Cr.Cir.State -> tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, body, s2) ->
    SS.Exec(x, bd, R.Funcs(extra), rest, s2, Q),
  +s1: Cr.Cir.State,
  pq: SBr.IncPostSS(x, meta, nregs, st0, L0, RS, sp, fs, ct, 0n, vt, s1)) ->
  SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), rest}, s1, Q):
  (+hb2, +hrg) = pq
  +F = R.Funcs(extra)
  +MK = Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit())))
  +t1 = {Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +R1 = {Con{Hp.Rt{ct, 0n, vt}, RS} : List<&2, Hp.Rt>}
  +W : List<&2, Nat> = Con{nr, SS.Scratch(ar)}
  Pk : Cr.Cir.State -> Type = s2 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, t1, body, s2)
  +c1 = SS.CgH(x, meta, nregs, s1, L0, R1, sp, fs, [])
  +c2 = SS.SameFixed(st0, s1)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(s1))
  +c4 = U32.is_eq(Lg.St.next(s1), Lg.St.next(st0))
  +c5 = Nat.is_le(R.Stat(s1), R.Stat(st0))
  +c6 = SS.Kept(st0, s1, RS)
  +q5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, hb2)
  +hk = K.bool.and_r(c1 && c2 && c3 && c4 && c5, c6, hb2)
  +q4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, q5)
  +hst = K.bool.and_r(c1 && c2 && c3 && c4, c5, q5)
  +q3 = K.bool.and_l(c1 && c2 && c3, c4, q4)
  +hnx = K.bool.and_r(c1 && c2 && c3, c4, q4)
  +q2 = K.bool.and_l(c1 && c2, c3, q3)
  +hag = K.bool.and_r(c1 && c2, c3, q3)
  +hcg = K.bool.and_l(c1, c2, q2)
  +hsf = K.bool.and_r(c1, c2, q2)
  +hvm1 = SX.sx.vm.frame(x, meta, st0, s1, K.bool.and_i(c2, c3, hsf, hag), hvm)
  +ez = tmk.reg_of_regs(s1, st0, Cg.Cg.r.st(ar), hrg)
  +hz1 : {U32.is_zero(Lg.St.reg(s1, Cg.Cg.r.st(ar))) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, Cg.Cg.r.st(ar)), Lg.Reg(st0, Cg.Cg.r.st(ar)), ez) :
      {U32.is_zero(Maybe.default(&2, U32, _, 0)) == True{} : Bool}; hz0)
  +hrt1 : {Lg.Reg(s1, rt) == Some{ct} : Maybe<&2, U32>} =
    (%Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, rt), Lg.Reg(st0, rt), tmk.reg_of_regs(s1, st0, rt, hrg)) :
      {_ == Some{ct} : Maybe<&2, U32>}; hrt)
  +en = Equal.cong(List<&2, U32>, Nat, l => List.length(&2, U32, l), Lg.St.regs(s1), Lg.St.regs(st0), hrg)
  +hdst1 : {Nat.is_lt(nr, Lg.St.nregs(s1)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s1), Lg.St.nregs(st0), en) : {Nat.is_lt(nr, _) == True{} : Bool}; hdst)
  +hmid1 = tmk.mid.mk(x, meta, nregs, ar, nr, st0, s1, L0, R1, RS, sp, fs, bd, hcg,
    SE.se.frame_below.of_regs(st0, s1, nr, W, hrg, hsf),
    SE.se.mem_ok_step(x, st0, st0, s1, L0, bd, hm0, hnx, hst),
    hk, hsf, hag, hz1)
  SE.se.exec.seq(x, bd, F, MK, rest, s1, Q,
    SE.se.exec.wk(x, bd, F, MK, s1, Pk, s2 => SS.Exec(x, bd, F, rest, s2, Q), k,
      tmk.ct.mk(extra, mk, x, meta, nregs, ar, nr, st0, s1, L0, L0, RS, sp, fs, bd, q, body, rt, ct, vt,
        hvm1, hdst1, hh0, hne, hmid1, hcg, hrt1, hv, her2)))

# the whole bind_con_tail prefix (inc rt, then the make), then rest from the MkP state
def tmk.ct.pre(+extra: List<&2, Cr.Cir.Func>, inc: SE.IncSS(extra), mk: SE.MakeSS(extra), +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat,
  +ar: Nat, +nr: Nat, +st0: Cr.Cir.State, +L0: List<&2, U32>, +RS: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +q: Bk.Quan, +body: Bk.Term, +rt: Nat, +ct: U32, +vt: Bk.Term,
  +rest: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  +hvm: {SX.sx.VmF(x, meta, st0) == True{} : Bool},
  +hdst: {Nat.is_lt(nr, Lg.St.nregs(st0)) == True{} : Bool},
  +hh0: {SS.CgH(x, meta, nregs, st0, L0, RS, sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(st0, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hrt: {Lg.Reg(st0, rt) == Some{ct} : Maybe<&2, U32>},
  +hv0: {SS.V.held.at(x, meta, st0, ct, 0n, vt) && Hp.V.in(x, st0, L0, ct) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), ct), x, st0, L0) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, RS), 64n) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), vt, False{}) == True{} : Bool},
  her: SS.ERoom(L0, Bk.Term.Lam{q, body}, bd),
  k: @s2:Cr.Cir.State -> tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, body, s2) ->
    SS.Exec(x, bd, R.Funcs(extra), rest, s2, Q)) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Cr.Cir.Stmt.seq{Mc.M.inc(rt), Cr.Cir.Stmt.seq{Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), rest}},
    st0, Q):
  +F = R.Funcs(extra)
  +MK = Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit())))
  +t1 = {Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +R1 = {Con{Hp.Rt{ct, 0n, vt}, RS} : List<&2, Hp.Rt>}
  +W : List<&2, Nat> = Con{nr, SS.Scratch(ar)}
  Pi : Cr.Cir.State -> Type = s1 => SBr.IncPostSS(x, meta, nregs, st0, L0, RS, sp, fs, ct, 0n, vt, s1)
  Pk : Cr.Cir.State -> Type = s2 => tmk.MkP(x, meta, nregs, ar, nr, st0, RS, sp, fs, bd, t1, body, s2)
  tmk.memok.refl(x, st0, L0, Bk.Term.Lam{q, body}, bd, her, SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{Mc.M.inc(rt), Cr.Cir.Stmt.seq{MK, rest}}, st0, Q),
    her2 => +hm0 =>
      td = inc(x, meta, nregs, st0, L0, RS, sp, fs, rt, ct, 0n, vt, SX.sx.vm.mp(x, meta, st0, hvm), SX.sx.vm.rm(x, meta, st0, hvm),
        SX.sx.vm.ic(x, meta, st0, hvm), hh0, hrt, hv0, hb)
      ex1 = SE.se.exec.of_tot(x, bd, F, Mc.M.inc(rt), st0, 0n, Pi, SE.se.bdle0(x, bd), td)
      SE.se.exec.seq(x, bd, F, Mc.M.inc(rt), Cr.Cir.Stmt.seq{MK, rest}, st0, Q,
        SE.se.exec.wk(x, bd, F, Mc.M.inc(rt), st0, Pi, s1 => SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{MK, rest}, s1, Q),
          +s1 => pq => tmk.ct.after(extra, mk, x, meta, nregs, ar, nr, st0, L0, RS, sp, fs, bd, q, body, rt, ct, vt, rest, Q,
            hvm, hdst, hh0, hne, hz0, hrt, hv, her2, hm0, k, s1, pq),
          ex1)))
