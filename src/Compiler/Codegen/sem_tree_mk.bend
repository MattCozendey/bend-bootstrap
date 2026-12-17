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
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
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
          Hp.V.all.in(Hp.V.cells(g1, m1, _), x, st1, L1)) && STM.stm.RtInB(Con{rt, R1}, st1, _) == True{} : Bool};
        tmk.sc.cell.at(x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, r, c, v, mp, rm1, eR, hle, hka, hrts, hA1, hv, hh, hrt))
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
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +eR: {R1 == R0 : List<&2, Hp.Rt>},
  +hle: {Nat.is_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st1))) == True{} : Bool},
  +hka: {Hp.Agree(Hp.Rts.cells(R0, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st1))) == True{} : Bool},
  +hrts: {SS.Rts(R0, x, meta, st) == True{} : Bool},
  +hA1: {Hp.V.all.in(Hp.Rts.cells(Con{rt, R1}, st1), x, st1, L1) == True{} : Bool},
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
      +a = tmk.sc1(s, q, v, x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, mp, rm1, hfn, hF01, eR, hle, hka, hrts, hA1,
        K.bool.and_l(o0, o1, hss), K.bool.and_l(t0, t1, hsr))
      +b = tmk.scs.go(rest, x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, mp, rm1, hfn, hF01, eR, hle, hka, hrts, hA1,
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
  +hsr: {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}) ->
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
  tmk.scs.go(ss, x, meta, ar, nr, st, st1, L, L1, R0, R1, rt, mp, rm1, hfn, hF01, eR, hle, hka, hrts, hA1, hss, hsr)
