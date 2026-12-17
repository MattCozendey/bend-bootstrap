# compiler: helpers for sem_expr's se.op.emit_prim1 (filled in sem_expr_ops3)
# ==========================================================================
# Does not import sem_expr_ops3, so that sem_expr_ops3 can import it.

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
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/view.bend as HpV
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/prims/impl.bend as PrP
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_vm.bend as VM
import ./sem_vm_dec.bend as VD
import ./sem_vm_make.bend as VMK
import ./sem_prims.bend as SP
import ./sem_inline_prims.bend as IPr
import ./sem_eprim2.bend as EP2
import ./sem_expr_ops2.bend as OP2
import ../Machine/moves/ret.bend as Ret
import ../Machine/routines/prims.bend as RP
import ../Machine/routines/out.bend as RO
import ../Machine/routines/input.bend as RIn
import ../Machine/moves/prim_paths.bend as PP
import ./sem_read_bool.bend as RB

def ep1.file() -> Unit:
  Unit{}

# Section 1: small facts
# ----------------------

# a stuck term cannot also step to a value
def ep1.stuck_contra(+ds: List<&2, Bk.Def>, +t: Bk.Term, +r: Bk.Term,
  hsk: SS.Eval.stuck(ds, t), hs: Pr.Steps(ds, t, r),
  +hvr: {El.Eval.vals(ds, r, False{}) == True{} : Bool}) -> Empty:
  (+k1, p1) = hsk
  (+u1, p2) = p1
  (+hk1, p3) = p2
  (hnv1, hns1) = p3
  (+j, hj) = hs
  +hns2 = AP.am.ev.stops(ds, r, hvr)
  +eu = SE.se.eval_nf.unique(k1, 1n+j, ds, t, u1, r, hk1, hj, hns1, hns2)
  +hv1 : {El.Eval.vals(ds, u1, False{}) == True{} : Bool} =
    (%Equal.sym(Bk.Term, u1, r, eu) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hvr)
  +hff : {True{} == False{} : Bool} = Equal.trans(Bool, True{}, El.Eval.vals(ds, u1, False{}), False{},
    Equal.sym(Bool, El.Eval.vals(ds, u1, False{}), True{}, hv1), hnv1)
  K.bool.tf(Empty, hff)

# the law's hst, with the call's value r: the target reaches r
def ep1.sem(+ds: List<&2, Bk.Def>, +target: Bk.Term, +tm: Bk.Term, +r: Bk.Term, +bd: SS.Bound,
  hst: Or(SS.Steps0B(ds, target, tm, bd), SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, tm)),
  tb: SS.TermBound(ds, target, bd),
  hs: Pr.Steps(ds, tm, r),
  +hvr: {El.Eval.vals(ds, r, False{}) == True{} : Bool}) -> SS.Steps0B(ds, target, r, bd):
  match hst:
    case Inl{h1}:
      (+j, hj) = hs
      SE.se.steps0.trans.go(ds, target, tm, r, bd, SE.se.steps0.to_steps(ds, target, tm, bd, h1), (1n+j, hj), tb)
    case Inr{h2}:
      (_, hsk) = h2
      Empty.absurd(SS.Steps0B(ds, target, r, bd), ep1.stuck_contra(ds, tm, r, hsk, hs, hvr))

def ep1.agree_refl(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> {Hp.Agree(cs, m, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m, c), Hp.Agree(rest, m, m), HpV.agree.same.refl(m, c), ep1.agree_refl(rest, m))

def ep1.kept_refl(+st: Cr.Cir.State, +rs: List<&2, Hp.Rt>) -> {SS.Kept(st, st, rs) == True{} : Bool}:
  K.bool.and_i(Hp.Agree(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st)), SS.KCells(Lg.St.cells(st))),
    U32.is_le(Lg.St.next(st), Lg.St.next(st)),
    ep1.agree_refl(Hp.Rts.cells(rs, st), SS.KCells(Lg.St.cells(st))), LgP.lg.u32.le_refl(Lg.St.next(st)))

# a register set keeps Kept
def ep1.kept_set(+st: Cr.Cir.State, s1: Cr.Cir.State, +r: Nat, +v: U32, +rs: List<&2, Hp.Rt>,
  +h: {SS.Kept(st, s1, rs) == True{} : Bool}) -> {SS.Kept(st, Lg.St.set(s1, r, v), rs) == True{} : Bool}:
  match s1:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def ep1.reg_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ep1.reg_set(st: Cr.Cir.State, +i: Nat, +v: U32, +j: Nat, +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, i, v), j) == Lg.Reg(st, j) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, _, _, _, _, _, _, _, _, _, _}:
      SE.se.tr.regs_set_miss(regs, i, j, v, hne)

def ep1.reg_kept(+s0: Cr.Cir.State, +s1: Cr.Cir.State, +dst: Nat, +r: Nat,
  +hk: {Lg.St.kept(s0, s1, [dst]) == True{} : Bool},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool}) -> {Lg.Reg(s1, r) == Lg.Reg(s0, r) : Maybe<&2, U32>}:
  +hr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(s0), Lg.St.next(s1)), hk)
  +hw : {K.Has([dst], Nat.add(0n, r)) == False{} : Bool} =
    (%Equal.sym(Bool, Nat.is_eq(dst, r), False{}, hne) : {Bool.or(_, False{}) == False{} : Bool}; {==})
  +eg = LgP.lg.regs.kept_get(Lg.St.regs(s0), Lg.St.regs(s1), [dst], 0n, r, hr, hw)
  Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r), List.get(&2, U32, Lg.St.regs(s1), r), Lg.Reg(s0, r),
    ep1.reg_get(s1, r),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(s1), r), List.get(&2, U32, Lg.St.regs(s0), r), Lg.Reg(s0, r),
      eg, Equal.sym(Maybe<&2, U32>, Lg.Reg(s0, r), List.get(&2, U32, Lg.St.regs(s0), r), ep1.reg_get(s0, r))))

def ep1.fb_regs(+st: Cr.Cir.State, +s1: Cr.Cir.State, +s3: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +hfb: {SS.FrameBelow(st, s1, nr, ws) == True{} : Bool},
  +he: {Lg.St.regs(s3) == Lg.St.regs(s1) : List<&2, U32>},
  +hsf: {SS.SameFixed(st, s3) == True{} : Bool}) -> {SS.FrameBelow(st, s3, nr, ws) == True{} : Bool}:
  +hk1 = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, ws, 0n), SS.SameFixed(st, s1), hfb)
  +hk3 : {SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s3), nr, ws, 0n) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Lg.St.regs(s3), Lg.St.regs(s1), he) :
      {SS.RegsKeptBelow(Lg.St.regs(st), _, nr, ws, 0n) == True{} : Bool}; hk1)
  K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s3), nr, ws, 0n), SS.SameFixed(st, s3), hk3, hsf)

# the frame of a prim: dst and the scratch registers
def ep1.sb_self(+dst: Nat, +ar: Nat, +nr: Nat) ->
  {SE.se.subset_below(Con{dst, SS.Scratch(ar)}, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool}:
  +ta : Nat = Cg.Cg.r.ta(ar)
  +tb : Nat = Cg.Cg.r.tb(ar)
  +tc : Nat = Cg.Cg.r.tc(ar)
  +W : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +p0 = K.bool.or_r(Nat.is_ge(dst, nr), K.Has(W, dst), K.bool.or_l(Nat.is_eq(dst, dst), K.Has(SS.Scratch(ar), dst), K.nat.is_eq_refl(dst)))
  +p1 = K.bool.or_r(Nat.is_ge(ta, nr), K.Has(W, ta), K.bool.or_r(Nat.is_eq(dst, ta), K.Has(SS.Scratch(ar), ta),
    K.bool.or_l(Nat.is_eq(ta, ta), K.Has([tb, tc], ta), K.nat.is_eq_refl(ta))))
  +p2 = K.bool.or_r(Nat.is_ge(tb, nr), K.Has(W, tb), K.bool.or_r(Nat.is_eq(dst, tb), K.Has(SS.Scratch(ar), tb),
    K.bool.or_r(Nat.is_eq(ta, tb), K.Has([tb, tc], tb), K.bool.or_l(Nat.is_eq(tb, tb), K.Has([tc], tb), K.nat.is_eq_refl(tb)))))
  +p3 = K.bool.or_r(Nat.is_ge(tc, nr), K.Has(W, tc), K.bool.or_r(Nat.is_eq(dst, tc), K.Has(SS.Scratch(ar), tc),
    K.bool.or_r(Nat.is_eq(ta, tc), K.Has([tb, tc], tc), K.bool.or_r(Nat.is_eq(tb, tc), K.Has([tc], tc),
      K.bool.or_l(Nat.is_eq(tc, tc), K.Has([], tc), K.nat.is_eq_refl(tc))))))
  K.bool.and_i(Nat.is_ge(dst, nr) || K.Has(W, dst), SE.se.subset_below(SS.Scratch(ar), nr, W), p0,
    K.bool.and_i(Nat.is_ge(ta, nr) || K.Has(W, ta), SE.se.subset_below([tb, tc], nr, W), p1,
      K.bool.and_i(Nat.is_ge(tb, nr) || K.Has(W, tb), SE.se.subset_below([tc], nr, W), p2,
        K.bool.and_i(Nat.is_ge(tc, nr) || K.Has(W, tc), True{}, p3, {==}))))

def ep1.fb_trans(+st: Cr.Cir.State, +s0: Cr.Cir.State, +s1: Cr.Cir.State, +nr: Nat, +dst: Nat, +ar: Nat,
  +hfb0: {SS.FrameBelow(st, s0, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hrk: {SS.RegsKeptBelow(Lg.St.regs(s0), Lg.St.regs(s1), nr, Con{dst, SS.Scratch(ar)}, 0n) == True{} : Bool},
  +hsf: {SS.SameFixed(st, s1) == True{} : Bool}) -> {SS.FrameBelow(st, s1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool}:
  +W : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +hk0 = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s0), nr, W, 0n), SS.SameFixed(st, s0), hfb0)
  +hsb = ep1.sb_self(dst, ar, nr)
  K.bool.and_i(SS.RegsKeptBelow(Lg.St.regs(st), Lg.St.regs(s1), nr, W, 0n), SS.SameFixed(st, s1),
    SE.se.regs_kept.trans(Lg.St.regs(st), Lg.St.regs(s0), Lg.St.regs(s1), nr, nr, W, W, W, 0n,
      SE.se.nat_le_refl(nr), hsb, hsb, hk0, hrk), hsf)

# MemOk after one make
def ep1.memok_mk(+x: Hp.Cx, +s0: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>, +A: U32, bd: SS.Bound,
  hroom: SE.BdRoom(x, 1n, L, bd),
  +hst: {Nat.is_le(R.Stat(s1), R.Stat(s0)) == True{} : Bool},
  +hw: {R.Hw(s0, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}) ->
  {SS.MemOk(x, s0, s1, Con{A, L}, bd) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      hst
    case SS.Bound.fin{_, _, +cap}:
      +n : Nat = 1n+List.length(&2, U32, L)
      +hr : {Nat.is_le(n, cap) == True{} : Bool} = hroom
      K.bool.and_i(Nat.is_le(n, cap) && R.Hw(s0, s1, Hp.Cx.fi(x), cap), Nat.is_le(R.Stat(s1), R.Stat(s0)),
        K.bool.and_i(Nat.is_le(n, cap), R.Hw(s0, s1, Hp.Cx.fi(x), cap), hr, SE.se.mk.hw_wk(s0, s1, Hp.Cx.fi(x), n, cap, hw, hr)),
        hst)

def ep1.view.hst(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +g: {Hp.V.tm(U32.to_nat(Lg.St.next(SP.HSt(crg, st))), x, Lg.St.cells(SP.HSt(crg, st)), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      g

# the term of the head root, in the Hp view
def ep1.view(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  +crg = VM.CallerRegs(sp)
  +s1 = SP.HSt(crg, st)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, [], mp, hic,
    VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, st), hh)
  -G : Type = {Hp.V.tm(U32.to_nat(Lg.St.next(s1)), x, Lg.St.cells(s1), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}
  g : G = Ret.rt.sp.p_elim({Hp.V.held.at(x, s1, c, 0n, t) == True{} : Bool},
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c), x, s1, L) == True{} : Bool}, G,
    Ret.rt.sp.h_rts_head_in(x, s1, L, c, t, rs, fs, [], hH), +hheld => _ =>
      Ret.rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s1)), x, Lg.St.cells(s1), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
        {Hp.V.rc(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c, 0n) == True{} : Bool}, G,
        Ret.rt.sp.v_held_at_parts(x, s1, c, t, hheld), +htm => _ => htm))
  ep1.view.hst(x, crg, st, c, t, g)

# the head root is a cell
def ep1.kid(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, 0n, t}, rs}, sp, fs, []) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +r0 : List<&2, Hp.Rt> = Con{Hp.Rt{c, 0n, t}, rs}
  +m = Lg.St.cells(st)
  +c1 = SS.Room(x, meta, nregs, st, L)
  +c2 = Hp.Cnt(m, L, r0)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(r0, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, r0, sp, fs, [])
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +hrts = K.bool.and_r(c1 && c2 && c3, c4, g4)
  +o1 = Hp.V.own(x, st, c) || Hp.V.img(x, m, c)
  +o2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +o3 = SS.V.held.at(x, meta, st, c, 0n, t)
  +h1 = K.bool.and_l(o1 && o2 && o3, SS.Rts(rs, x, meta, st), hrts)
  K.bool.and_r(o1, o2, K.bool.and_l(o1 && o2, o3, h1))

def ep1.reg_regs(s1: Cr.Cir.State, s3: Cr.Cir.State, +r: Nat,
  +he: {Lg.St.regs(s3) == Lg.St.regs(s1) : List<&2, U32>}) -> {Lg.St.reg(s3, r) == Lg.St.reg(s1, r) : U32}:
  match s1 s3:
    case Cr.Cir.State{+r1, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{+r3, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(List<&2, U32>, U32, z => Maybe.default(&2, U32, List.get(&2, U32, z, r), 0), r3, r1, he)

# Section 2: Kept, through the steps of a prim
# --------------------------------------------

# SE.se.kept.trans, with the roots' Rts in place of the whole CgH
def ep1.kept.trans(+x: Hp.Cx, +meta: Mc.Img.Trie, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State,
  +rs: List<&2, Hp.Rt>,
  +hrts: {SS.Rts(rs, x, meta, st1) == True{} : Bool},
  +h12: {SS.Kept(st1, st2, rs) == True{} : Bool},
  +h23: {SS.Kept(st2, st3, rs) == True{} : Bool}) -> {SS.Kept(st1, st3, rs) == True{} : Bool}:
  +hle = SE.se.kept.hle(st1, st2, rs, h12)
  +k1 = SS.KCells(Lg.St.cells(st1))
  +k2 = SS.KCells(Lg.St.cells(st2))
  +k3 = SS.KCells(Lg.St.cells(st3))
  +n1 = Lg.St.next(st1)
  +n2 = Lg.St.next(st2)
  +n3 = Lg.St.next(st3)
  +a12 = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k2), U32.is_le(n1, n2), h12)
  +l12 = K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k2), U32.is_le(n1, n2), h12)
  +a23 = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st2), k2, k3), U32.is_le(n2, n3), h23)
  +l23 = K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st2), k2, k3), U32.is_le(n2, n3), h23)
  +Er = SE.se.rts_cells.kept(rs, x, meta, st1, st2, hle, a12, hrts)
  +a23b : {Hp.Agree(Hp.Rts.cells(rs, st1), k2, k3) == True{} : Bool} =
    (%Er : {Hp.Agree(_, k2, k3) == True{} : Bool}; a23)
  K.bool.and_i(Hp.Agree(Hp.Rts.cells(rs, st1), k1, k3), U32.is_le(n1, n3),
    Hp.agree.trans(Hp.Rts.cells(rs, st1), k1, k2, k3, a12, a23b), LgP.lg.u32.le_trans(n1, n2, n3, l12, l23))

def ep1.rts_tail(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +h: {SS.Rts(Con{Hp.Rt{c, d, t}, rs}, x, meta, st) == True{} : Bool}) -> {SS.Rts(rs, x, meta, st) == True{} : Bool}:
  K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && SS.V.held.at(x, meta, st, c, d, t),
    SS.Rts(rs, x, meta, st), h)

# Section 3: the end of a prim's success path
# -------------------------------------------

# NonTailPost, code 0
def ep1.ntp(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +s2: Cr.Cir.State, +L2: List<&2, U32>, +t: Bk.Term,
  +hcg: {SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hsf: {SS.SameFixed(st, s2) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool},
  +hfb: {SS.FrameBelow(st, s2, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +ecode: {U32.to_nat(Lg.St.reg(s2, ar)) == 0n : Nat},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s2, L2, bd) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), target, t, bd),
  +hk: {SS.Kept(st, s2, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool}) ->
  SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +ws : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +g1 = SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, t}, RR}, sp, fs, [])
  +gf = SS.FrameBelow(st, s2, nr, ws)
  +gv = El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +gm = SS.MemOk(x, st, s2, L2, bd)
  post0 : SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, s2) =
    (L2, (t, (K.bool.and_i(g1 && gf && gv, gm, K.bool.and_i(g1 && gf, gv, K.bool.and_i(g1, gf, hcg, hfb), hvt), hm), (hs, hk))))
  (K.bool.and_i(SS.SameFixed(st, s2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)), hsf, hag),
    (%Equal.sym(Nat, U32.to_nat(Lg.St.reg(s2, ar)), 0n, ecode) :
      SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, target, bd, s2); post0))

# after the dec of the arg's root
def ep1.fin.post2(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s1: Cr.Cir.State, +L1: List<&2, U32>, +c0: U32, +v0: Bk.Term, +T: Bk.Term,
  +hcg: {SS.CgH(x, meta, nregs, s1, L1, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T},
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}}, sp, fs, []) == True{} : Bool},
  +hfb: {SS.FrameBelow(st, s1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s1, ar)) == True{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hsT: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  +hk: {SS.Kept(st, s1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +s2: Cr.Cir.State, +L2: List<&2, U32>,
  +hdb: {SE.DecB(x, meta, nregs, s1, L1, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T},
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, s2, L2) == True{} : Bool},
  +hregs: {Lg.St.regs(s2) == Lg.St.regs(s1) : List<&2, U32>},
  hacc2: SE.se.DecAcc(x, meta, st, s2, L2, bd)) ->
  SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2):
  (+hfa, +hm) = hacc2
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +rd : Hp.Rt = Hp.Rt{Lg.St.reg(s1, dst), 0n, T}
  +hsf = K.bool.and_l(SS.SameFixed(st, s2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)), hfa)
  +hag = K.bool.and_r(SS.SameFixed(st, s2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)), hfa)
  +hcg2 = SE.se.decb.cgh(x, meta, nregs, s1, s2, L1, L2, Con{rd, RR}, sp, fs, hdb)
  +er = ep1.reg_regs(s1, s2, dst, hregs)
  +hcg3 : {SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{Lg.St.reg(s2, dst), 0n, T}, RR}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, dst), Lg.St.reg(s1, dst), er) :
      {SS.CgH(x, meta, nregs, s2, L2, Con{Hp.Rt{_, 0n, T}, RR}, sp, fs, []) == True{} : Bool}; hcg2)
  +hfb2 = ep1.fb_regs(st, s1, s2, nr, Con{dst, SS.Scratch(ar)}, hfb, hregs, hsf)
  +ez = ep1.reg_regs(s1, s2, ar, hregs)
  +hz2 : {U32.is_zero(Lg.St.reg(s2, ar)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s2, ar), Lg.St.reg(s1, ar), ez) : {U32.is_zero(_) == True{} : Bool}; hz)
  +ecode = SE.se.u32_to_nat_zero(Lg.St.reg(s2, ar), hz2)
  +hkd = EP2.ep2.kept.dec(x, meta, nregs, s1, s2, L1, L2, Hp.Rt{c0, 0n, v0}, Con{rd, RR}, sp, fs, hcg, hdb)
  +hk2 = ep1.kept.trans(x, meta, st, s1, s2, RR, hrts, hk, SE.se.kept.tail(s1, s2, rd, RR, hkd))
  ep1.ntp(x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2, L2, T,
    hcg3, hsf, hag, hfb2, ecode, hvT, hm, hsT, hk2)


def ep1.fin.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s1: Cr.Cir.State, +L1: List<&2, U32>, +c0: U32, +v0: Bk.Term, +T: Bk.Term,
  +hcg: {SS.CgH(x, meta, nregs, s1, L1, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T},
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}}, sp, fs, []) == True{} : Bool},
  hacc: SE.se.DecAcc(x, meta, st, s1, L1, bd),
  +hfb: {SS.FrameBelow(st, s1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s1, ar)) == True{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hsT: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  +hk: {SS.Kept(st, s1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +s2: Cr.Cir.State,
  q1: SE.se.DecPost(x, meta, nregs, s1, L1, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T},
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, s2)) ->
  SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s2):
  (+L2, (+hdb, +hregs)) = q1
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  ep1.fin.post2(x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd,
    s1, L1, c0, v0, T, hcg, hfb, hz, hvT, hsT, hk, hrts, s2, L2, hdb, hregs,
    SE.se.dec_acc.step(x, meta, nregs, st, s1, s2, L1, L2, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T}, RR}, sp, fs, bd, hacc, hdb))

# the dec of the arg's root, then the post
def ep1.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s1: Cr.Cir.State, +L1: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +T: Bk.Term,
  +hcg: {SS.CgH(x, meta, nregs, s1, L1, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T},
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(s1, r0) == Some{c0} : Maybe<&2, U32>},
  hacc: SE.se.DecAcc(x, meta, st, s1, L1, bd),
  +hfb: {SS.FrameBelow(st, s1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s1, ar)) == True{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hsT: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  +hk: {SS.Kept(st, s1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  hdec: SE.DecSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(s1)),
  +hic1: {Hp.ImgOK.cg(x, Lg.St.cells(s1)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.dec(r0), s1,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  SE.se.dec.exec(x, meta, extra, nregs, s1, L1, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T}, RR}, sp, fs, r0, c0, 0n, v0, bd,
    hcg, hr0, mp, rm1, hic1, hdec,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    +s2 => q1 => ep1.fin.post(x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd,
      s1, L1, c0, v0, T, hcg, hacc, hfb, hz, hvT, hsT, hk, hrts, s2, q1))

# the dec of the arg's root, as the tail of an M.do
def ep1.tail(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s1: Cr.Cir.State, +L1: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +T: Bk.Term,
  +hcg: {SS.CgH(x, meta, nregs, s1, L1, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(s1, r0) == Some{c0} : Maybe<&2, U32>},
  hacc: SE.se.DecAcc(x, meta, st, s1, L1, bd),
  +hfb: {SS.FrameBelow(st, s1, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(s1, ar)) == True{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hsT: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  +hk: {SS.Kept(st, s1, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  hdec: SE.DecSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(s1)),
  +hic1: {Hp.ImgOK.cg(x, Lg.St.cells(s1)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.dec(r0), Mc.M.do([]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.dec(r0), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      s2 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([]), s2, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
      +s2 => q => SE.se.exec.nop(x, bd, R.Funcs(extra), s2, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), q),
      ep1.fin(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s1, L1, r0, c0, v0, T, hcg, hr0, hacc, hfb, hz, hvT, hsT, hk, hrts, hdec, mp, rm1, hic1)))

# after the make of the new node
def ep1.mk.after(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s0: Cr.Cir.State, +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +T: Bk.Term,
  +hv: U32, +av: U32, +bv: U32,
  +hh0: {SS.CgH(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(s0, r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, s0, L, bd),
  +hfb0: {SS.FrameBelow(st, s0, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, s0, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hsT: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  hroom1: SE.BdRoom(x, 1n, L, bd), hdec: SE.DecSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(s0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(s0)) == True{} : Bool},
  +s1: Cr.Cir.State,
  +mk1: {SE.MakeB(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, dst, hv, av, bv, T, R.Alloc.cell(s0), s1) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  (+hfa0, +hm0) = hacc0
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +A = R.Alloc.cell(s0)
  +rs1 : List<&2, Hp.Rt> = Con{Hp.Rt{c0, 0n, v0}, RR}
  +c1 = SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{A, 0n, T}, rs1}, sp, fs, [])
  +c2 = SS.SameFixed(s0, s1)
  +c3 = I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(s1))
  +c4 = Lg.St.kept(s0, s1, [dst])
  +c5 = U32.is_eq(Lg.St.reg(s1, dst), A)
  +c6 = Nat.is_le(R.Stat(s1), R.Stat(s0))
  +c7 = R.Hw(s0, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +ck8 = SS.Kept(s0, s1, rs1)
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
  +hsw = SE.se.cgh_rts_swap(x, meta, nregs, s1, Con{A, L}, [], Hp.Rt{A, 0n, T}, Hp.Rt{c0, 0n, v0}, RR, sp, fs, [], hcg1)
  +erd = SE.se.u32_eq_ok(Lg.St.reg(s1, dst), A, hrd)
  +hcg : {SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T}, RR}}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, dst), A, erd) :
      {SS.CgH(x, meta, nregs, s1, Con{A, L}, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{_, 0n, T}, RR}}, sp, fs, []) == True{} : Bool}; hsw)
  +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r0), Lg.Reg(s0, r0), Some{c0}, ep1.reg_kept(s0, s1, dst, r0, hk1, hdr), hr0)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)), hfa0)
  +hag0 = K.bool.and_r(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)), hfa0)
  +hsf = SE.se.same_fixed.trans(st, s0, s1, hsf0, hsf1)
  +hag = SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s0), Lg.St.cells(s1), hag0, hag1)
  +hm1 = SE.se.op.mem_ok_trans(x, st, s0, s1, L, Con{A, L}, bd, hm0, ep1.memok_mk(x, s0, s1, L, A, bd, hroom1, hst1, hw1))
  hacc1 : SE.se.DecAcc(x, meta, st, s1, Con{A, L}, bd) =
    (K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), hsf, hag), hm1)
  +hkr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s0), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(s0), Lg.St.next(s1)), hk1)
  +hrk = SE.se.mk.rkb(Lg.St.regs(s0), Lg.St.regs(s1), nr, dst, SS.Scratch(ar), 0n, hkr)
  +hfb1 = ep1.fb_trans(st, s0, s1, nr, dst, ar, hfb0, hrk, hsf)
  +ez = SE.se.mk.kept_reg(s0, s1, dst, ar, hk1, hne)
  +hz1 : {U32.is_zero(Lg.St.reg(s1, ar)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, ar), Lg.St.reg(s0, ar), ez) : {U32.is_zero(_) == True{} : Bool}; hz0)
  +mkv : {VMK.vmk.MakeB(x, meta, nregs, s0, L, rs1, sp, fs, dst, T, A, s1) == True{} : Bool} = mk1
  +hkm = EP2.ep2.kept.make(x, meta, nregs, s0, s1, L, rs1, sp, fs, dst, T, hh0, mkv)
  +hkk = ep1.kept.trans(x, meta, st, s0, s1, RR, hrts, hk0, SE.se.kept.tail(s0, s1, Hp.Rt{c0, 0n, v0}, RR, hkm))
  +hsa01 = K.bool.and_i(SS.SameFixed(s0, s1), I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(s1)), hsf1, hag1)
  ep1.tail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s1, Con{A, L}, r0, c0, v0, T, hcg, hr1, hacc1, hfb1, hz1, hvT, hsT, hkk, hrts, hdec, mp,
    SE.se.g.rm(x, meta, s0, s1, rm0, hsa01), SE.se.g.ic(x, meta, s0, s1, rm0, hic0, hsa01))

# a make of the new node into dst; then (the continuation) the dec of the arg's root
def ep1.mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s0: Cr.Cir.State, +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +T: Bk.Term,
  +eh: Cr.Cir.Expr, +ea: Cr.Cir.Expr, +eb: Cr.Cir.Expr, +hv: U32, +av: U32, +bv: U32,
  +hh0: {SS.CgH(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(s0, r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, s0, L, bd),
  +hfb0: {SS.FrameBelow(st, s0, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, s0, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(s0)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(s0)) == True{} : Bool},
  +he_h: {Cr.Cir.eval.in(True{}, eh, s0) == Some{hv} : Maybe<&2, U32>},
  +he_a: {Cr.Cir.eval.in(True{}, ea, s0) == Some{av} : Maybe<&2, U32>},
  +he_b: {Cr.Cir.eval.in(True{}, eb, s0) == Some{bv} : Maybe<&2, U32>},
  +htr: {U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool},
  +htf: {U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool},
  +hnode: {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s0), R.Alloc.cell(s0), Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(s0)) &&
    R.Node.ok(x, R.Make.st(s0, 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(s0), [], T) == True{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hsT: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra), hdec: SE.DecSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(s0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(s0)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, eh, ea, eb), s0,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +rs1 : List<&2, Hp.Rt> = Con{Hp.Rt{c0, 0n, v0}, RR}
  +A = R.Alloc.cell(s0)
  +F = R.Funcs(extra)
  +MK = Mc.M.make(dst, eh, ea, eb)
  SE.se.mk.room2_k(x, 1n, L, bd, hroom1,
    SS.Exec(x, bd, F, MK, s0, s1 => SS.Exec(x, bd, F, Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))), hra => hrb =>
    td = hmk(x, meta, nregs, s0, L, rs1, [], sp, fs, dst, eh, ea, eb, hv, av, bv, T, mp, rm0, hic0, hdst, hnregs, hh0,
      he_h, he_a, he_b, htr, htf, hnode)
    ex1 = SE.se.exec.of_tot(x, bd, F, MK, s0, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
      s1 => SE.MakePost(x, meta, nregs, s0, L, rs1, sp, fs, dst, hv, av, bv, T, A, s1),
      SE.se.mk.bdle(x, L, bd, hra), td)
      SE.se.exec.wk(x, bd, F, MK, s0,
        s1 => SE.MakePost(x, meta, nregs, s0, L, rs1, sp, fs, dst, hv, av, bv, T, A, s1),
        s1 => SS.Exec(x, bd, F, Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
        +s1 => mk0 => SE.se.mk.tt_k(SE.MakeB(x, meta, nregs, s0, L, rs1, sp, fs, dst, hv, av, bv, T, A, s1), mk0,
          SS.Exec(x, bd, F, Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), +mk1 => +_ =>
          ep1.mk.after(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s0, L, r0, c0, v0, T, hv, av, bv, hh0, hr0, hacc0, hfb0, hz0, hk0, hrts,
            hne, hdr, hvT, hsT, hrb, hdec, mp, rm0, hic0, s1, mk1)),
        ex1))

def ep1.reg_set_u(st: Cr.Cir.State, +i: Nat, +v: U32, +j: Nat, +hne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, i, v), j) == Lg.St.reg(st, j) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(Lg.St.set(st, i, v), j), Lg.Reg(st, j),
    ep1.reg_set(st, i, v, j, hne))

# a set of dst to a static root; then (the continuation) the dec of the arg's root
def ep1.st(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s0: Cr.Cir.State, +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +T: Bk.Term,
  +e: Cr.Cir.Expr, +cv: U32,
  +hh0: {SS.CgH(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(s0, r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, s0, L, bd),
  +hfb0: {SS.FrameBelow(st, s0, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, s0, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(s0)) == True{} : Bool},
  +he: {Cr.Cir.eval.in(True{}, e, s0) == Some{cv} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(s0), cv) && SS.V.held.at(x, meta, s0, cv, 0n, T) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s0)), Lg.St.cells(s0), cv), x, s0, L) == True{} : Bool},
  +hvT: {El.Eval.vals(Hp.Cx.ds(x), T, False{}) == True{} : Bool},
  hsT: SS.Steps0B(Hp.Cx.ds(x), target, T, bd),
  hdec: SE.DecSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(s0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(s0)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.set{dst, e}, s0,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))):
  (+hfa0, +hm0) = hacc0
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +s1 = Lg.St.set(s0, dst, cv)
  +W : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +cg0 = SE.se.cgh_static_root(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, RR}, sp, fs, [], cv, 0n, T, hh0, himg)
  +sw0 = SE.se.cgh_rts_swap(x, meta, nregs, s0, L, [], Hp.Rt{cv, 0n, T}, Hp.Rt{c0, 0n, v0}, RR, sp, fs, [], cg0)
  +hsw = SE.se.tr.cgh_set(x, meta, nregs, s0, dst, cv, L, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{cv, 0n, T}, RR}}, sp, fs, [], sw0)
  +erd = SE.se.tr.st_set_reg_hit(s0, dst, cv, hdst)
  +hcg : {SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, dst), 0n, T}, RR}}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, dst), cv, erd) :
      {SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{c0, 0n, v0}, Con{Hp.Rt{_, 0n, T}, RR}}, sp, fs, []) == True{} : Bool}; hsw)
  +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r0), Lg.Reg(s0, r0), Some{c0}, ep1.reg_set(s0, dst, cv, r0, hdr), hr0)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)), hfa0)
  +hag0 = K.bool.and_r(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)), hfa0)
  +hsf = SE.se.tr.same_fixed_set_r(st, s0, dst, cv, hsf0)
  +hag = SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), s0, dst, cv, hag0)
  hacc1 : SE.se.DecAcc(x, meta, st, s1, L, bd) =
    (K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)), hsf, hag),
      SE.se.tr.memok_set_r(x, st, s0, dst, cv, L, bd, hm0))
  +hhas : {K.Has(W, dst) == True{} : Bool} = K.bool.or_l(Nat.is_eq(dst, dst), K.Has(SS.Scratch(ar), dst), K.nat.is_eq_refl(dst))
  +hfs = SE.se.frame_below.set(s0, dst, cv, nr, W, hhas)
  +hrk = K.bool.and_l(SS.RegsKeptBelow(Lg.St.regs(s0), Lg.St.regs(s1), nr, W, 0n), SS.SameFixed(s0, s1), hfs)
  +hfb1 = ep1.fb_trans(st, s0, s1, nr, dst, ar, hfb0, hrk, hsf)
  +ez = ep1.reg_set_u(s0, dst, cv, ar, hne)
  +hz1 : {U32.is_zero(Lg.St.reg(s1, ar)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s1, ar), Lg.St.reg(s0, ar), ez) : {U32.is_zero(_) == True{} : Bool}; hz0)
  +hkk = ep1.kept.trans(x, meta, st, s0, s1, RR, hrts, hk0, SE.se.kept.set(s0, dst, cv, RR))
  +hsa01 = K.bool.and_i(SS.SameFixed(s0, s1), I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(s1)),
    SE.se.tr.same_fixed_set_r(s0, s0, dst, cv, SE.se.same_fixed.refl(s0)),
    SE.se.tr.img_agree_set_r(x, Lg.St.cells(s0), s0, dst, cv, SE.se.op.img_agree_refl(x, Lg.St.cells(s0))))
  SE.se.exec.set(x, bd, R.Funcs(extra), dst, e, s0, cv,
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), he, hdst,
    ep1.tail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s1, L, r0, c0, v0, T, hcg, hr1, hacc1, hfb1, hz1, hvT, hsT, hkk, hrts, hdec, mp,
      SE.se.g.rm(x, meta, s0, s1, rm0, hsa01), SE.se.g.ic(x, meta, s0, s1, rm0, hic0, hsa01)))

# Section 4: new nodes
# --------------------

def ep1.node_u32(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(s)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, s, L, rs, sp, fs, []) == True{} : Bool}, +k: U32) ->
  {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}), R.Alloc.cell(s), [], Hp.V.u32(k)) == True{} : Bool}:
  +crg = VM.CallerRegs(sp)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, s, L, rs, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, s), hh)
  +hroomH = Ret.rt.h.room(x, SP.HSt(crg, s), L, rs, fs, [], hH)
  OP2.ops2.mk_hst_cell(x, crg, s, Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}, [], Hp.V.u32(k),
    Ret.rt.tp.mk_node_u32(x, SP.HSt(crg, s), L, k, hroomH))

def ep1.node_nat(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +mp: VM.MetaPrimOk(x, meta),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(s)) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, s, L, rs, sp, fs, []) == True{} : Bool}, +k: U32) ->
  {Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, 0n, Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}), R.Alloc.cell(s), [], Hp.V.nat(U32.to_nat(k))) == True{} : Bool}:
  +crg = VM.CallerRegs(sp)
  +hH = VD.vmd.cgh.fwd(x, meta, nregs, crg, s, L, rs, sp, fs, [], mp, hic, VM.vm.caller_regs_len(sp), VMK.vmk.hst_reg_sp(sp, s), hh)
  +hroomH = Ret.rt.h.room(x, SP.HSt(crg, s), L, rs, fs, [], hH)
  OP2.ops2.mk_hst_cell(x, crg, s, Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}, [], Hp.V.nat(U32.to_nat(k)),
    OP2.ops2.mk_node_nat(x, SP.HSt(crg, s), L, k, hroomH))

# Section 5: the u32 wrapper (pids 1-5, 7, 8)
# -------------------------------------------

def ep1.ne4(a: Nat) -> {Nat.is_eq(4n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ep1.ne4(p)

# the arg is a u32 cell: ta := its field 2, then the body, then the dec
def ep1.u32w.then(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +bail: Cr.Cir.Stmt, +body: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hb: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c0), Mc.T.u32()) == True{} : Bool},
  hdec: SE.DecSS(extra),
  kbody: @+w:U32 -> @+ea:{v0 == Pr.T.u32(w) : Bk.Term} ->
    @+hh0:{SS.CgH(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool} ->
    @+hr0:{Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), r0) == Some{c0} : Maybe<&2, U32>} ->
    @hacc0:SE.se.DecAcc(x, meta, st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, bd) ->
    @+hfb0:{SS.FrameBelow(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool} ->
    @+hz0:{U32.is_zero(Lg.St.reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), ar)) == True{} : Bool} ->
    @+hk0:{SS.Kept(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool} ->
    @+hrta:{Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cg.Cg.r.ta(ar)) == Some{w} : Maybe<&2, U32>} ->
    @+hdst0:{Nat.is_lt(dst, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @+hnregs0:{Nat.is_le(nregs, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @+rm0:VM.RefMetaOk(x, meta, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) ->
    @+hic0:{Hp.ImgOK.cg(x, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @hdec:SE.DecSS(extra) ->
    SS.Exec(x, bd, R.Funcs(extra), body, Lg.St.set(st, Cg.Cg.r.ta(ar), w), s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), body, Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +m = Lg.St.cells(st)
  +ta = Cg.Cg.r.ta(ar)
  +W : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +F = R.Funcs(extra)
  +etu = SE.se.u32_eq_ok(Hp.Tg(m, c0), Mc.T.u32(), hb)
  +w = Hp.Fd(2n, m, c0)
  +ev = Hp.view.u32(U32.to_nat(Lg.St.next(st)), x, m, c0, 0n, v0, htm, etu)
  +ea = Equal.trans(Bk.Term, v0, Hp.V.u32(w), Pr.T.u32(w), ev, IPr.ip.v_u32_eq(w))
  +s0 = Lg.St.set(st, ta, w)
  +hh0 = SE.se.tr.cgh_set(x, meta, nregs, st, ta, w, L, Con{Hp.Rt{c0, 0n, v0}, RR}, sp, fs, [], hh)
  +hr0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, r0), Lg.Reg(st, r0), Some{c0}, ep1.reg_set(st, ta, w, r0, htr), ern)
  +hhas : {K.Has(W, ta) == True{} : Bool} = K.bool.or_r(Nat.is_eq(dst, ta), K.Has(SS.Scratch(ar), ta),
    K.bool.or_l(Nat.is_eq(ta, ta), K.Has([Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar)], ta), K.nat.is_eq_refl(ta)))
  +hfb0 = SE.se.frame_below.set(st, ta, w, nr, W, hhas)
  +ez = ep1.reg_set_u(st, ta, w, ar, ep1.ne4(ar))
  +hz0 : {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s0, ar), Lg.St.reg(st, ar), ez) : {U32.is_zero(_) == True{} : Bool}; hz)
  +ens = SE.se.rv.st_set_nregs(st, ta, w)
  +hta0 : {Nat.is_lt(ta, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_lt(ta, _) == True{} : Bool}; hta)
  +hdst0 : {Nat.is_lt(dst, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_lt(dst, _) == True{} : Bool}; hdst)
  +hnregs0 : {Nat.is_le(nregs, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_le(nregs, _) == True{} : Bool}; hnregs)
  +hrta = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, ta), Some{Lg.St.reg(s0, ta)}, Some{w}, Lg.reg.some(s0, ta, hta0),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(s0, ta), w, SE.se.tr.st_set_reg_hit(st, ta, w, hta)))
  +hsa = K.bool.and_i(SS.SameFixed(st, s0), I.ImgOK.agree(x, m, Lg.St.cells(s0)),
    SE.se.tr.same_fixed_set_r(st, st, ta, w, SE.se.same_fixed.refl(st)),
    SE.se.tr.img_agree_set_r(x, m, st, ta, w, SE.se.op.img_agree_refl(x, m)))
  +ef2 = OP2.ops2.ev_fk(st, r0, c0, 2n, ern, hi)
  SE.se.exec.seq(x, bd, F, Mc.M.set(ta, Mc.M.f(2n, Mc.M.g(r0))), Mc.M.do([body, Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    SE.se.exec.set(x, bd, F, ta, Mc.M.f(2n, Mc.M.g(r0)), st, w,
      s => SS.Exec(x, bd, F, Mc.M.do([body, Mc.M.dec(r0)]), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), ef2, hta,
      SE.se.exec.seq(x, bd, F, body, Mc.M.do([Mc.M.dec(r0)]), s0, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
        kbody(w, ea, hh0, hr0, SE.se.dec_acc.set(x, meta, st, ta, w, L, bd, hmem), hfb0, hz0, SE.se.kept.set(st, ta, w, RR),
          hrta, hdst0, hnregs0, SE.se.g.rm(x, meta, st, s0, rm, hsa), SE.se.g.ic(x, meta, st, s0, rm, hic, hsa), hdec))))

# Cg.emit_prim1.u32's statement
def ep1.u32w(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +bail: Cr.Cir.Stmt, +body: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
  kbody: @+w:U32 -> @+ea:{v0 == Pr.T.u32(w) : Bk.Term} ->
    @+hh0:{SS.CgH(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool} ->
    @+hr0:{Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), r0) == Some{c0} : Maybe<&2, U32>} ->
    @hacc0:SE.se.DecAcc(x, meta, st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, bd) ->
    @+hfb0:{SS.FrameBelow(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool} ->
    @+hz0:{U32.is_zero(Lg.St.reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), ar)) == True{} : Bool} ->
    @+hk0:{SS.Kept(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool} ->
    @+hrta:{Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cg.Cg.r.ta(ar)) == Some{w} : Maybe<&2, U32>} ->
    @+hdst0:{Nat.is_lt(dst, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @+hnregs0:{Nat.is_le(nregs, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @+rm0:VM.RefMetaOk(x, meta, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) ->
    @+hic0:{Hp.ImgOK.cg(x, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @hdec:SE.DecSS(extra) ->
    SS.Exec(x, bd, R.Funcs(extra), body, Lg.St.set(st, Cg.Cg.r.ta(ar), w), s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), body, Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +m = Lg.St.cells(st)
  +F = R.Funcs(extra)
  +b = U32.is_eq(Hp.Tg(m, c0), Mc.T.u32())
  +ef0 = OP2.ops2.ev_fk(st, r0, c0, 0n, ern, hi)
  +etg = OP2.ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r0)), Mc.M.c(63), Hp.Fd(0n, m, c0), 63, ef0, {==})
  +eeq = OP2.ops2.ev_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32()), Hp.Tg(m, c0), Mc.T.u32(), etg, {==})
  SE.se.exec.if(x, bd, F, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), body, Mc.M.dec(r0)]), bail, st, Bool.to_u32(b), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), eeq,
    OP2.ops2.sc.pick4(b, x, bd, F, Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), body, Mc.M.dec(r0)]), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      SE.DecSS(extra), SE.DecSS(extra) -> SS.Exec(x, bd, F, bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), Unit, Unit, hdec, kb, Unit{}, Unit{},
      +hb => d => _ => _ => _ => ep1.u32w.then(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, body, hh, ern, hi, htm, hmem, hz, hta, htr, hdst,
        hnregs, rm, hic, hb, d, kbody),
      _ => d => k => _ => _ => k(d)))

# Section 6: u32 results
# ----------------------

# the call's steps, from the prim's steps on v0's value a
def ep1.steps(+ds: List<&2, Bk.Def>, +target: Bk.Term, +hk: List<&2, Word(8n)>, +v0: Bk.Term, +a: Bk.Term, +T: Bk.Term,
  +bd: SS.Bound,
  hst: Or(SS.Steps0B(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(ds, target) & SS.Eval.stuck(ds, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(ds, target, bd),
  +ea: {v0 == a : Bk.Term},
  hs: Pr.Steps(ds, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, a}, T),
  +hvT: {El.Eval.vals(ds, T, False{}) == True{} : Bool}) -> SS.Steps0B(ds, target, T, bd):
  hs2 : Pr.Steps(ds, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, v0}, T) =
    (%Equal.sym(Bk.Term, v0, a, ea) : Pr.Steps(ds, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, _}, T); hs)
  ep1.sem(ds, target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), T, bd, hst, tb, hs2, hvT)

# a u32 node of value k into dst, then the dec (pids 1-4)
def ep1.u32mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +E: Cr.Cir.Expr, +k: U32,
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  +w: U32, +ea: {v0 == Pr.T.u32(w) : Bk.Term},
  +heE: {Cr.Cir.eval.in(True{}, E, Lg.St.set(st, Cg.Cg.r.ta(ar), w)) == Some{k} : Maybe<&2, U32>},
  hs: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, Hp.V.u32(k)),
  +hh0: {SS.CgH(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, bd),
  +hfb0: {SS.FrameBelow(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hdst0: {Nat.is_lt(dst, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool},
  +hnregs0: {Nat.is_le(nregs, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool},
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool},
  hdec: SE.DecSS(extra)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), E, Mc.M.c(0)), Lg.St.set(st, Cg.Cg.r.ta(ar), w),
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +s0 = Lg.St.set(st, Cg.Cg.r.ta(ar), w)
  +T = Hp.V.u32(k)
  +hvT = IP.st.vu32.vals(Hp.Cx.ds(x), k)
  ep1.mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s0, L, r0, c0, v0, T, Mc.M.c(Mc.M.h.u32()), E, Mc.M.c(0), Mc.M.h.u32(), k, 0,
    hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, hnregs0, {==}, heE, {==}, {==}, {==},
    ep1.node_u32(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, RR}, sp, fs, mp, hic0, hh0, k),
    hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.u32(w), T, bd, hst, tb, ea, hs, hvT),
    hroom1, hmk, hdec, mp, rm0, hic0)

# Section 7: pids 1-4 (a u32 node)
# --------------------------------

def ep1.p1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.u32_inc(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep1.u32w(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec, kb,
    +w => +ea => +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.u32mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, Mc.M.add(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), U32.add(w, 1), hst, tb, hrts, hne, hdr, hroom1, hmk, mp, w, ea,
        OP2.ops2.ev_op(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cr.Cir.Op.add{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1), w, 1, hrta, {==}),
        (%Equal.trans(Bk.Term, Pr.T.u32(U32.inc(w)), Pr.T.u32(U32.add(w, 1)), Hp.V.u32(U32.add(w, 1)), Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), U32.inc(w), U32.add(w, 1), Equal.sym(U32, U32.add(w, 1), U32.inc(w), IPr.ip.u32_add1_inc(w))), Equal.sym(Bk.Term, Hp.V.u32(U32.add(w, 1)), Pr.T.u32(U32.add(w, 1)), IPr.ip.v_u32_eq(U32.add(w, 1)))) : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, _); Pr.eval.u32_inc(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, w, {==}, okp)),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hdst0, hnregs0, rm0, hic0, d))

def ep1.p2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.u32_shl(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep1.u32w(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec, kb,
    +w => +ea => +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.u32mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, Mc.M.shl(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), U32.shl(w), hst, tb, hrts, hne, hdr, hroom1, hmk, mp, w, ea,
        OP2.ops2.ev_op(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cr.Cir.Op.shl{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1), w, 1, hrta, {==}),
        (%Equal.sym(Bk.Term, Hp.V.u32(U32.shl(w)), Pr.T.u32(U32.shl(w)), IPr.ip.v_u32_eq(U32.shl(w))) : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, _); Pr.eval.u32_shl(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, w, {==}, okp)),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hdst0, hnregs0, rm0, hic0, d))

def ep1.p3(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.u32_shr(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep1.u32w(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec, kb,
    +w => +ea => +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.u32mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, Mc.M.shr(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), U32.shr(w), hst, tb, hrts, hne, hdr, hroom1, hmk, mp, w, ea,
        OP2.ops2.ev_op(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cr.Cir.Op.shr_u{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1), w, 1, hrta, {==}),
        (%Equal.sym(Bk.Term, Hp.V.u32(U32.shr(w)), Pr.T.u32(U32.shr(w)), IPr.ip.v_u32_eq(U32.shr(w))) : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, _); Pr.eval.u32_shr(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, w, {==}, okp)),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hdst0, hnregs0, rm0, hic0, d))

def ep1.p4(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.u32_not(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(0)), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep1.u32w(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(0)), hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec, kb,
    +w => +ea => +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.u32mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(Cg.Cg.r.ta(ar))), U32.sub(4294967295, w), hst, tb, hrts, hne, hdr, hroom1, hmk, mp, w, ea,
        OP2.ops2.ev_op(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cr.Cir.Op.sub{}, Mc.M.c(4294967295), Mc.M.g(Cg.Cg.r.ta(ar)), 4294967295, w, {==}, hrta),
        (%Equal.trans(Bk.Term, Pr.T.u32(U32.not(w)), Pr.T.u32(U32.sub(4294967295, w)), Hp.V.u32(U32.sub(4294967295, w)), Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), U32.not(w), U32.sub(4294967295, w), Equal.sym(U32, U32.sub(4294967295, w), U32.not(w), IPr.ip.u32_not_sub(w))), Equal.sym(Bk.Term, Hp.V.u32(U32.sub(4294967295, w)), Pr.T.u32(U32.sub(4294967295, w)), IPr.ip.v_u32_eq(U32.sub(4294967295, w)))) : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, _); Pr.eval.u32_not(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, w, {==}, okp)),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hdst0, hnregs0, rm0, hic0, d))

# Section 8: static roots, and pids 5-11
# --------------------------------------

def ep1.cgh_fix(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) -> {SS.Fix(x, meta, nregs, st) == True{} : Bool}:
  +Q1 = SS.Room(x, meta, nregs, st, L)
  +Q2 = Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && SS.Rts(rs, x, meta, st) && SS.Frs(fs, x, meta, st, sp) &&
    SS.Chs([], x, meta, st) && SS.Cov(x, st, L, rs, sp, fs, [])
  +c2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(rs, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, rs, sp, fs, [])
  +g6 = K.bool.and_l(Q1 && c2 && c3 && c4 && c5 && c6, c7, h)
  +g5 = K.bool.and_l(Q1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(Q1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(Q1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(Q1 && c2, c3, g3)
  +hr = K.bool.and_l(Q1, c2, g2)
  K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), hr)

# a static image root c of term v, at every state with a CgH (sem_expr_ops3 gives it)
def ep1.ImgRoot(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term) -> Type:
  @+s:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> ->
    @+hh:{SS.CgH(x, meta, nregs, s, L, rs, sp, fs, []) == True{} : Bool} ->
    {Hp.V.img(x, Lg.St.cells(s), c) && SS.V.held.at(x, meta, s, c, 0n, v) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}

# the byte cache's roots (sem_expr_ops3's ops3.cache_root)
def ep1.CacheRoot(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat) -> Type:
  @+s:Cr.Cir.State -> @+L:List<&2, U32> -> @+v:U32 ->
    @+hfix:{SS.Fix(x, meta, nregs, s) == True{} : Bool} -> @+hok:{Hp.V.word.ok(8, v) == True{} : Bool} ->
    {Hp.V.img(x, Lg.St.cells(s), U32.add(Mc.I.cache(), v)) && SS.V.held.at(x, meta, s, U32.add(Mc.I.cache(), v), 0n, Hp.V.word(8n, v)) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), U32.add(Mc.I.cache(), v)), x, s, L) == True{} : Bool}

# pid 5 (u32_is_zero), after the split on w == 0
def ep1.p5.k(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +w: U32,
  +hb: {U32.is_eq(w, 0) == b : Bool},
  +ea: {v0 == Pr.T.u32(w) : Bk.Term},
  +he: {Cr.Cir.eval.in(True{}, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Lg.St.set(st, Cg.Cg.r.ta(ar), w)) == Some{Bool.pick(U32, U32.is_eq(w, 0), Mc.I.true(), Mc.I.false())} : Maybe<&2, U32>},
  hs: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, Pg.Program.bit(U32.is_eq(w, 0))),
  +hh0: {SS.CgH(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, bd),
  +hfb0: {SS.FrameBelow(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrta: {Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cg.Cg.r.ta(ar)) == Some{w} : Maybe<&2, U32>},
  +hdst0: {Nat.is_lt(dst, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool},
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  hdec: SE.DecSS(extra),
  imgT: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.true(), Pg.Program.bit(True{})),
  imgF: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.false(), Pg.Program.bit(False{}))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), Lg.St.set(st, Cg.Cg.r.ta(ar), w),
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))):
  match b:
    case True{}:
      +he2 : {Cr.Cir.eval.in(True{}, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Lg.St.set(st, Cg.Cg.r.ta(ar), w)) == Some{Mc.I.true()} : Maybe<&2, U32>} =
        (%hb : {Cr.Cir.eval.in(True{}, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Lg.St.set(st, Cg.Cg.r.ta(ar), w)) == Some{Bool.pick(U32, _, Mc.I.true(), Mc.I.false())} : Maybe<&2, U32>}; he)
      hs2 : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, Pg.Program.bit(True{})) =
        (%hb : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, Pg.Program.bit(_)); hs)
      +hvT : {El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bit(True{}), False{}) == True{} : Bool} = {==}
      ep1.st(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, r0, c0, v0, Pg.Program.bit(True{}), Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Mc.I.true(),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, he2,
        imgT(Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, hh0),
        hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.u32(w), Pg.Program.bit(True{}), bd, hst, tb, ea, hs2, hvT),
        hdec, mp, rm0, hic0)
    case False{}:
      +he2 : {Cr.Cir.eval.in(True{}, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Lg.St.set(st, Cg.Cg.r.ta(ar), w)) == Some{Mc.I.false()} : Maybe<&2, U32>} =
        (%hb : {Cr.Cir.eval.in(True{}, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Lg.St.set(st, Cg.Cg.r.ta(ar), w)) == Some{Bool.pick(U32, _, Mc.I.true(), Mc.I.false())} : Maybe<&2, U32>}; he)
      hs2 : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, Pg.Program.bit(False{})) =
        (%hb : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, Pg.Program.bit(_)); hs)
      +hvT : {El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bit(False{}), False{}) == True{} : Bool} = {==}
      ep1.st(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, r0, c0, v0, Pg.Program.bit(False{}), Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Mc.I.false(),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, he2,
        imgF(Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, hh0),
        hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.u32(w), Pg.Program.bit(False{}), bd, hst, tb, ea, hs2, hvT),
        hdec, mp, rm0, hic0)

def ep1.p5(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  imgT: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.true(), Pg.Program.bit(True{})),
  imgF: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.false(), Pg.Program.bit(False{})),
  okp: Pr.Ok.u32_is_zero(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep1.u32w(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec, kb,
    +w => +ea => +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.p5.k(U32.is_eq(w, 0), x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, w, {==}, ea,
        SP.sp.eval_pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), Lg.St.set(st, Cg.Cg.r.ta(ar), w), U32.is_eq(w, 0), Mc.I.true(), Mc.I.false(),
          OP2.ops2.ev_op(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cr.Cir.Op.eq{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0), w, 0, hrta, {==}), {==}, {==}),
        Pr.eval.u32_is_zero(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, w, {==}, okp),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hrta, hdst0, rm0, hic0, hst, tb, hrts, hne, hdr, mp, d, imgT, imgF))

# pid 6 (u32_from_nat): the arg is a nat cell
def ep1.p6.then(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.u32_from_nat(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  +hb: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c0), Mc.T.nat()) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +m = Lg.St.cells(st)
  +F = R.Funcs(extra)
  +etn = SE.se.u32_eq_ok(Hp.Tg(m, c0), Mc.T.nat(), hb)
  +w = Hp.Fd(2n, m, c0)
  +ev = Hp.view.nat(U32.to_nat(Lg.St.next(st)), x, m, c0, 0n, v0, htm, etn)
  +ea = Equal.trans(Bk.Term, v0, Hp.V.nat(U32.to_nat(w)), Pr.T.nat(U32.to_nat(w)), ev, IPr.ip.v_nat_eq(U32.to_nat(w)))
  +T = Hp.V.u32(w)
  +hvT = IP.st.vu32.vals(Hp.Cx.ds(x), w)
  +er : {Pr.T.u32(U32.from_nat(U32.to_nat(w))) == T : Bk.Term} =
    Equal.trans(Bk.Term, Pr.T.u32(U32.from_nat(U32.to_nat(w))), Pr.T.u32(w), T,
      Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), U32.from_nat(U32.to_nat(w)), w, IP.img.u32.from_to(w)),
      Equal.sym(Bk.Term, T, Pr.T.u32(w), IPr.ip.v_u32_eq(w)))
  hs : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(w))}, T) =
    (%er : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(w))}, _);
      Pr.eval.u32_from_nat(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, U32.to_nat(w), {==}, okp))
  SE.se.exec.seq(x, bd, F, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.do([Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    ep1.mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st, L, r0, c0, v0, T, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0), Mc.M.h.u32(), w, 0,
      hh, ern, SE.se.dec_acc.refl(x, meta, st, L, bd, hmem),
      SE.se.frame_below.of_regs(st, st, nr, Con{dst, SS.Scratch(ar)}, {==}, SE.se.same_fixed.refl(st)),
      hz, SE.se.kept.refl(st, RR), hrts, hne, hdr, hdst, hnregs, {==}, OP2.ops2.ev_fk(st, r0, c0, 2n, ern, hi), {==}, {==}, {==},
      ep1.node_u32(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, RR}, sp, fs, mp, hic, hh, w),
      hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.nat(U32.to_nat(w)), T, bd, hst, tb, ea, hs, hvT),
      hroom1, hmk, hdec, mp, rm, hic))

def ep1.p6(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.u32_from_nat(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +m = Lg.St.cells(st)
  +F = R.Funcs(extra)
  +b = U32.is_eq(Hp.Tg(m, c0), Mc.T.nat())
  +ef0 = OP2.ops2.ev_fk(st, r0, c0, 0n, ern, hi)
  +etg = OP2.ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r0)), Mc.M.c(63), Hp.Fd(0n, m, c0), 63, ef0, {==})
  +eeq = OP2.ops2.ev_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat()), Hp.Tg(m, c0), Mc.T.nat(), etg, {==})
  SE.se.exec.if(x, bd, F, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail, st, Bool.to_u32(b), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), eeq,
    OP2.ops2.sc.pick4(b, x, bd, F, Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      SE.DecSS(extra), SE.DecSS(extra) -> SS.Exec(x, bd, F, bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), Pr.Ok.u32_from_nat(Hp.Cx.ds(x), hk), Unit, hdec, kb, okp, Unit{},
      +hb => d => _ => ok => _ => ep1.p6.then(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, ok, d, hb),
      _ => d => k => _ => _ => k(d)))

# sets the scratch register ta to E's value w, then body, then the dec of the arg's root
def ep1.seta(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +body: Cr.Cir.Stmt, +E: Cr.Cir.Expr, +w: U32,
  +hE: {Cr.Cir.eval.in(True{}, E, st) == Some{w} : Maybe<&2, U32>},
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hdec: SE.DecSS(extra),
  kbody: @+hh0:{SS.CgH(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool} ->
    @+hr0:{Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), r0) == Some{c0} : Maybe<&2, U32>} ->
    @hacc0:SE.se.DecAcc(x, meta, st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, bd) ->
    @+hfb0:{SS.FrameBelow(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool} ->
    @+hz0:{U32.is_zero(Lg.St.reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), ar)) == True{} : Bool} ->
    @+hk0:{SS.Kept(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool} ->
    @+hrta:{Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cg.Cg.r.ta(ar)) == Some{w} : Maybe<&2, U32>} ->
    @+hdst0:{Nat.is_lt(dst, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @+hnregs0:{Nat.is_le(nregs, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @+rm0:VM.RefMetaOk(x, meta, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) ->
    @+hic0:{Hp.ImgOK.cg(x, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool} ->
    @hdec:SE.DecSS(extra) ->
    SS.Exec(x, bd, R.Funcs(extra), body, Lg.St.set(st, Cg.Cg.r.ta(ar), w), s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), E), body, Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +m = Lg.St.cells(st)
  +ta = Cg.Cg.r.ta(ar)
  +W : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +F = R.Funcs(extra)
  +s0 = Lg.St.set(st, ta, w)
  +hh0 = SE.se.tr.cgh_set(x, meta, nregs, st, ta, w, L, Con{Hp.Rt{c0, 0n, v0}, RR}, sp, fs, [], hh)
  +hr0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, r0), Lg.Reg(st, r0), Some{c0}, ep1.reg_set(st, ta, w, r0, htr), ern)
  +hhas : {K.Has(W, ta) == True{} : Bool} = K.bool.or_r(Nat.is_eq(dst, ta), K.Has(SS.Scratch(ar), ta),
    K.bool.or_l(Nat.is_eq(ta, ta), K.Has([Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar)], ta), K.nat.is_eq_refl(ta)))
  +hfb0 = SE.se.frame_below.set(st, ta, w, nr, W, hhas)
  +ez = ep1.reg_set_u(st, ta, w, ar, ep1.ne4(ar))
  +hz0 : {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s0, ar), Lg.St.reg(st, ar), ez) : {U32.is_zero(_) == True{} : Bool}; hz)
  +ens = SE.se.rv.st_set_nregs(st, ta, w)
  +hta0 : {Nat.is_lt(ta, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_lt(ta, _) == True{} : Bool}; hta)
  +hdst0 : {Nat.is_lt(dst, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_lt(dst, _) == True{} : Bool}; hdst)
  +hnregs0 : {Nat.is_le(nregs, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_le(nregs, _) == True{} : Bool}; hnregs)
  +hrta = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, ta), Some{Lg.St.reg(s0, ta)}, Some{w}, Lg.reg.some(s0, ta, hta0),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(s0, ta), w, SE.se.tr.st_set_reg_hit(st, ta, w, hta)))
  +hsa = K.bool.and_i(SS.SameFixed(st, s0), I.ImgOK.agree(x, m, Lg.St.cells(s0)),
    SE.se.tr.same_fixed_set_r(st, st, ta, w, SE.se.same_fixed.refl(st)),
    SE.se.tr.img_agree_set_r(x, m, st, ta, w, SE.se.op.img_agree_refl(x, m)))
  SE.se.exec.seq(x, bd, F, Mc.M.set(ta, E), Mc.M.do([body, Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    SE.se.exec.set(x, bd, F, ta, E, st, w,
      s => SS.Exec(x, bd, F, Mc.M.do([body, Mc.M.dec(r0)]), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), hE, hta,
      SE.se.exec.seq(x, bd, F, body, Mc.M.do([Mc.M.dec(r0)]), s0, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
        kbody(hh0, hr0, SE.se.dec_acc.set(x, meta, st, ta, w, L, bd, hmem), hfb0, hz0, SE.se.kept.set(st, ta, w, RR),
          hrta, hdst0, hnregs0, SE.se.g.rm(x, meta, st, s0, rm, hsa), SE.se.g.ic(x, meta, st, s0, rm, hic, hsa), hdec))))

# the tail of pids 7 and 10: the nat of w is the static zero if w == 0, else a new nat cell
def ep1.natk(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s0: Cr.Cir.State, +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +w: U32, +a: Bk.Term,
  +hb: {U32.is_eq(w, 0) == b : Bool},
  +ea: {v0 == a : Bk.Term},
  hs: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, a}, Hp.V.nat(U32.to_nat(w))),
  +hh0: {SS.CgH(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(s0, r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, s0, L, bd),
  +hfb0: {SS.FrameBelow(st, s0, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, s0, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrta: {Lg.Reg(s0, Cg.Cg.r.ta(ar)) == Some{w} : Maybe<&2, U32>},
  +hdst0: {Nat.is_lt(dst, Lg.St.nregs(s0)) == True{} : Bool},
  +hnregs0: {Nat.is_le(nregs, Lg.St.nregs(s0)) == True{} : Bool},
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(s0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(s0)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  hdec: SE.DecSS(extra),
  imgZ: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.zero(), Hp.V.nat(0n))) ->
  SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero()))), s0, s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))):
  match b:
    case True{}:
      +ew = SE.se.u32_eq_ok(w, 0, hb)
      hs2 : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, a}, Hp.V.nat(0n)) =
        (%ew : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, a}, Hp.V.nat(U32.to_nat(_))); hs)
      +hvT = IP.st.vnat.vals(Hp.Cx.ds(x), 0n)
      ep1.st(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s0, L, r0, c0, v0, Hp.V.nat(0n), Mc.M.c(Mc.I.zero()), Mc.I.zero(),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, {==},
        imgZ(s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, hh0),
        hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, a, Hp.V.nat(0n), bd, hst, tb, ea, hs2, hvT),
        hdec, mp, rm0, hic0)
    case False{}:
      +T = Hp.V.nat(U32.to_nat(w))
      +hvT = IP.st.vnat.vals(Hp.Cx.ds(x), U32.to_nat(w))
      ep1.mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s0, L, r0, c0, v0, T, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0), Mc.M.h.nat(), w, 0,
        hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, hnregs0, {==}, hrta, {==}, {==}, {==},
        ep1.node_nat(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, mp, hic0, hh0, w),
        hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, a, T, bd, hst, tb, ea, hs, hvT),
        hroom1, hmk, hdec, mp, rm0, hic0)

# the if on w == 0, at s0
def ep1.ifz(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +s0: Cr.Cir.State, +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +w: U32, +a: Bk.Term,
  +ea: {v0 == a : Bk.Term},
  hs: Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, a}, Hp.V.nat(U32.to_nat(w))),
  +hh0: {SS.CgH(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(s0, r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, s0, L, bd),
  +hfb0: {SS.FrameBelow(st, s0, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, s0, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrta: {Lg.Reg(s0, Cg.Cg.r.ta(ar)) == Some{w} : Maybe<&2, U32>},
  +hdst0: {Nat.is_lt(dst, Lg.St.nregs(s0)) == True{} : Bool},
  +hnregs0: {Nat.is_le(nregs, Lg.St.nregs(s0)) == True{} : Bool},
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(s0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(s0)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  hdec: SE.DecSS(extra),
  imgZ: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.zero(), Hp.V.nat(0n))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), s0, s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))):
  SE.se.exec.if(x, bd, R.Funcs(extra), Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), s0, Bool.to_u32(U32.is_eq(w, 0)), s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    OP2.ops2.ev_op(s0, Cr.Cir.Op.eq{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0), w, 0, hrta, {==}),
    ep1.natk(U32.is_eq(w, 0), x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s0, L, r0, c0, v0, hk, w, a, {==}, ea, hs, hh0, hr0, hacc0, hfb0, hz0, hk0, hrta, hdst0, hnregs0,
      rm0, hic0, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, hdec, imgZ))

def ep1.p7(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  imgZ: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.zero(), Hp.V.nat(0n)),
  okp: Pr.Ok.u32_to_nat(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  ep1.u32w(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec, kb,
    +w => +ea => +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.ifz(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, r0, c0, v0, hk, w, Pr.T.u32(w), ea,
        (%Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(w)), Pr.T.nat(U32.to_nat(w)), IPr.ip.v_nat_eq(U32.to_nat(w))) :
          Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, _);
          Pr.eval.u32_to_nat(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, w, {==}, okp)),
        hh0, hr0, hacc0, hfb0, hz0, hk0, hrta, hdst0, hnregs0, rm0, hic0, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, d, imgZ))

# the low 8 bits of a byte's u32 are that byte
def ep1.take_byte(+b: Word(8n)) -> {IPr.ip.word_take(8n, Sd.Byte.to_u32(b)) == b : Word(8n)}:
  +u = Sd.Byte.to_u32(b)
  +t = IPr.ip.word_take(8n, u)
  +e1 = IPr.ip.byte_to_u32_take(u, RIn.in.byte_shrn8_zero(b))
  +rf : {U32.is_eq(u, u) == True{} : Bool} =
    Equal.trans(Bool, U32.is_eq(u, u), Sd.Byte.is_eq(b, b), True{}, IPr.ip.byte_eq_u32(b, b),
      (%Equal.sym(Cmp, Word.cmp(8n, b, b), EQ{}, IPr.ip.word_cmp_refl(8n, b)) : {Cmp.is_eq(_) == True{} : Bool}; {==}))
  +e2 : {Sd.Byte.is_eq(t, b) == True{} : Bool} =
    Equal.trans(Bool, Sd.Byte.is_eq(t, b), U32.is_eq(Sd.Byte.to_u32(t), u), True{},
      Equal.sym(Bool, U32.is_eq(Sd.Byte.to_u32(t), u), Sd.Byte.is_eq(t, b), IPr.ip.byte_eq_u32(t, b)),
      (%Equal.sym(U32, Sd.Byte.to_u32(t), u, e1) : {U32.is_eq(_, u) == True{} : Bool}; rf))
  IPr.ip.word_cmp_ok(8n, t, b, e2)

def ep1.p8.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +w: U32,
  +ea: {v0 == Pr.T.u32(w) : Bk.Term},
  +hh0: {SS.CgH(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, bd),
  +hfb0: {SS.FrameBelow(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, Lg.St.set(st, Cg.Cg.r.ta(ar), w), List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrta: {Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), w), Cg.Cg.r.ta(ar)) == Some{w} : Maybe<&2, U32>},
  +hdst0: {Nat.is_lt(dst, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool},
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), w))) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  cache: ep1.CacheRoot(x, meta, nregs),
  okp: Pr.Ok.byte_from_u32(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(255)))), Lg.St.set(st, Cg.Cg.r.ta(ar), w),
    s1 => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0)]), s1, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))):
  +s0 = Lg.St.set(st, Cg.Cg.r.ta(ar), w)
  +b = Sd.Byte.from_u32(w)
  +a = U32.and(w, 255)
  +eab = IPr.ip.u32_and_255(w)
  +T = Hp.V.word(8n, a)
  +hok : {Hp.V.word.ok(8, a) == True{} : Bool} =
    (%Equal.sym(U32, a, Sd.Byte.to_u32(b), eab) : {Hp.V.word.ok(8, _) == True{} : Bool}; RIn.in.byte_shrn8_zero(b))
  +er : {Pr.T.byte(b) == T : Bk.Term} =
    Equal.sym(Bk.Term, T, Pr.T.byte(b),
      Equal.trans(Bk.Term, T, Pr.T.word(8n, IPr.ip.word_take(8n, a)), Pr.T.byte(b), IPr.ip.v_word_is_take(8n, a),
        Equal.trans(Bk.Term, Pr.T.word(8n, IPr.ip.word_take(8n, a)), Pr.T.word(8n, IPr.ip.word_take(8n, Sd.Byte.to_u32(b))), Pr.T.byte(b),
          Equal.cong(U32, Bk.Term, z => Pr.T.word(8n, IPr.ip.word_take(8n, z)), a, Sd.Byte.to_u32(b), eab),
          Equal.cong(Word(8n), Bk.Term, z => Pr.T.word(8n, z), IPr.ip.word_take(8n, Sd.Byte.to_u32(b)), b, ep1.take_byte(b)))))
  hs : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, T) =
    (%er : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.u32(w)}, _);
      Pr.eval.byte_from_u32(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, w, {==}, okp))
  +hvT = IP.st.vword.vals(Hp.Cx.ds(x), 8n, a)
  +he = OP2.ops2.ev_op(s0, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(255)), Mc.I.cache(), a, {==},
    OP2.ops2.ev_op(s0, Cr.Cir.Op.and{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(255), w, 255, hrta, {==}))
  ep1.st(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, s0, L, r0, c0, v0, T, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(255))), U32.add(Mc.I.cache(), a),
    hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, he,
    cache(s0, L, a, ep1.cgh_fix(x, meta, nregs, s0, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, hh0), hok),
    hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.u32(w), T, bd, hst, tb, ea, hs, hvT),
    hdec, mp, rm0, hic0)

def ep1.p8(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  cache: ep1.CacheRoot(x, meta, nregs),
  okp: Pr.Ok.byte_from_u32(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(dst, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(255)))), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  ep1.u32w(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, bail, Mc.M.set(dst, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(255)))), hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec, kb,
    +w => +ea => +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.p8.k(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, w, ea, hh0, hr0, hacc0, hfb0, hz0, hk0, hrta, hdst0, rm0, hic0, hst, tb, hrts, hne, hdr, mp, cache, okp, d))

# pid 9 (byte_to_u32): the arg is a word cell of 8 bits
def ep1.p9.then2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.byte_to_u32(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  +u: U32, +ev8: {v0 == Hp.V.word(8n, u) : Bk.Term}, +hok8: {Hp.V.word.ok(8, u) == True{} : Bool},
  +ef3: {Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(r0)), st) == Some{u} : Maybe<&2, U32>}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +F = R.Funcs(extra)
  +hzb = K.bool.and_r(U32.is_le(8, 32), U32.is_zero(U32.shrn(u, 8n)), hok8)
  +eb = IPr.ip.byte_to_u32_take(u, hzb)
  +ea = Equal.trans(Bk.Term, v0, Hp.V.word(8n, u), Pr.T.byte(IPr.ip.word_take(8n, u)), ev8, IPr.ip.v_word_is_take(8n, u))
  +T = Hp.V.u32(u)
  +hvT = IP.st.vu32.vals(Hp.Cx.ds(x), u)
  +er : {Pr.T.u32(Sd.Byte.to_u32(IPr.ip.word_take(8n, u))) == T : Bk.Term} =
    Equal.trans(Bk.Term, Pr.T.u32(Sd.Byte.to_u32(IPr.ip.word_take(8n, u))), Pr.T.u32(u), T,
      Equal.cong(U32, Bk.Term, z => Pr.T.u32(z), Sd.Byte.to_u32(IPr.ip.word_take(8n, u)), u, eb),
      Equal.sym(Bk.Term, T, Pr.T.u32(u), IPr.ip.v_u32_eq(u)))
  hs : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.byte(IPr.ip.word_take(8n, u))}, T) =
    (%er : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.byte(IPr.ip.word_take(8n, u))}, _);
      Pr.eval.byte_to_u32(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, IPr.ip.word_take(8n, u), {==}, okp))
  SE.se.exec.seq(x, bd, F, Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.do([Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    ep1.mk(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st, L, r0, c0, v0, T, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0), Mc.M.h.u32(), u, 0,
      hh, ern, SE.se.dec_acc.refl(x, meta, st, L, bd, hmem),
      SE.se.frame_below.of_regs(st, st, nr, Con{dst, SS.Scratch(ar)}, {==}, SE.se.same_fixed.refl(st)),
      hz, SE.se.kept.refl(st, RR), hrts, hne, hdr, hdst, hnregs, {==}, ef3, {==}, {==}, {==},
      ep1.node_u32(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, RR}, sp, fs, mp, hic, hh, u),
      hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.byte(IPr.ip.word_take(8n, u)), T, bd, hst, tb, ea, hs, hvT),
      hroom1, hmk, hdec, mp, rm, hic))

def ep1.p9.then(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.byte_to_u32(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  +hb: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c0), Mc.T.word()) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), c0), 8) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +m = Lg.St.cells(st)
  +b1 = U32.is_eq(Hp.Tg(m, c0), Mc.T.word())
  +b2 = U32.is_eq(Hp.Fd(2n, m, c0), 8)
  +etw = SE.se.u32_eq_ok(Hp.Tg(m, c0), Mc.T.word(), K.bool.and_l(b1, b2, hb))
  +e8 = SE.se.u32_eq_ok(Hp.Fd(2n, m, c0), 8, K.bool.and_r(b1, b2, hb))
  +u = Hp.Fd(3n, m, c0)
  Ret.rt.sp.p_elim({Hp.V.word.ok(Hp.Fd(2n, m, c0), u) == True{} : Bool}, {v0 == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c0)), u) : Bk.Term},
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    Hp.view.word(U32.to_nat(Lg.St.next(st)), x, m, c0, 0n, v0, htm, etw),
    +hok => +ev => ep1.p9.then2(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts,
      hne, hdr, hroom1, hmk, mp, okp, hdec, u,
      (%e8 : {v0 == Hp.V.word(U32.to_nat(_), u) : Bk.Term}; ev),
      (%e8 : {Hp.V.word.ok(_, u) == True{} : Bool}; hok),
      OP2.ops2.ev_fk(st, r0, c0, 3n, ern, hi)))

def ep1.p9(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  okp: Pr.Ok.byte_to_u32(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +m = Lg.St.cells(st)
  +F = R.Funcs(extra)
  +b1 = U32.is_eq(Hp.Tg(m, c0), Mc.T.word())
  +b2 = U32.is_eq(Hp.Fd(2n, m, c0), 8)
  +ef0 = OP2.ops2.ev_fk(st, r0, c0, 0n, ern, hi)
  +ef2 = OP2.ops2.ev_fk(st, r0, c0, 2n, ern, hi)
  +etg = OP2.ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r0)), Mc.M.c(63), Hp.Fd(0n, m, c0), 63, ef0, {==})
  +eeq = OP2.ops2.ev_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word()), Hp.Tg(m, c0), Mc.T.word(), etg, {==})
  +ee8 = OP2.ops2.ev_op(st, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8), Hp.Fd(2n, m, c0), 8, ef2, {==})
  +eand = OP2.ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8)), Bool.to_u32(b1), Bool.to_u32(b2), eeq, ee8)
  +econd : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))), st) == Some{Bool.to_u32(b1 && b2)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))), st), Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))},
      Some{Bool.to_u32(b1 && b2)}, eand,
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(b1 && b2),
        RO.out.bool_to_u32_and(b1, b2)))
  SE.se.exec.if(x, bd, F, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail, st, Bool.to_u32(b1 && b2), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), econd,
    OP2.ops2.sc.pick4(b1 && b2, x, bd, F, Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      SE.DecSS(extra), SE.DecSS(extra) -> SS.Exec(x, bd, F, bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), Pr.Ok.byte_to_u32(Hp.Cx.ds(x), hk), Unit, hdec, kb, okp, Unit{},
      +hb => d => _ => ok => _ => ep1.p9.then(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, ok, d, hb),
      _ => d => k => _ => _ => k(d)))

# pid 10 (nat_double): the arg is a nat cell below 2^31
def ep1.p10.then(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  imgZ: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.zero(), Hp.V.nat(0n)),
  okp: Pr.Ok.nat_double(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  +hb: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c0), Mc.T.nat()) && U32.is_lt(Hp.Fd(2n, Lg.St.cells(st), c0), 2147483648) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.dec(r0)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +m = Lg.St.cells(st)
  +b1 = U32.is_eq(Hp.Tg(m, c0), Mc.T.nat())
  +b2 = U32.is_lt(Hp.Fd(2n, m, c0), 2147483648)
  +etn = SE.se.u32_eq_ok(Hp.Tg(m, c0), Mc.T.nat(), K.bool.and_l(b1, b2, hb))
  +hlt = K.bool.and_r(b1, b2, hb)
  +u = Hp.Fd(2n, m, c0)
  +w = U32.shl(u)
  +ev = Hp.view.nat(U32.to_nat(Lg.St.next(st)), x, m, c0, 0n, v0, htm, etn)
  +ea = Equal.trans(Bk.Term, v0, Hp.V.nat(U32.to_nat(u)), Pr.T.nat(U32.to_nat(u)), ev, IPr.ip.v_nat_eq(U32.to_nat(u)))
  +er : {Pr.T.nat(Nat.double(U32.to_nat(u))) == Hp.V.nat(U32.to_nat(w)) : Bk.Term} =
    Equal.trans(Bk.Term, Pr.T.nat(Nat.double(U32.to_nat(u))), Pr.T.nat(U32.to_nat(w)), Hp.V.nat(U32.to_nat(w)),
      Equal.cong(Nat, Bk.Term, z => Pr.T.nat(z), Nat.double(U32.to_nat(u)), U32.to_nat(w),
        Equal.sym(Nat, U32.to_nat(w), Nat.double(U32.to_nat(u)), IPr.ip.u32_shl_double(u, hlt))),
      Equal.sym(Bk.Term, Hp.V.nat(U32.to_nat(w)), Pr.T.nat(U32.to_nat(w)), IPr.ip.v_nat_eq(U32.to_nat(w))))
  hs : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(u))}, Hp.V.nat(U32.to_nat(w))) =
    (%er : Pr.Steps(Hp.Cx.ds(x), Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{hk}, Pr.T.nat(U32.to_nat(u))}, _);
      Pr.eval.nat_double(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, U32.to_nat(u), {==}, okp))
  +hE : {Cr.Cir.eval.in(True{}, Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1)), st) == Some{w} : Maybe<&2, U32>} =
    OP2.ops2.ev_op(st, Cr.Cir.Op.shl{}, Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1), u, 1, OP2.ops2.ev_fk(st, r0, c0, 2n, ern, hi), {==})
  ep1.seta(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1)), w, hE, hh, ern, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hdec,
    +hh0 => +hr0 => hacc0 => +hfb0 => +hz0 => +hk0 => +hrta => +hdst0 => +hnregs0 => +rm0 => +hic0 => d =>
      ep1.ifz(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, Lg.St.set(st, Cg.Cg.r.ta(ar), w), L, r0, c0, v0, hk, w, Pr.T.nat(U32.to_nat(u)), ea, hs,
        hh0, hr0, hacc0, hfb0, hz0, hk0, hrta, hdst0, hnregs0, rm0, hic0, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, d, imgZ))

def ep1.p10(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  imgZ: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.zero(), Hp.V.nat(0n)),
  okp: Pr.Ok.nat_double(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kb: SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648))), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.dec(r0)]), bail), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +m = Lg.St.cells(st)
  +F = R.Funcs(extra)
  +b1 = U32.is_eq(Hp.Tg(m, c0), Mc.T.nat())
  +b2 = U32.is_lt(Hp.Fd(2n, m, c0), 2147483648)
  +ef0 = OP2.ops2.ev_fk(st, r0, c0, 0n, ern, hi)
  +ef2 = OP2.ops2.ev_fk(st, r0, c0, 2n, ern, hi)
  +etg = OP2.ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r0)), Mc.M.c(63), Hp.Fd(0n, m, c0), 63, ef0, {==})
  +eeq = OP2.ops2.ev_op(st, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat()), Hp.Tg(m, c0), Mc.T.nat(), etg, {==})
  +elt = OP2.ops2.ev_op(st, Cr.Cir.Op.lt_u{}, Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648), Hp.Fd(2n, m, c0), 2147483648, ef2, {==})
  +eand = OP2.ops2.ev_op(st, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648)), Bool.to_u32(b1), Bool.to_u32(b2), eeq, elt)
  +econd : {Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648))), st) == Some{Bool.to_u32(b1 && b2)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648))), st), Some{U32.and(Bool.to_u32(b1), Bool.to_u32(b2))},
      Some{Bool.to_u32(b1 && b2)}, eand,
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(b1), Bool.to_u32(b2)), Bool.to_u32(b1 && b2),
        RO.out.bool_to_u32_and(b1, b2)))
  SE.se.exec.if(x, bd, F, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648))), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.dec(r0)]), bail, st, Bool.to_u32(b1 && b2), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), econd,
    OP2.ops2.sc.pick4(b1 && b2, x, bd, F, Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.dec(r0)]), bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
      SE.DecSS(extra), SE.DecSS(extra) -> SS.Exec(x, bd, F, bail, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), Pr.Ok.nat_double(Hp.Cx.ds(x), hk), Unit, hdec, kb, okp, Unit{},
      +hb => d => _ => ok => _ => ep1.p10.then(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, imgZ, ok, d, hb),
      _ => d => k => _ => _ => k(d)))

# the state of a bail: st, or st after read_bool's write of ta
def ep1.bst(+st: Cr.Cir.State, +ar: Nat, w: Maybe<&2, U32>) -> Cr.Cir.State:
  match w:
    case None{}:
      st
    case Some{v}:
      Lg.St.set(st, Cg.Cg.r.ta(ar), v)

# the bails of ep1.go, at the states of ep1.bst
def ep1.Bail(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +bail: Cr.Cir.Stmt) -> Type:
  @+w:Maybe<&2, U32> -> SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, ep1.bst(st, ar, w), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))

# the bail of pid 11, at the state where read_bool has written ta
def ep1.Bail1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound, +bail: Cr.Cir.Stmt) -> Type:
  @+v:U32 -> SE.DecSS(extra) -> SS.Exec(x, bd, R.Funcs(extra), bail, Lg.St.set(st, Cg.Cg.r.ta(ar), v), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2))

# pid 11 after the read: ta is the bool bb
def ep1.p11.k(bb: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh0: {SS.CgH(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +hr0: {Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), r0) == Some{c0} : Maybe<&2, U32>},
  hacc0: SE.se.DecAcc(x, meta, st, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), L, bd),
  +hfb0: {SS.FrameBelow(st, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hz0: {U32.is_zero(Lg.St.reg(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), ar)) == True{} : Bool},
  +hk0: {SS.Kept(st, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))) == True{} : Bool},
  +hrta: {Lg.Reg(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), Cg.Cg.r.ta(ar)) == Some{Bool.to_u32(bb)} : Maybe<&2, U32>},
  +hdst0: {Nat.is_lt(dst, Lg.St.nregs(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)))) == True{} : Bool},
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)))),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)))) == True{} : Bool},
  +ea: {v0 == Pr.T.bool(bb) : Bk.Term},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  imgT: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.true(), Pg.Program.bit(True{})),
  imgF: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.false(), Pg.Program.bit(False{})),
  okp: Pr.Ok.bool_not(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match bb:
    case True{}:
      +hvT : {El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bit(False{}), False{}) == True{} : Bool} = {==}
      +he : {Cr.Cir.eval.in(True{}, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true())), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{}))) == Some{Mc.I.false()} : Maybe<&2, U32>} =
        SP.sp.eval_pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), True{}, Mc.I.false(), Mc.I.true(), hrta, {==}, {==})
      SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail), Mc.M.nop(), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
        SE.se.exec.if(x, bd, R.Funcs(extra), Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), Cr.Cir.op.eval(Cr.Cir.Op.lt_u{}, Bool.to_u32(True{}), 2), s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
          OP2.ops2.ev_op(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), Cr.Cir.Op.lt_u{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2), Bool.to_u32(True{}), 2, hrta, {==}),
          SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), s => q => SE.se.exec.nop(x, bd, R.Funcs(extra), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), q),
            SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.do([Mc.M.dec(r0)]), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
              ep1.st(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), L, r0, c0, v0, Pg.Program.bit(False{}), Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true())), Mc.I.false(),
                hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, he,
                imgF(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(True{})), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, hh0),
                hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.bool(True{}), Pg.Program.bit(False{}), bd, hst, tb, ea, Pr.eval.bool_not(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, True{}, {==}, okp), hvT),
                hdec, mp, rm0, hic0)))))
    case False{}:
      +hvT : {El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bit(True{}), False{}) == True{} : Bool} = {==}
      +he : {Cr.Cir.eval.in(True{}, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true())), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{}))) == Some{Mc.I.true()} : Maybe<&2, U32>} =
        SP.sp.eval_pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), False{}, Mc.I.false(), Mc.I.true(), hrta, {==}, {==})
      SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail), Mc.M.nop(), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
        SE.se.exec.if(x, bd, R.Funcs(extra), Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), Cr.Cir.op.eval(Cr.Cir.Op.lt_u{}, Bool.to_u32(False{}), 2), s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
          OP2.ops2.ev_op(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), Cr.Cir.Op.lt_u{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2), Bool.to_u32(False{}), 2, hrta, {==}),
          SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), s => q => SE.se.exec.nop(x, bd, R.Funcs(extra), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), q),
            SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.do([Mc.M.dec(r0)]), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
              ep1.st(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), L, r0, c0, v0, Pg.Program.bit(True{}), Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true())), Mc.I.true(),
                hh0, hr0, hacc0, hfb0, hz0, hk0, hrts, hne, hdr, hdst0, he,
                imgT(Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(False{})), L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, hh0),
                hvT, ep1.steps(Hp.Cx.ds(x), target, hk, v0, Pr.T.bool(False{}), Pg.Program.bit(True{}), bd, hst, tb, ea, Pr.eval.bool_not(Hp.Cx.ds(x), hk, Bk.Quan.Q1{}, False{}, {==}, okp), hvT),
                hdec, mp, rm0, hic0)))))

# pid 11 after the read, ta is a bool: the facts at the new state
def ep1.p11.t(+bb: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +ea: {v0 == Pr.T.bool(bb) : Bk.Term},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  imgT: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.true(), Pg.Program.bit(True{})),
  imgF: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.false(), Pg.Program.bit(False{})),
  okp: Pr.Ok.bool_not(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), Lg.St.set(st, Cg.Cg.r.ta(ar), Bool.to_u32(bb)), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +m = Lg.St.cells(st)
  +ta = Cg.Cg.r.ta(ar)
  +w = Bool.to_u32(bb)
  +W : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  +s0 = Lg.St.set(st, ta, w)
  +hh0 = SE.se.tr.cgh_set(x, meta, nregs, st, ta, w, L, Con{Hp.Rt{c0, 0n, v0}, RR}, sp, fs, [], hh)
  +hr0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, r0), Lg.Reg(st, r0), Some{c0}, ep1.reg_set(st, ta, w, r0, htr), ern)
  +hhas : {K.Has(W, ta) == True{} : Bool} = K.bool.or_r(Nat.is_eq(dst, ta), K.Has(SS.Scratch(ar), ta),
    K.bool.or_l(Nat.is_eq(ta, ta), K.Has([Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar)], ta), K.nat.is_eq_refl(ta)))
  +hfb0 = SE.se.frame_below.set(st, ta, w, nr, W, hhas)
  +ez = ep1.reg_set_u(st, ta, w, ar, ep1.ne4(ar))
  +hz0 : {U32.is_zero(Lg.St.reg(s0, ar)) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s0, ar), Lg.St.reg(st, ar), ez) : {U32.is_zero(_) == True{} : Bool}; hz)
  +ens = SE.se.rv.st_set_nregs(st, ta, w)
  +hta0 : {Nat.is_lt(ta, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_lt(ta, _) == True{} : Bool}; hta)
  +hdst0 : {Nat.is_lt(dst, Lg.St.nregs(s0)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_lt(dst, _) == True{} : Bool}; hdst)
  +hrta = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, ta), Some{Lg.St.reg(s0, ta)}, Some{w}, Lg.reg.some(s0, ta, hta0),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(s0, ta), w, SE.se.tr.st_set_reg_hit(st, ta, w, hta)))
  +hsa = K.bool.and_i(SS.SameFixed(st, s0), I.ImgOK.agree(x, m, Lg.St.cells(s0)),
    SE.se.tr.same_fixed_set_r(st, st, ta, w, SE.se.same_fixed.refl(st)),
    SE.se.tr.img_agree_set_r(x, m, st, ta, w, SE.se.op.img_agree_refl(x, m)))
  ep1.p11.k(bb, x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh0, hr0, SE.se.dec_acc.set(x, meta, st, ta, w, L, bd, hmem), hfb0, hz0, SE.se.kept.set(st, ta, w, RR),
    hrta, hdst0, SE.se.g.rm(x, meta, st, s0, rm, hsa), SE.se.g.ic(x, meta, st, s0, rm, hic, hsa), ea, hst, tb, hrts, hne, hdr, mp, imgT, imgF, okp, hdec)

# pid 11 after the read: the value w that read_bool wrote to ta
def ep1.p11.v(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +w: U32, hB: PP.ppb.B(v0, w),
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  imgT: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.true(), Pg.Program.bit(True{})),
  imgF: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.false(), Pg.Program.bit(False{})),
  okp: Pr.Ok.bool_not(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kba: ep1.Bail1(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), Lg.St.set(st, Cg.Cg.r.ta(ar), w), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match hB:
    case Inl{hf}:
      +s0 = Lg.St.set(st, Cg.Cg.r.ta(ar), w)
      +ens = SE.se.rv.st_set_nregs(st, Cg.Cg.r.ta(ar), w)
      +hta0 : {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(s0)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(s0), Lg.St.nregs(st), ens) : {Nat.is_lt(Cg.Cg.r.ta(ar), _) == True{} : Bool}; hta)
      +hrta = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, Cg.Cg.r.ta(ar)), Some{Lg.St.reg(s0, Cg.Cg.r.ta(ar))}, Some{w}, Lg.reg.some(s0, Cg.Cg.r.ta(ar), hta0),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(s0, Cg.Cg.r.ta(ar)), w, SE.se.tr.st_set_reg_hit(st, Cg.Cg.r.ta(ar), w, hta)))
      SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail), Mc.M.nop(), s0, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
        SE.se.exec.if(x, bd, R.Funcs(extra), Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail, s0, Bool.to_u32(U32.is_lt(w, 2)), s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
          OP2.ops2.ev_op(s0, Cr.Cir.Op.lt_u{}, Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2), w, 2, hrta, {==}),
          (%Equal.sym(Bool, U32.is_lt(w, 2), False{}, hf) : SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), bail, Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)])), s0, s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)));
            SE.se.exec.wk(x, bd, R.Funcs(extra), bail, s0, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), s => q => SE.se.exec.nop(x, bd, R.Funcs(extra), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), q), kba(w, hdec)))))
    case Inr{sb}:
      (+bb, +ev, +ea) = sb
      (%Equal.sym(U32, w, Bool.to_u32(bb), ev) : SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), Lg.St.set(st, Cg.Cg.r.ta(ar), _), st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2));
        ep1.p11.t(bb, x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hmem, hz, hta, htr, hdst, rm, hic, ea, hst, tb, hrts, hne, hdr, mp, imgT, imgF, okp, hdec))

def ep1.p11(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  imgT: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.true(), Pg.Program.bit(True{})),
  imgF: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.false(), Pg.Program.bit(False{})),
  okp: Pr.Ok.bool_not(Hp.Cx.ds(x), hk),
  hdec: SE.DecSS(extra),
  kba: ep1.Bail1(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.read_bool(r0, Cg.Cg.r.ta(ar)), Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.read_bool(r0, Cg.Cg.r.ta(ar)), Mc.M.do([Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    RB.rb.read_bool(x, meta, nregs, bd, R.Funcs(extra), st, L, r0, Cg.Cg.r.ta(ar), c0, v0, RR, sp, fs, s => SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), s, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
      mp, hic, hh, ern, htr, hta, SE.se.bdle0(x, bd),
      +w => hB => ep1.p11.v(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, w, hB, hh, ern, hmem, hz, hta, htr, hdst, rm, hic, hst, tb, hrts, hne, hdr, mp, imgT, imgF, okp, hdec, kba)))

def ep1.is_none(m: Maybe<&2, Cr.Cir.Stmt>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{_}:
      False{}

def ep1.none_some(+a: Cr.Cir.Stmt, +e: {None{} == Some{a} : Maybe<&2, Cr.Cir.Stmt>}) -> Empty:
  K.bool.tf(Empty, Equal.cong(Maybe<&2, Cr.Cir.Stmt>, Bool, m => ep1.is_none(m), None{}, Some{a}, e))

def ep1.go.k(+x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  +e: {Some{a} == Some{b} : Maybe<&2, Cr.Cir.Stmt>},
  h: SS.Exec(x, bd, funcs, a, st, Q)) -> SS.Exec(x, bd, funcs, b, st, Q):
  (%IPr.ip.some_inj(Cr.Cir.Stmt, a, b, e) : SS.Exec(x, bd, funcs, _, st, Q); h)

# Section 9: the prim id split
# ----------------------------

def ep1.go(n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +target: Bk.Term, +bd: SS.Bound,
  +L: List<&2, U32>, +r0: Nat, +c0: U32, +v0: Bk.Term, +hk: List<&2, Word(8n)>, +bail: Cr.Cir.Stmt,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c0, 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  +ern: {Lg.Reg(st, r0) == Some{c0} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c0) == True{} : Bool},
  +htm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c0, 0n) == Some{v0} : Maybe<&2, Bk.Term>},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, ar)) == True{} : Bool},
  +hta: {Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool},
  +htr: {Nat.is_eq(Cg.Cg.r.ta(ar), r0) == False{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hnregs: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hrts: {SS.Rts(List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), x, meta, st) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdr: {Nat.is_eq(dst, r0) == False{} : Bool},
  hroom1: SE.BdRoom(x, 1n, L, bd), hmk: SE.MakeSS(extra),
  +mp: VM.MetaPrimOk(x, meta),
  imgT: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.true(), Pg.Program.bit(True{})),
  imgF: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.false(), Pg.Program.bit(False{})),
  imgZ: ep1.ImgRoot(x, meta, nregs, sp, fs, Mc.I.zero(), Hp.V.nat(0n)),
  cache: ep1.CacheRoot(x, meta, nregs),
  +s_prim: Cr.Cir.Stmt,
  +hep: {Cg.Cg.emit_prim1.go(n, r0, dst, Cg.Cg.r.ta(ar), bail) == Some{s_prim} : Maybe<&2, Cr.Cir.Stmt>},
  hp: Pr.PrimOk.nat(Hp.Cx.ds(x), hk, n),
  hdec: SE.DecSS(extra),
  kbb: ep1.Bail(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, bail)) ->
  SS.Exec(x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match n:
    case 0n:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), ep1.none_some(s_prim, hep))
    case 1n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.add(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p1(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, hp, hdec, d => kbb(None{}, d)))
    case 2n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shl(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p2(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, hp, hdec, d => kbb(None{}, d)))
    case 3n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.shr(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p3(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, hp, hdec, d => kbb(None{}, d)))
    case 4n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.sub(Mc.M.c(4294967295), Mc.M.g(Cg.Cg.r.ta(ar))), Mc.M.c(0)), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p4(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, hp, hdec, d => kbb(None{}, d)))
    case 5n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(dst, Mc.M.pick(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p5(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, imgT, imgF, hp, hdec, d => kbb(None{}, d)))
    case 6n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p6(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, hp, hdec, d => kbb(None{}, d)))
    case 7n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p7(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, imgZ, hp, hdec, d => kbb(None{}, d)))
    case 8n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.u32())), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.f(2n, Mc.M.g(r0))), Mc.M.set(dst, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.and(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(255)))), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p8(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, cache, hp, hdec, d => kbb(None{}, d)))
    case 9n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(8))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.u32()), Mc.M.f(3n, Mc.M.g(r0)), Mc.M.c(0)), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p9(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, hp, hdec, d => kbb(None{}, d)))
    case 10n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r0)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(2147483648))), Mc.M.do([Mc.M.set(Cg.Cg.r.ta(ar), Mc.M.shl(Mc.M.f(2n, Mc.M.g(r0)), Mc.M.c(1))), Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(Mc.I.zero())), Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(0))), Mc.M.dec(r0)]), bail), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p10(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, imgZ, hp, hdec, d => kbb(None{}, d)))
    case 11n:
      ep1.go.k(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.read_bool(r0, Cg.Cg.r.ta(ar)), Mc.M.if(Mc.M.lt(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(2)), Mc.M.do([Mc.M.set(dst, Mc.M.pick(Mc.M.g(Cg.Cg.r.ta(ar)), Mc.M.c(Mc.I.false()), Mc.M.c(Mc.I.true()))), Mc.M.dec(r0)]), bail)]), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), hep,
        ep1.p11(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, L, r0, c0, v0, hk, bail, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr, hroom1, hmk, mp, imgT, imgF, hp, hdec, +v => d => kbb(Some{v}, d)))
    case 12n+q:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)), ep1.none_some(s_prim, hep))
