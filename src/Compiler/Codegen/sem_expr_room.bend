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
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/routines/spec.bend as R
import ../Machine/memory/impl.bend as MeI
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE
import ./sem_mem_room.bend as MM
import ./sem_post_mono.bend as PM
import ./sem_prims.bend as SP

# S2 plumbing for Cg.expr (prefix xr.): a child runs under a smaller Bound (SS.BdShrink).
# This file does not import sem_expr_main, so sem_expr_main can import it.

# =============================================================================
# Room at the start of a child
# =============================================================================

# MemOk at the start of a child that runs under BdShrink(bd, k), from its ERoom there
def xr.mem.shrink(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: Bk.Term, bd: SS.Bound, +k: Nat,
  +hm: {SS.MemOk(x, st, st, L, bd) == True{} : Bool}, her: SS.ERoom(L, c, SS.BdShrink(bd, k))
) -> {SS.MemOk(x, st, st, L, SS.BdShrink(bd, k)) == True{} : Bool}:
  match bd:
    case SS.Bound.any{}:
      hm
    case SS.Bound.fin{_, _, +cap}:
      +l = List.length(&2, U32, L)
      +c2 = Nat.sub(cap, k)
      +fi = Hp.Cx.fi(x)
      +nx = U32.to_nat(Lg.St.next(st))
      +h3 = K.bool.and_r(Nat.is_le(l, cap) && R.Hw(st, st, fi, cap), Nat.is_le(R.Stat(st), R.Stat(st)), hm)
      +h1 = MeI.me.fromT(Nat.is_le(l, c2), N.le_trans(l, Nat.add(l, Nat.mul(4n, Pg.Term.size(c))), c2,
        N.le_add_r(l, Nat.mul(4n, Pg.Term.size(c))), N.toLe(Nat.add(l, Nat.mul(4n, Pg.Term.size(c))), c2, her)))
      +h2 = MeI.me.fromT(R.Hw(st, st, fi, c2), MM.mr.max_l(nx, Nat.add(U32.to_nat(fi), c2)))
      K.bool.and_i(Nat.is_le(l, c2) && R.Hw(st, st, fi, c2), Nat.is_le(R.Stat(st), R.Stat(st)),
        K.bool.and_i(Nat.is_le(l, c2), R.Hw(st, st, fi, c2), h1, h2), h3)

# the room of a make of n cells after the last child, which ran under BdShrink(bd, n)
def xr.bd_room.mem(+x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L0: List<&2, U32>, +L1: List<&2, U32>,
  +e: Bk.Term, bd: SS.Bound, +n: Nat,
  her: SS.ERoom(L0, e, bd), hn: N.Le(n, Nat.mul(4n, Pg.Term.size(e))),
  +hm: {SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, n)) == True{} : Bool}) -> SE.BdRoom(x, n, L1, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +l0 = List.length(&2, U32, L0)
      +l1 = List.length(&2, U32, L1)
      +me = Nat.mul(4n, Pg.Term.size(e))
      +fi = Hp.Cx.fi(x)
      +c1 = Nat.sub(cap, n)
      +hl1 = K.bool.and_l(Nat.is_le(l1, c1), R.Hw(st, st1, fi, c1),
        K.bool.and_l(Nat.is_le(l1, c1) && R.Hw(st, st1, fi, c1), Nat.is_le(R.Stat(st1), R.Stat(st)), hm))
      +hkc = N.le_trans(n, me, cap, hn,
        N.le_trans(me, Nat.add(l0, me), cap, N.le_add_l(l0, me), N.toLe(Nat.add(l0, me), cap, her)))
      MeI.me.fromT(Nat.is_le(Nat.add(n, l1), cap), PM.pm.sub_add(l1, n, cap, N.toLe(l1, c1, hl1), hkc))

# =============================================================================
# A child's statement whose post is under bdc, then s2 under bd (copies of sx.seq.*)
# =============================================================================

def xr.seq.f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound, +bdc: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  q1: SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2):
  (+hfa, hnt) = q1
  k0(st1, hfa, SE.se.finish_val.no_fail_to_zero(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar,
    nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1, hnt))

def xr.seq.pick(
  b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound, +bdc: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hnt: SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
    st, os, p_args, rs_caller, sp, fs, tc, bdc, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    Q2(st1)
) -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == b : Bool} ->
     Bool.pick(Type, b, SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  match b:
    case True{}:
      +hz => k0(st1, hfa,
        (%SE.se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz) :
          SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1);
          hnt))
    case False{}:
      +hnz => fl(st1, hfa, SE.se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hnz), hnt)

def xr.seq.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound, +bdc: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pair: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} &
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bdc, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    Q2(st1)
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  (+hn1, hntb) = pair
  +hr_st : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st1)) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(ar, Lg.St.nregs(st1), SE.se.nat_le_trans(1n+ar, nregs, Lg.St.nregs(st1),
      SE.se.nat_le_trans(1n+ar, Cg.Cg.r.first(ar), nregs, SE.se.nat_le_add_l(6n, 1n+ar), harn), hn1))
  (Lg.St.reg(st1, Cg.Cg.r.st(ar)),
    (Lg.reg.some(st1, Cg.Cg.r.st(ar), hr_st),
      xr.seq.pick(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in,
        st, os, p_args, rs_caller, sp, fs, tc, bd, bdc, s2, Q2, st1, hfa, hntb, k0, fl, {==})))

def xr.seq.t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound, +bdc: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  q1: SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    Q2(st1)
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  (+hfa, hnt) = q1
  xr.seq.t2(x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, bdc, s2, Q2, st1, harn, hfa,
    SE.se.nontail_with_nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bdc, st1, hnt), k0, fl)

# generic: a child's NonTailPost, then s2 on success; fl turns a child failure into Q2
def xr.seq.g(
  cfc: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound, +bdc: SS.Bound,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  h1: SS.Exec(x, bd, R.Funcs(extra), s1, st,
    st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1)),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: Bool.pick(Type, cfc,
    @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bdc, st1) ->
    Q2(st1), Unit)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfc, ar, s1, s2), st, Q2):
  match cfc:
    case False{}:
      SE.se.exec.seq_if(False{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1),
        Q2, h1,
        +st1 => q1 => xr.seq.f(x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, bdc,
          s2, Q2, st1, q1, k0))
    case True{}:
      SE.se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bdc, st1),
        Q2, h1,
        +st1 => q1 => xr.seq.t(x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, bdc,
          s2, Q2, st1, harn, q1, k0, fl))

# the failure function of xr.seq.g for a parent ExprPost (cfc -> cf)

# the child runs under BdShrink(bd, k); s2 and Q2 under bd
def xr.seq.gs(
  cfc: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound, +k: Nat,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  h1: SS.Exec(x, SS.BdShrink(bd, k), R.Funcs(extra), s1, st,
    st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, SS.BdShrink(bd, k), st1)),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, SS.BdShrink(bd, k), st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: Bool.pick(Type, cfc,
    @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, SS.BdShrink(bd, k), st1) ->
    Q2(st1), Unit)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfc, ar, s1, s2), st, Q2):
  xr.seq.g(cfc, x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, SS.BdShrink(bd, k),
    s1, s2, Q2, harn,
    MM.mr.exec.shrink(x, bd, k, R.Funcs(extra), s1, st,
      st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, SS.BdShrink(bd, k), st1),
      st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, SS.BdShrink(bd, k), st1),
      st1 => q => q, h1),
    k0, fl)

# =============================================================================
# Sizes: 4 * size, and the room of a node's children
# =============================================================================

def xr.mul_add(n: Nat, +a: Nat, +b: Nat) -> {Nat.mul(n, Nat.add(a, b)) == Nat.add(Nat.mul(n, a), Nat.mul(n, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p0:
      +p = p0
      +A2 = Nat.mul(p, a)
      +B2 = Nat.mul(p, b)
      Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.mul(p, Nat.add(a, b))), Nat.add(Nat.add(a, b), Nat.add(A2, B2)), Nat.add(Nat.add(a, A2), Nat.add(b, B2)),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z), Nat.mul(p, Nat.add(a, b)), Nat.add(A2, B2), xr.mul_add(p, a, b)),
        Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(A2, B2)), Nat.add(a, Nat.add(b, Nat.add(A2, B2))), Nat.add(Nat.add(a, A2), Nat.add(b, B2)),
          MM.mr.add_assoc(a, b, Nat.add(A2, B2)),
          Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(A2, B2))), Nat.add(a, Nat.add(A2, Nat.add(b, B2))), Nat.add(Nat.add(a, A2), Nat.add(b, B2)),
            Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(A2, B2)), Nat.add(A2, Nat.add(b, B2)), PM.pm.rearr(b, A2, B2)),
            Equal.sym(Nat, Nat.add(Nat.add(a, A2), Nat.add(b, B2)), Nat.add(a, Nat.add(A2, Nat.add(b, B2))), MM.mr.add_assoc(a, A2, Nat.add(b, B2))))))

# a node of size 1 + sa + sb that makes n <= 4 cells: its first child (size sa) runs with n + 4 sb cells kept
def xr.sz.two(+n: Nat, +sa: Nat, +sb: Nat, hn: N.Le(n, 4n)) ->
  N.Le(Nat.add(Nat.add(n, Nat.mul(4n, sb)), Nat.mul(4n, sa)), Nat.mul(4n, 1n+Nat.add(sa, sb))):
  +qa = Nat.mul(4n, sa)
  +qb = Nat.mul(4n, sb)
  +h1 = N.add_mono(n, 4n, Nat.add(qb, qa), Nat.add(qa, qb), hn,
    N.le_rw_r(Nat.add(qb, qa), Nat.add(qb, qa), Nat.add(qa, qb), PM.pm.add_comm(qb, qa), N.le_refl(Nat.add(qb, qa))))
  +h2 = N.le_rw_l(Nat.add(n, Nat.add(qb, qa)), Nat.add(Nat.add(n, qb), qa), Nat.add(4n, Nat.add(qa, qb)),
    Equal.sym(Nat, Nat.add(Nat.add(n, qb), qa), Nat.add(n, Nat.add(qb, qa)), MM.mr.add_assoc(n, qb, qa)), h1)
  +E = Equal.trans(Nat, Nat.add(4n, Nat.add(qa, qb)), Nat.add(4n, Nat.mul(4n, Nat.add(sa, sb))), Nat.mul(4n, 1n+Nat.add(sa, sb)),
    Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.add(qa, qb), Nat.mul(4n, Nat.add(sa, sb)),
      Equal.sym(Nat, Nat.mul(4n, Nat.add(sa, sb)), Nat.add(qa, qb), xr.mul_add(4n, sa, sb))),
    Equal.sym(Nat, Nat.mul(4n, 1n+Nat.add(sa, sb)), Nat.add(4n, Nat.mul(4n, Nat.add(sa, sb))), xr.mul_add(4n, 1n, Nat.add(sa, sb))))
  N.le_rw_r(Nat.add(Nat.add(n, qb), qa), Nat.add(4n, Nat.add(qa, qb)), Nat.mul(4n, 1n+Nat.add(sa, sb)), E, h2)

# the children of a Tup are smaller
def xr.sz.tup_a(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term) -> N.Le(Pg.Term.size(a), Pg.Term.size(Bk.Term.Tup{q, a, b})):
  N.le_succ(Pg.Term.size(a), Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))

def xr.sz.tup_b(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term) -> N.Le(Pg.Term.size(b), Pg.Term.size(Bk.Term.Tup{q, a, b})):
  N.le_succ(Pg.Term.size(b), Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))

def xr.q.mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nat.mul(4n, a), Nat.mul(4n, b)):
  N.mul_mono_r(4n, a, b, h)

# ERoom twice (Unit or an equality in each mode)
def xr.eroom.dup(+L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, e, bd), -G: Type,
  k: SS.ERoom(L, e, bd) -> SS.ERoom(L, e, bd) -> G) -> G:
  match bd h:
    case SS.Bound.any{} _:
      k(Unit{}, Unit{})
    case SS.Bound.fin{_, _, +cap} h0:
      +e0 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap) == True{} : Bool} = h0
      k(e0, e0)

# ERoom for a smaller term
def xr.eroom.sub(+L: List<&2, U32>, +e: Bk.Term, +c: Bk.Term, bd: SS.Bound, her: SS.ERoom(L, e, bd),
  h: N.Le(Pg.Term.size(c), Pg.Term.size(e))) -> SS.ERoom(L, c, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +l = List.length(&2, U32, L)
      +mc = Nat.mul(4n, Pg.Term.size(c))
      +me = Nat.mul(4n, Pg.Term.size(e))
      MeI.me.fromT(Nat.is_le(Nat.add(l, mc), cap), N.le_trans(Nat.add(l, mc), Nat.add(l, me), cap,
        N.add_mono(l, l, mc, me, N.le_refl(l), xr.q.mono(Pg.Term.size(c), Pg.Term.size(e), h)), N.toLe(Nat.add(l, me), cap, her)))

# a child c of Tup{q, c, d}, with n <= 4 cells kept
def xr.sz.ch(+n: Nat, +q: Bk.Quan, +c: Bk.Term, +d: Bk.Term, hn: N.Le(n, 4n)) ->
  N.Le(Nat.add(n, Nat.mul(4n, Pg.Term.size(c))), Nat.mul(4n, Pg.Term.size(Bk.Term.Tup{q, c, d}))):
  +sc = Pg.Term.size(c)
  +sd = Pg.Term.size(d)
  +qc = Nat.mul(4n, sc)
  +qd = Nat.mul(4n, sd)
  N.le_trans(Nat.add(n, qc), Nat.add(Nat.add(n, qd), qc), Nat.mul(4n, 1n+Nat.add(sc, sd)),
    N.add_mono(n, Nat.add(n, qd), qc, qc, N.le_add_r(n, qd), N.le_refl(qc)),
    xr.sz.two(n, sc, sd, hn))

# ERoom three times
def xr.eroom.dup3(+L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, e, bd), -G: Type,
  k: SS.ERoom(L, e, bd) -> SS.ERoom(L, e, bd) -> SS.ERoom(L, e, bd) -> G) -> G:
  match bd h:
    case SS.Bound.any{} _:
      k(Unit{}, Unit{}, Unit{})
    case SS.Bound.fin{_, _, +cap} h0:
      +e0 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap) == True{} : Bool} = h0
      k(e0, e0, e0)

def xr.le14() -> N.Le(1n, 4n):
  N.toLe(1n, 4n, {==})

# from the room of two children: the room kept for the second one, and 1
def xr.sz.k1(+ka: Nat, +qa: Nat, +m: Nat, +h: N.Le(Nat.add(ka, qa), m)) -> N.Le(ka, m):
  N.le_trans(ka, Nat.add(ka, qa), m, N.le_add_r(ka, qa), h)

def xr.sz.n1(+qb: Nat, +m: Nat, +h: N.Le(Nat.add(1n, qb), m)) -> N.Le(1n, m):
  N.le_trans(1n, Nat.add(1n, qb), m, N.le_add_r(1n, qb), h)

# the two children a and b of a Con cell term
def xr.sz.con(+a: Bk.Term, +b: Bk.Term, +la: Bk.Term, +lu: Bk.Term) ->
  N.Le(Nat.add(Nat.add(1n, Nat.mul(4n, Pg.Term.size(b))), Nat.mul(4n, Pg.Term.size(a))),
    Nat.mul(4n, Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, la, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, lu}}}))):
  +sa = Pg.Term.size(a)
  +sb = Pg.Term.size(b)
  +t : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, b, lu}
  +r : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, a, t}
  +st = Pg.Term.size(t)
  +hb = N.add_mono(1n, 1n, Nat.mul(4n, sb), Nat.mul(4n, st), N.le_refl(1n), xr.q.mono(sb, st, xr.sz.tup_a(Bk.Quan.Q1{}, b, lu)))
  +h1 = N.add_mono(Nat.add(1n, Nat.mul(4n, sb)), Nat.add(1n, Nat.mul(4n, st)), Nat.mul(4n, sa), Nat.mul(4n, sa), hb, N.le_refl(Nat.mul(4n, sa)))
  +h2 = N.le_trans(Nat.add(Nat.add(1n, Nat.mul(4n, sb)), Nat.mul(4n, sa)), Nat.add(Nat.add(1n, Nat.mul(4n, st)), Nat.mul(4n, sa)),
    Nat.mul(4n, Pg.Term.size(r)), h1, xr.sz.two(1n, sa, st, xr.le14()))
  N.le_trans(Nat.add(Nat.add(1n, Nat.mul(4n, sb)), Nat.mul(4n, sa)), Nat.mul(4n, Pg.Term.size(r)),
    Nat.mul(4n, Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, la, r})), h2,
    xr.q.mono(Pg.Term.size(r), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, la, r}), xr.sz.tup_b(Bk.Quan.Q1{}, la, r)))

# ERoom four times
def xr.eroom.dup4(+L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, e, bd), -G: Type,
  k: SS.ERoom(L, e, bd) -> SS.ERoom(L, e, bd) -> SS.ERoom(L, e, bd) -> SS.ERoom(L, e, bd) -> G) -> G:
  match bd h:
    case SS.Bound.any{} _:
      k(Unit{}, Unit{}, Unit{}, Unit{})
    case SS.Bound.fin{_, _, +cap} h0:
      +e0 : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap) == True{} : Bool} = h0
      k(e0, e0, e0, e0)

# the child n of a Succ term, with 2 cells kept
def xr.sz.succ(+n: Bk.Term, +ls: Bk.Term, +lu: Bk.Term) ->
  N.Le(Nat.add(2n, Nat.mul(4n, Pg.Term.size(n))), Nat.mul(4n, Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, ls, Bk.Term.Tup{Bk.Quan.Q1{}, n, lu}}))):
  +r : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, n, lu}
  N.le_trans(Nat.add(2n, Nat.mul(4n, Pg.Term.size(n))), Nat.mul(4n, Pg.Term.size(r)),
    Nat.mul(4n, Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, ls, r})),
    xr.sz.ch(2n, Bk.Quan.Q1{}, n, lu, N.toLe(2n, 4n, {==})),
    xr.q.mono(Pg.Term.size(r), Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, ls, r}), xr.sz.tup_b(Bk.Quan.Q1{}, ls, r)))

def xr.sz.n2(+q: Nat, +m: Nat, +h: N.Le(Nat.add(2n, q), m)) -> N.Le(2n, m):
  N.le_trans(2n, Nat.add(2n, q), m, N.le_add_r(2n, q), h)

# room for ar <= 4 new cells from a node's ERoom (each node has 4 cells of room)
def xr.bdroom.ar(+x: Hp.Cx, +ar: Nat, +L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound,
  +h4: {Nat.is_le(ar, 4n) == True{} : Bool}, her: SS.ERoom(L, e, bd)) -> SE.BdRoom(x, ar, L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +l = List.length(&2, U32, L)
      +m4 = Nat.mul(4n, Pg.Term.size(e))
      +h1 : N.Le(ar, m4) = N.le_trans(ar, 4n, m4, N.toLe(ar, 4n, h4), N.mul_mono_r(4n, 1n, Pg.Term.size(e), SP.sp.tm_size_pos(e)))
      +h2 : N.Le(Nat.add(ar, l), Nat.add(m4, l)) = N.add_mono(ar, m4, l, l, h1, N.le_refl(l))
      +h3 : N.Le(Nat.add(m4, l), cap) = (%SE.se.nat_add_comm(l, m4) : N.Le(_, cap); N.toLe(Nat.add(l, m4), cap, her))
      MeI.me.fromT(Nat.is_le(Nat.add(ar, l), cap), N.le_trans(Nat.add(ar, l), Nat.add(m4, l), cap, h2, h3))

# the arity bound ar <= 4 of the context (SS.CtxOk), with the context fact given back
def xr.ctx.ar4(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  hctx: SS.CtxOk(x, meta, extra, m, ctx)) ->
  {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool} & SS.CtxOk(x, meta, extra, m, ctx):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (+body, p1) = hctx
      (hd, p2) = p1
      (+hb, p3) = p2
      +a1 = Nat.is_ge(ar, 1n)
      +a2 = Nat.is_le(ar, 4n)
      +a3 = U32.is_lt(qm, 16)
      +a4 = Cg.Cg.takes_term(body)
      +a5 = U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk))
      +hok = K.bool.and_l(Nat.is_ge(ar, 1n) && Nat.is_le(ar, 4n) && U32.is_lt(qm, 16) && Cg.Cg.takes_term(body) && U32.is_eq(sat, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), sk)), SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, sat, body), hb)
      +h4 = K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, hok))))
      (h4, (body, (hd, (hb, p3))))

def xr.op.ar4.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  hi: SE.IncSS(extra), hd: SE.DecSS(extra), hm: SE.MakeSS(extra),
  p: {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool} & SS.CtxOk(x, meta, extra, m, ctx)) ->
  {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool} & (SE.IncSS(extra) & SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, ctx)):
  (+h4, hc2) = p
  (h4, (hi, (hd, (hm, hc2))))

# the arity bound from sx.Op (written out, since this file does not import sem_expr_main)
def xr.op.ar4(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  hop: SE.IncSS(extra) & SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, ctx)) ->
  {Nat.is_le(Cg.Cg.ctx.arity(ctx), 4n) == True{} : Bool} & (SE.IncSS(extra) & SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, ctx)):
  (hi, q1) = hop
  (hd, q2) = q1
  (hm, hc) = q2
  xr.op.ar4.k(x, meta, extra, m, ctx, hi, hd, hm, xr.ctx.ar4(x, meta, extra, m, ctx, hc))
