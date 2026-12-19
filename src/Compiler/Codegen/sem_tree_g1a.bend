# tree helper treeG1a: Cg.tree's bind cases (copies of stm.case.* statements)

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
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_tree_main.bend as STM
import ./sem_bit_root.bend as SBR
import ./sem_tree_g3p.bend as G3P
import ./sem_img_root.bend as SIR
import ./sem_tree_g5s.bend as SG
import ./sem_tree_exit.bend as STX
import ./sem_tree_eval.bend as STE
import ../Machine/routines/prims.bend as RP
import ./sem_subst.bend as SSB
import ./sem_tree_mk.bend as TMK
import ./sem_tree_let.bend as TL
import ./sem_expr_ops2.bend as OP2


# Lemmas
# ------

def tg1a.lvo_lam(es: List<&2, SS.EnvItem>, +q: Bk.Quan, +b: Bk.Term, +d: Nat) ->
  {SS.LiveVarsOk(es, Bk.Term.Lam{q, b}, d) == SS.LiveVarsOk(es, b, 1n+d) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, live, _}, +rest}:
      Equal.cong(Bool, Bool, z => (live || Bool.not(Cg.Cg.free_in(b, 1n+d))) && z,
        SS.LiveVarsOk(rest, Bk.Term.Lam{q, b}, 1n+d), SS.LiveVarsOk(rest, b, 2n+d), tg1a.lvo_lam(rest, q, b, 1n+d))

def tg1a.mul_le(+n: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(n, a), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      SE.se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, tg1a.mul_le(p, a, b, h))

# ERoom for a smaller term
def tg1a.eroom_le(+L: List<&2, U32>, +t: Bk.Term, +b: Bk.Term, bd: SS.Bound,
  +hs: {Nat.is_le(Pg.Term.size(b), Pg.Term.size(t)) == True{} : Bool},
  h: SS.ERoom(L, t, bd)) -> SS.ERoom(L, b, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      SE.se.nat_le_trans(Nat.add(n, Nat.mul(4n, Pg.Term.size(b))), Nat.add(n, Nat.mul(4n, Pg.Term.size(t))), cap,
        SE.se.nat_le_add_both(n, n, Nat.mul(4n, Pg.Term.size(b)), Nat.mul(4n, Pg.Term.size(t)), SE.se.nat_le_refl(n),
          tg1a.mul_le(4n, Pg.Term.size(b), Pg.Term.size(t), hs)), h)

def tg1a.eroom_lam(+L: List<&2, U32>, +q: Bk.Quan, +b: Bk.Term, bd: SS.Bound,
  h: SS.ERoom(L, Bk.Term.Lam{q, b}, bd)) -> SS.ERoom(L, b, bd):
  tg1a.eroom_le(L, Bk.Term.Lam{q, b}, b, bd,
    SE.se.nat_le_succ_r(Pg.Term.size(b), Pg.Term.size(b), SE.se.nat_le_refl(Pg.Term.size(b))), h)

def tg1a.hd(xs: List<&2, Cg.Cg.Scrut>) -> Cg.Cg.Scrut:
  match xs:
    case Nil{}:
      Cg.Cg.Scrut.unit{}
    case Con{h, _}:
      h

def tg1a.tl(xs: List<&2, Cg.Cg.Scrut>) -> List<&2, Cg.Cg.Scrut>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def tg1a.is_nil(xs: List<&2, Cg.Cg.Scrut>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the scrutinee items of a node whose scrutinees are Con{s, scruts}
def tg1a.Sh(+ss: List<&2, STM.STM.Sc>, +s: Cg.Cg.Scrut, +scruts: List<&2, Cg.Cg.Scrut>) -> Type:
  &q2:Bk.Quan -> &v:Bk.Term -> &ss2:List<&2, STM.STM.Sc> ->
    {ss == Con{STM.STM.Sc{s, q2, v}, ss2} : List<&2, STM.STM.Sc>} & {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>}

def tg1a.sh(ss: List<&2, STM.STM.Sc>, +s: Cg.Cg.Scrut, +scruts: List<&2, Cg.Cg.Scrut>,
  +e: {STM.stm.scs(ss) == Con{s, scruts} : List<&2, Cg.Cg.Scrut>}) -> tg1a.Sh(ss, s, scruts):
  match ss:
    case Nil{}:
      K.bool.tf(tg1a.Sh(Nil{}, s, scruts),
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg1a.is_nil(z), Nil{}, Con{s, scruts}, e))
    case Con{STM.STM.Sc{+s1, +q2, +v}, +ss2}:
      +e1 : {s1 == s : Cg.Cg.Scrut} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, Cg.Cg.Scrut, z => tg1a.hd(z), Con{s1, STM.stm.scs(ss2)}, Con{s, scruts}, e)
      +e2 : {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg1a.tl(z), Con{s1, STM.stm.scs(ss2)}, Con{s, scruts}, e)
      +e3 = Equal.cong(Cg.Cg.Scrut, List<&2, STM.STM.Sc>, z => Con{STM.STM.Sc{z, q2, v}, ss2}, s1, s, e1)
      (q2, (v, (ss2, (e3, e2))))

# rebuild ExprPre from its parts
def tg1a.ep_mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +g1: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +g2: {Nat.is_le(nr, nregs) == True{} : Bool},
  +g3: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +g4: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool},
  +g5: {SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +g6: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +g7: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +g8: {SS.EnvOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, es) == True{} : Bool},
  +g9: {SS.CgH(x, meta, nregs, st, L,
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
      sp, fs, []) == True{} : Bool}
) -> {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      +c1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
      +c2 = Nat.is_le(nr, nregs)
      +c3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +c4 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +c5 = SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg})
      +c6 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +c7 = SS.OwnedOk(ar, nr, os)
      +c8 = SS.EnvOk(x, meta, ar, nr, st, L, es)
      +c9 = SS.CgH(x, meta, nregs, st, L,
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
        sp, fs, [])
      K.bool.and_i(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9,
        K.bool.and_i(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8,
          K.bool.and_i(c1 && c2 && c3 && c4 && c5 && c6, c7,
            K.bool.and_i(c1 && c2 && c3 && c4 && c5, c6,
              K.bool.and_i(c1 && c2 && c3 && c4, c5,
                K.bool.and_i(c1 && c2 && c3, c4,
                  K.bool.and_i(c1 && c2, c3, K.bool.and_i(c1, c2, g1, g2), g3), g4), g5), g6), g7), g8), g9)

# the Sg of a bind node's body
def tg1a.sg_lam0(+q: Bk.Quan, +b: Bk.Term, +s: Nat, +ps: List<&2, El.Arg>,
  +h: {SG.tg5.Sg(Bk.Term.Lam{q, b}, 1n+s, ps) == True{} : Bool}) -> {SG.tg5.Sg(b, s, ps) == True{} : Bool}:
  +ef = SG.tg5.Ef(b, s)
  +sg1 = SG.tg5.Sg1(b, s, ps)
  +lq = El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n))
  RP.pr.or_elim(lq && ef, lq && (ef || sg1), {ef || sg1 == True{} : Bool}, h,
    h1 => K.bool.or_l(ef, sg1, K.bool.and_r(lq, ef, h1)),
    h2 => K.bool.and_r(lq, ef || sg1, h2))

def tg1a.sg_lam(+q: Bk.Quan, +b: Bk.Term, +s: Nat, +ps: List<&2, El.Arg>, +P: Bool,
  +h: {SG.tg5.Sg(Bk.Term.Lam{q, b}, 1n+s, ps) || P == True{} : Bool}) -> {SG.tg5.Sg(b, s, ps) || P == True{} : Bool}:
  RP.pr.or_elim(SG.tg5.Sg(Bk.Term.Lam{q, b}, 1n+s, ps), P, {SG.tg5.Sg(b, s, ps) || P == True{} : Bool}, h,
    h1 => K.bool.or_l(SG.tg5.Sg(b, s, ps), P, tg1a.sg_lam0(q, b, s, ps, h1)),
    h2 => K.bool.or_r(SG.tg5.Sg(b, s, ps), P, h2))

# rebuild a node's Pre from its parts
def tg1a.pre_mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  +he: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hmr: {Nat.is_le(mr, nregs) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) == True{} : Bool},
  +him: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hrm: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  +hss: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hlv: {(SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), t) == True{} : Bool},
  +hsg: {SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hsr: {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}
) -> {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +e = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +q2 = Nat.is_le(mr, nregs)
  +q3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st))
  +q4 = U32.is_le(307, Hp.Cx.im(x))
  +q5 = SX.sx.Room(os, ar, rs_caller, nregs, nr)
  +q6 = SS.MemOk(x, st, st, L, bd)
  +q7 = SX.sx.VmF(x, meta, st)
  +p1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +h1 : {p1 == True{} : Bool} =
    K.bool.and_i(e && q2 && q3 && q4 && q5 && q6, q7,
      K.bool.and_i(e && q2 && q3 && q4 && q5, q6,
        K.bool.and_i(e && q2 && q3 && q4, q5,
          K.bool.and_i(e && q2 && q3, q4,
            K.bool.and_i(e && q2, q3, K.bool.and_i(e, q2, he, hmr), hag), him), hrm), hmem), hvm)
  +p6 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6, p7, K.bool.and_i(p1 && p2 && p3 && p4 && p5, p6, K.bool.and_i(p1 && p2 && p3 && p4, p5,
    K.bool.and_i(p1 && p2 && p3, p4,
      K.bool.and_i(p1 && p2, p3, K.bool.and_i(p1, p2, h1, hss), hnp), hlv), hnm), hsg), hsr)

def tg1a.lv_head(q: Bk.Quan, q2: Bk.Quan, +X: Bool,
  +h: {El.Quan.lives_as(q, q2) && (El.Quan.live(q) || X) == True{} : Bool}) ->
  {El.Quan.live(q2) || X == True{} : Bool}:
  match q q2:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      h
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({True{} == True{} : Bool}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({True{} == True{} : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({X == True{} : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({X == True{} : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def tg1a.fits_nq2(q: Bk.Quan, +v: Bk.Term, +h: {U32.is_eq(Mc.Img.quan(q), 2) == False{} : Bool}) ->
  {El.Quan.fits(q, v) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      K.bool.tf({El.Quan.fits(Bk.Quan.Q2{}, v) == True{} : Bool}, h)

# a cell in L or in the image is a cell of the state
def tg1a.in_is_cell(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +room = SS.Room(x, meta, nregs, st, L)
  +cnt = Hp.Cnt(Lg.St.cells(st), L, rs)
  +clo = Hp.Clo(x, st, L)
  +rts = SS.Rts(rs, x, meta, st)
  +frs = SS.Frs(fs, x, meta, st, sp)
  +chs = SS.Chs([], x, meta, st)
  +cov = SS.Cov(x, st, L, rs, sp, fs, [])
  +h1 = K.bool.and_l(room && cnt && clo && rts && frs && chs, cov, hh)
  +h2 = K.bool.and_l(room && cnt && clo && rts && frs, chs, h1)
  +h3 = K.bool.and_l(room && cnt && clo && rts, frs, h2)
  +h4 = K.bool.and_l(room && cnt && clo, rts, h3)
  +h5 = K.bool.and_l(room && cnt, clo, h4)
  +h6 = K.bool.and_l(room, cnt, h5)
  +hp = K.bool.and_l(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h6)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h6)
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
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +efi : {Hp.Cx.fi(x) == Lg.St.first(st) : U32} = SE.se.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(f1 && f2, f3, g3))
  +eim : {Hp.Cx.im(x) == Lg.St.image(st) : U32} = SE.se.fix_im(x, meta, nregs, st, hfix)
  RP.pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hin,
    hmL =>
      RP.pr.part_elim(Hp.V.free(st), x, st, L, {Lg.St.is_cell(st, c) == True{} : Bool}, hp,
        F => efree => hnd => hown => hlen => (
          +ho = RP.pr.all_own_mem(List.append(&2, U32, L, F), x, st, c, hown, RP.pr.mem_app_l(L, F, c, hmL))
          +k1 = Equal.trans(Bool, U32.is_le(Lg.St.first(st), c), U32.is_le(Hp.Cx.fi(x), c), True{},
            Equal.cong(U32, Bool, z => U32.is_le(z, c), Lg.St.first(st), Hp.Cx.fi(x),
              Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), efi)),
            K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho))
          +k2 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
          K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
            U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
            K.bool.and_i(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), k1, k2)))),
    himg => (
      +h12 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
      +k1 = K.bool.and_l(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h12)
      +k2 = Equal.trans(Bool, U32.is_le(c, Lg.St.image(st)), U32.is_le(c, Hp.Cx.im(x)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(c, z), Lg.St.image(st), Hp.Cx.im(x),
          Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), eim)),
        K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h12))
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st)), k1, k2))))

def tg1a.eval_flag(+st: Cr.Cir.State, +rv: Nat, +c: U32,
  +hr: {Lg.Reg(st, rv) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.flag(Mc.M.g(rv), Mc.F.data()), st) ==
    Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, Mc.F.data()))} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Lg.Reg(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, rv), Some{c}, hr) :
        {Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{},
          Cr.Cir.eval.field(0n, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}),
          Some{Mc.F.data()}), Some{0}) ==
          Some{Bool.to_u32(Hp.Fl(cells, c, Mc.F.data()))} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hi) :
        {Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{},
          Cr.Cir.eval.field.if(_, 0n, cells, c), Some{Mc.F.data()}), Some{0}) ==
          Some{Bool.to_u32(Hp.Fl(cells, c, Mc.F.data()))} : Maybe<&2, U32>}
      {==}

# TreePost of a stuck exit (code 3), any uses_loop
def tg1a.stuck_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +st2: Cr.Cir.State,
  stk: SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(sk, p_args)),
  h: STX.stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2)) ->
  ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  (+hf, r1) = h
  (+e3, hl) = r1
  (+L2, hb) = hl
  (hf, (%Equal.sym(U32, Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3, e3) :
    ST.TreePost.of(U32.to_nat(_), x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2);
    (L2, (hb, stk))))

def tg1a.stuck_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  +e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}, h: SS.Eval.stuck(ds, u)) -> SS.Eval.stuck(ds, t):
  (+k, r1) = h
  (+v, r2) = r1
  (+es, r3) = r2
  (1n+k, (v, ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.run(k, ds, _) == Some{v} : Maybe<Bk.Term>}; es), r3)))

def tg1a.stuck_of(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  r1: Maybe<Maybe<Bk.Term>>, +e: {El.Eval.walk(sbody, Nil{}, p_args) == r1 : Maybe<Maybe<Bk.Term>>},
  h: STM.stm.Rch1(ds, r1, None{})) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match r1:
    case None{}:
      Empty.absurd(SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)), h)
    case Some{None{}}:
      Empty.absurd(SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)), h)
    case Some{Some{+u1}}:
      tg1a.stuck_step(ds, SS.CallTerm(sk, p_args), u1, STE.ste.call_step(ds, sk, n, T, sbody, o, p_args, u1, hg, hv, e), h)

# the def body's walk reaches no walk: the call is stuck
def tg1a.stk_none(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  hw: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{})) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match hw:
    case Inl{+e}:
      +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
      STE.ste.call_stuck(ds, sk, n, T, sbody, o, p_args, hg, hv,
        Equal.sym(Maybe<Maybe<Bk.Term>>, None{}, El.Eval.walk(sbody, Nil{}, p_args), e))
    case Inr{r}:
      +hamm = K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
      tg1a.stuck_of(ds, sk, n, T, sbody, o, p_args, hg, hv, El.Eval.walk(sbody, Nil{}, p_args), {==}, r)

# U32 minus 0
def tg1a.word_sub0(k: Nat, w: Word(k)) -> {Word.adc(k, w, Word.zero(k), True{}, True{}) == w : Word(k)}:
  match k:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, r, Word.zero(p), True{}, True{}), r, tg1a.word_sub0(p, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, r, Word.zero(p), True{}, True{}), r, tg1a.word_sub0(p, r))

def tg1a.u32_sub0(a: U32) -> {U32.sub(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, Word.zero(32n), True{}, True{}), w, tg1a.word_sub0(32n, w))

# a nat is data
def tg1a.fits_nat(q: Bk.Quan, +v: Bk.Term, +n: Bk.Term, +ev: {v == n : Bk.Term},
  +hd: {El.Term.is_data(n) == True{} : Bool}) -> {El.Quan.fits(q, v) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      (%Equal.sym(Bk.Term, v, n, ev) : {El.Term.is_data(_) == True{} : Bool}; hd)

# a && False is False
def tg1a.and_ff(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# the walk reaches no walk: the call is stuck
def tg1a.stk_ctx(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +p_args: List<&2, El.Arg>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  hw: STM.stm.Rch(Hp.Cx.ds(x), El.Eval.walk(sbody, Nil{}, p_args), None{})) ->
  SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)):
  match fx:
    case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _}:
      tg1a.stk_none(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), fn, fT, sbody, fo, Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, hdef, hpo, hw)

# =============================================================================
# The child of a bind node: its LV conjunct, its HeadOk-or-Ef, its walk premise
# =============================================================================

def tg1a.Kid(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +fl: Bool, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>) -> Type:
  {(SS.LiveVarsOk(Con{SS.EnvItem{r, fl, v}, es}, body, 0n) && STM.stm.ScVals(ds, ss2)) || SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} &
    ({STM.stm.AllLive(ss2) || SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} & STM.stm.W2(ds, body, Con{SS.EnvItem{r, fl, v}, es}, ss2, next_p, p_args, sbody, sk))


def tg1a.g2.unsome(m: Maybe<Bk.Term>, +d: Bk.Term) -> Bk.Term:
  match m:
    case Some{u}:
      u
    case None{}:
      d

def tg1a.g2.is_some(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def tg1a.g2.run_snoc(k: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +b: Bk.Term, +c: Bk.Term,
  +h: {El.Eval.run(k, ds, r) == Some{b} : Maybe<Bk.Term>},
  +e: {El.Eval.step(ds, b) == Some{c} : Maybe<Bk.Term>}) -> {El.Eval.run(1n+k, ds, r) == Some{c} : Maybe<Bk.Term>}:
  match k r:
    case 0n Some{+t}:
      +et = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => tg1a.g2.unsome(z, t), Some{t}, Some{b}, h)
      (%Equal.sym(Bk.Term, t, b, et) : {El.Eval.step(ds, _) == Some{c} : Maybe<Bk.Term>}; e)
    case 0n None{}:
      K.bool.ff({El.Eval.run(1n, ds, None{}) == Some{c} : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => tg1a.g2.is_some(z), None{}, Some{b}, h))
    case 1n+m None{}:
      K.bool.ff({El.Eval.run(2n+m, ds, None{}) == Some{c} : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => tg1a.g2.is_some(z), None{}, Some{b}, h))
    case 1n+m Some{+t}:
      tg1a.g2.run_snoc(m, ds, El.Eval.step(ds, t), b, c, h, e)

def tg1a.g2.steps_snoc(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, h: Pr.Steps(ds, a, b),
  +e: {El.Eval.step(ds, b) == Some{c} : Maybe<Bk.Term>}) -> Pr.Steps(ds, a, c):
  (+k, hk) = h
  +hr : {El.Eval.run(2n+k, ds, Some{a}) == Some{c} : Maybe<Bk.Term>} = tg1a.g2.run_snoc(1n+k, ds, Some{a}, b, c, hk, e)
  (1n+k, hr)

# the Lam redex steps when binds holds and a live arg is a value
def tg1a.step_lam(+ds: List<&2, Bk.Def>, q2: Bk.Quan, +q: Bk.Quan, +b: Bk.Term, +v: Bk.Term,
  +hbd: {El.Quan.binds(q, q2, v) == True{} : Bool},
  +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q2, Bk.Term.Lam{q, b}, v}) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>}:
  match q2:
    case Bk.Quan.Q0{}:
      (%Equal.sym(Bool, El.Quan.binds(q, Bk.Quan.Q0{}, v), True{}, hbd) :
        {El.Eval.redex.if(_, El.Term.inst(b, v)) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>}; {==})
    case Bk.Quan.Q1{}:
      +hns = ST.st.vals_no_step(ds, v, hv)
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, hns) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, _, El.Eval.vals(ds, v, False{}),
          El.Eval.redex(ds, Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v)) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
          {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, None{}, _,
            El.Eval.redex(ds, Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v)) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Quan.binds(q, Bk.Quan.Q1{}, v), True{}, hbd) :
            {El.Eval.redex.if(_, El.Term.inst(b, v)) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>}; {==})))
    case Bk.Quan.Q2{}:
      +hns = ST.st.vals_no_step(ds, v, hv)
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, hns) :
        {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, _, El.Eval.vals(ds, v, False{}),
          El.Eval.redex(ds, Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v)) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
          {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, None{}, _,
            El.Eval.redex(ds, Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v)) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Quan.binds(q, Bk.Quan.Q2{}, v), True{}, hbd) :
            {El.Eval.redex.if(_, El.Term.inst(b, v)) == Some{El.Term.inst(b, v)} : Maybe<Bk.Term>}; {==})))

# the Lam redex is stuck when binds fails
def tg1a.step_lam_ff(+ds: List<&2, Bk.Def>, q2: Bk.Quan, +q: Bk.Quan, +b: Bk.Term, +v: Bk.Term,
  +hbf: {El.Quan.binds(q, q2, v) == False{} : Bool},
  +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q2, Bk.Term.Lam{q, b}, v}) == None{} : Maybe<Bk.Term>}:
  match q2:
    case Bk.Quan.Q0{}:
      (%Equal.sym(Bool, El.Quan.binds(q, Bk.Quan.Q0{}, v), False{}, hbf) :
        {El.Eval.redex.if(_, El.Term.inst(b, v)) == None{} : Maybe<Bk.Term>}; {==})
    case Bk.Quan.Q1{}:
      +hns = ST.st.vals_no_step(ds, v, hv)
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, hns) :
        {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, _, El.Eval.vals(ds, v, False{}),
          El.Eval.redex(ds, Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v)) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
          {El.Eval.step.app(Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, None{}, _,
            El.Eval.redex(ds, Bk.Quan.Q1{}, Bk.Term.Lam{q, b}, v)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Quan.binds(q, Bk.Quan.Q1{}, v), False{}, hbf) :
            {El.Eval.redex.if(_, El.Term.inst(b, v)) == None{} : Maybe<Bk.Term>}; {==})))
    case Bk.Quan.Q2{}:
      +hns = ST.st.vals_no_step(ds, v, hv)
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, hns) :
        {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, _, El.Eval.vals(ds, v, False{}),
          El.Eval.redex(ds, Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v)) == None{} : Maybe<Bk.Term>};
        (%Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hv) :
          {El.Eval.step.app(Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v, None{}, True{}, True{}, None{}, _,
            El.Eval.redex(ds, Bk.Quan.Q2{}, Bk.Term.Lam{q, b}, v)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Quan.binds(q, Bk.Quan.Q2{}, v), False{}, hbf) :
            {El.Eval.redex.if(_, El.Term.inst(b, v)) == None{} : Maybe<Bk.Term>}; {==})))

# steps to a stuck term: stuck
def tg1a.stuck_comp(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +t: Bk.Term, f: Pr.Steps(ds, ct, t), hs: SS.Eval.stuck(ds, t)) -> SS.Eval.stuck(ds, ct):
  (+n, en) = f
  (+k, p1) = hs
  (+u, p2) = p1
  (+hk, p3) = p2
  (Nat.add(1n+n, k), (u, (ST.st.eval_steps_add(1n+n, k, ds, ct, t, u, en, hk), p3)))

# the Lam redex on the head scrutinee takes Fwd to the child
def tg1a.fwd.lam(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +fl: Bool, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hbd: {El.Quan.binds(q, q2, v) == True{} : Bool}, +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}, f: STM.stm.Fwd(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sk)) -> STM.stm.Fwd(ds, body, Con{SS.EnvItem{r, fl, v}, es}, ss2, next_p, p_args, sk):
  +E = SS.EnvItems.terms(es)
  +rest = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
  +b1 = El.Term.subst(body, E, 1n)
  +h0 : Bk.Term = Bk.Term.App{q2, Bk.Term.Lam{q, b1}, v}
  +e1 = tg1a.step_lam(ds, q2, q, b1, v, hbd, hv)
  +e2 = SE.se.step.spine_head(rest, ds, h0, El.Term.inst(b1, v), e1)
  +e3 : {El.Eval.step(ds, El.Term.spine(rest, h0)) == Some{El.Term.spine(rest, El.Term.subst(body, Con{v, E}, 0n))} : Maybe<Bk.Term>} =
    (%SSB.ssb.inst_subst(body, v, E) : {El.Eval.step(ds, El.Term.spine(rest, h0)) == Some{El.Term.spine(rest, _)} : Maybe<Bk.Term>}; e2)
  tg1a.g2.steps_snoc(ds, SS.CallTerm(sk, p_args), El.Term.spine(rest, h0), El.Term.spine(rest, El.Term.subst(body, Con{v, E}, 0n)), f, e3)

# OPEN: the Lam redex fails (binds is False): Eval is stuck
def tg1a.fwd.ff(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hbf: {El.Quan.lives_as(q, q2) && El.Quan.fits(q, v) == False{} : Bool}, +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}, f: STM.stm.Fwd(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sk)) ->
  SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  +E = SS.EnvItems.terms(es)
  +rest = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
  +b1 = El.Term.subst(body, E, 1n)
  +h0 : Bk.Term = Bk.Term.App{q2, Bk.Term.Lam{q, b1}, v}
  +hns = tg1a.step_lam_ff(ds, q2, q, b1, v, hbf, hv)
  +hnv : {El.Eval.vals(ds, h0, False{}) == False{} : Bool} =
    tg1a.and_ff(El.Eval.vals(ds, Bk.Term.Lam{q, b1}, True{}) && (Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{})))
  tg1a.stuck_comp(ds, SS.CallTerm(sk, p_args), El.Term.spine(rest, h0), f,
    SE.se.stuck.spine_head(rest, ds, h0, {(0n, (h0, ({==}, (hnv, hns)))) : SS.Eval.stuck(ds, h0)}))

# binds is False: the node's W or Fwd gives stuck
def tg1a.wf_ff(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hbf: {El.Quan.lives_as(q, q2) && El.Quan.fits(q, v) == False{} : Bool}, +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)), wf: Or(STM.stm.W(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sk))) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match wf:
    case Inl{w}:
      +E = SS.EnvItems.terms(es)
      +rest = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
      stkf((%hbf : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk.if(_, El.Eval.walk(body, Con{v, E}, rest))); w))
    case Inr{f}:
      tg1a.fwd.ff(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hbf, hv, f)

# binds is True: the node's W or Fwd gives the child's
def tg1a.wf_tt(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +fl: Bool, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hbd: {El.Quan.binds(q, q2, v) == True{} : Bool}, +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool}, wf: Or(STM.stm.W(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sk))) -> Or(STM.stm.W(ds, body, Con{SS.EnvItem{r, fl, v}, es}, ss2, next_p, p_args, sbody), STM.stm.Fwd(ds, body, Con{SS.EnvItem{r, fl, v}, es}, ss2, next_p, p_args, sk)):
  match wf:
    case Inl{w}:
      +E = SS.EnvItems.terms(es)
      +rest = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
      Inl{(%hbd : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk.if(_, El.Eval.walk(body, Con{v, E}, rest))); w)}
    case Inr{f}:
      Inr{tg1a.fwd.lam(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, fl, s, es, ss2, hbd, hv, f)}

# the binder is live or unused, from either side of hhd
def tg1a.hhd_lq(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool}) -> {El.Quan.live(q) || Bool.not(Cg.Cg.free_in(body, 0n)) == True{} : Bool}:
  +X = Bool.not(Cg.Cg.free_in(body, 0n))
  +la = El.Quan.lives_as(q, q2)
  +lq = El.Quan.live(q) || X
  +al = STM.stm.AllLive(ss2)
  RP.pr.or_elim((la && lq) && al, lq && SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), {lq == True{} : Bool}, hhd,
    h1 => K.bool.and_r(la, lq, K.bool.and_l(la && lq, al, h1)),
    h2 => K.bool.and_l(lq, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), h2))

# the child's HeadOk-or-Ef
def tg1a.hhd_kid(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool}) -> {STM.stm.AllLive(ss2) || SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool}:
  +X = Bool.not(Cg.Cg.free_in(body, 0n))
  +la = El.Quan.lives_as(q, q2)
  +lq = El.Quan.live(q) || X
  +al = STM.stm.AllLive(ss2)
  RP.pr.or_elim((la && lq) && al, lq && SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), {al || SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool}, hhd,
    h1 => K.bool.or_l(al, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), K.bool.and_r(la && lq, al, h1)),
    h2 => K.bool.or_r(al, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), K.bool.and_r(lq, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), h2)))

# a dead-head bind (lives_as False) is on the Ef side of hhd
def tg1a.hhd_ef(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>, +hla: {El.Quan.lives_as(q, q2) == False{} : Bool}, +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool}) -> {SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool}:
  +X = Bool.not(Cg.Cg.free_in(body, 0n))
  +la = El.Quan.lives_as(q, q2)
  +lq = El.Quan.live(q) || X
  +al = STM.stm.AllLive(ss2)
  RP.pr.or_elim((la && lq) && al, lq && SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), {SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool}, hhd,
    h1 => K.bool.tf({SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool}, Equal.trans(Bool, True{}, la, False{}, Equal.sym(Bool, la, True{}, K.bool.and_l(la, lq, K.bool.and_l(la && lq, al, h1))), hla)),
    h2 => K.bool.and_r(lq, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), h2))

# the child, on the non-stuck side of the node's W2 (la = lives_as(q, q2))
def tg1a.kid.i(la: Bool, +ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +ela: {El.Quan.lives_as(q, q2) == la : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool},
  +hl: {SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{s, q2, v}, ss2}) == True{} : Bool},
  +hfit: {El.Quan.fits(q, v) == True{} : Bool},
  +hv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  wf: Or(STM.stm.W(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sk))) -> tg1a.Kid(ds, sk, sbody, p_args, next_p, q2, v, body, r, El.Quan.live(q2), es, ss2):
  match la:
    case True{}:
      +X = Bool.not(Cg.Cg.free_in(body, 0n))
      +lq2 = El.Quan.live(q2)
      +lvc = SS.LiveVarsOk(Con{SS.EnvItem{r, El.Quan.live(q2), v}, es}, body, 0n)
      +sv1 = STM.stm.ScVal1(ds, s, q2, v)
      +sv2 = STM.stm.ScVals(ds, ss2)
      +hsv2 = K.bool.and_r(sv1, sv2, K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n), STM.stm.ScVals(ds, Con{STM.STM.Sc{s, q2, v}, ss2}), hl))
      +hlv1 : {SS.LiveVarsOk(es, body, 1n) == True{} : Bool} =
        (%tg1a.lvo_lam(es, q, body, 0n) : {_ == True{} : Bool}; K.bool.and_l(SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n), STM.stm.ScVals(ds, Con{STM.STM.Sc{s, q2, v}, ss2}), hl))
      +hlq = tg1a.hhd_lq(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hhd)
      +hlq2 = tg1a.lv_head(q, q2, X, K.bool.and_i(El.Quan.lives_as(q, q2), El.Quan.live(q) || X, ela, hlq))
      +hlc : {lvc && sv2 == True{} : Bool} = K.bool.and_i(lvc, sv2, K.bool.and_i(lq2 || X, SS.LiveVarsOk(es, body, 1n), hlq2, hlv1), hsv2)
      +hbd : {El.Quan.binds(q, q2, v) == True{} : Bool} = K.bool.and_i(El.Quan.lives_as(q, q2), El.Quan.fits(q, v), ela, hfit)
      (K.bool.or_l(lvc && sv2, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), hlc),
        (tg1a.hhd_kid(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hhd),
          Inl{(tg1a.wf_tt(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, El.Quan.live(q2), s, es, ss2, hbd, hv, wf), hlc)}))
    case False{}:
      +lvc = SS.LiveVarsOk(Con{SS.EnvItem{r, El.Quan.live(q2), v}, es}, body, 0n)
      +sv2 = STM.stm.ScVals(ds, ss2)
      +hefb = tg1a.hhd_ef(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, ela, hhd)
      +hbf : {El.Quan.lives_as(q, q2) && El.Quan.fits(q, v) == False{} : Bool} =
        (%Equal.sym(Bool, El.Quan.lives_as(q, q2), False{}, ela) : {_ && El.Quan.fits(q, v) == False{} : Bool}; {==})
      (K.bool.or_r(lvc && sv2, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), hefb),
        (K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), hefb),
          Inr{(tg1a.wf_ff(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hbf, hv, stkf, wf), hefb)}))

# the child's env flag, with what it needs
def tg1a.KP(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,) -> Type:
  &fl:Bool -> {Bool.not(fl) || El.Eval.vals(ds, v, False{}) == True{} : Bool} & tg1a.Kid(ds, sk, sbody, p_args, next_p, q2, v, body, r, fl, es, ss2)

# from the node's W2: on its stuck side the child's env item is dead
def tg1a.kid.p.l(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool},
  +hfit: {El.Quan.fits(q, v) == True{} : Bool},
  fv0: @+h:{STM.stm.ScVal1(ds, s, q2, v) == True{} : Bool} -> {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  pr: Or(STM.stm.W(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sk)) & {SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{s, q2, v}, ss2}) == True{} : Bool}) -> tg1a.KP(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2):
  (wf, +hl) = pr
  +hv = fv0(K.bool.and_l(STM.stm.ScVal1(ds, s, q2, v), STM.stm.ScVals(ds, ss2), K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n), STM.stm.ScVals(ds, Con{STM.STM.Sc{s, q2, v}, ss2}), hl)))
  (El.Quan.live(q2), (hv, tg1a.kid.i(El.Quan.lives_as(q, q2), ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, {==}, hhd, hl, hfit, hv, stkf, wf)))

def tg1a.kid.p.r(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool},
  +hfit: {El.Quan.fits(q, v) == True{} : Bool},
  fv0: @+h:{STM.stm.ScVal1(ds, s, q2, v) == True{} : Bool} -> {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  p: SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool}) -> tg1a.KP(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2):
  (stk, +he) = p
  +X = Bool.not(Cg.Cg.free_in(body, 0n))
  +hefb = K.bool.and_r(El.Quan.live(q) || X, SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), he)
  +lvc = SS.LiveVarsOk(Con{SS.EnvItem{r, False{}, v}, es}, body, 0n)
  (False{}, ({==}, (K.bool.or_r(lvc && STM.stm.ScVals(ds, ss2), SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), hefb),
    (K.bool.or_r(STM.stm.AllLive(ss2), SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, ss2)), hefb), Inr{(stk, hefb)}))))

def tg1a.kid.p(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool},
  +hfit: {El.Quan.fits(q, v) == True{} : Bool},
  fv0: @+h:{STM.stm.ScVal1(ds, s, q2, v) == True{} : Bool} -> {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  hw: STM.stm.W2(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody, sk)) -> tg1a.KP(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2):
  match hw:
    case Inl{pr}:
      tg1a.kid.p.l(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hhd, hfit, fv0, stkf, pr)
    case Inr{p}:
      tg1a.kid.p.r(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hhd, hfit, fv0, stkf, p)

# a bind node whose head value does not fit: the call is stuck
def tg1a.w2_ff.l(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hf: {El.Quan.fits(q, v) == False{} : Bool},
  fv0: @+h:{STM.stm.ScVal1(ds, s, q2, v) == True{} : Bool} -> {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  pr: Or(STM.stm.W(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sk)) & {SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{s, q2, v}, ss2}) == True{} : Bool}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  (wf, +hl) = pr
  +hv = fv0(K.bool.and_l(STM.stm.ScVal1(ds, s, q2, v), STM.stm.ScVals(ds, ss2), K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n), STM.stm.ScVals(ds, Con{STM.STM.Sc{s, q2, v}, ss2}), hl)))
  +hbf : {El.Quan.lives_as(q, q2) && El.Quan.fits(q, v) == False{} : Bool} =
    (%Equal.sym(Bool, El.Quan.fits(q, v), False{}, hf) : {El.Quan.lives_as(q, q2) && _ == False{} : Bool}; tg1a.and_ff(El.Quan.lives_as(q, q2)))
  tg1a.wf_ff(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hbf, hv, stkf, wf)

def tg1a.w2_ff.r(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hf: {El.Quan.fits(q, v) == False{} : Bool},
  fv0: @+h:{STM.stm.ScVal1(ds, s, q2, v) == True{} : Bool} -> {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  p: SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  (stk, _) = p
  stk

def tg1a.w2_ff(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>, +next_p: Nat,
  +q: Bk.Quan, +q2: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +r: Nat, +s: Cg.Cg.Scrut, +es: List<&2, SS.EnvItem>, +ss2: List<&2, STM.STM.Sc>,
  +hf: {El.Quan.fits(q, v) == False{} : Bool},
  fv0: @+h:{STM.stm.ScVal1(ds, s, q2, v) == True{} : Bool} -> {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stkf: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), None{}) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  hw: STM.stm.W2(ds, Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody, sk)) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)):
  match hw:
    case Inl{pr}:
      tg1a.w2_ff.l(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hf, fv0, stkf, pr)
    case Inr{p}:
      tg1a.w2_ff.r(ds, sk, sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hf, fv0, stkf, p)

# a bind on nat_rem{r, 0}: r holds v itself
def tg1a.nr.ev(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +sub: U32, +hz: {sub == 0 : U32}, +q2: Bk.Quan, +v: Bk.Term,
  +h: {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, sub}, q2, v) == True{} : Bool}) ->
  {v == Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r)))) : Bk.Term}:
  +h0 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, 0}, q2, v) == True{} : Bool} =
    (%hz : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, _}, q2, v) == True{} : Bool}; h)
  +c = Lg.St.reg(st, r)
  +m = Lg.St.cells(st)
  +fd = Hp.Fd(2n, m, c)
  +n = Hp.V.nat(U32.to_nat(fd))
  +a = SS.EnvRegValid(k, nr, r)
  +b = Hp.V.in(x, st, L, c)
  +t = U32.is_eq(Hp.Tg(m, c), Mc.T.nat())
  +le = U32.is_le(0, fd)
  +e = C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(fd, 0))))
  +lv = El.Quan.live(q2)
  +hn = SS.V.held.at(x, meta, st, c, 0n, n)
  +ai = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L)
  +h3 = K.bool.and_l(a && b && t && le && e, lv, K.bool.and_l((a && b && t && le && e) && lv, hn, K.bool.and_l(((a && b && t && le && e) && lv) && hn, ai, h0)))
  +he = K.bool.and_r(a && b && t && le, e, h3)
  +ev0 : {v == Hp.V.nat(U32.to_nat(U32.sub(fd, 0))) : Bk.Term} = C.term.is_eq_ok(v, Hp.V.nat(U32.to_nat(U32.sub(fd, 0))), he)
  (%tg1a.u32_sub0(fd) : {v == Hp.V.nat(U32.to_nat(_)) : Bk.Term}; ev0)

def tg1a.nr.head(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +sub: U32, +hz: {sub == 0 : U32}, +q2: Bk.Quan, +v: Bk.Term,
  +h: {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, sub}, q2, v) == True{} : Bool}) ->
  {SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
    SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool}:
  +h0 : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, 0}, q2, v) == True{} : Bool} =
    (%hz : {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, _}, q2, v) == True{} : Bool}; h)
  +c = Lg.St.reg(st, r)
  +m = Lg.St.cells(st)
  +fd = Hp.Fd(2n, m, c)
  +n = Hp.V.nat(U32.to_nat(fd))
  +a = SS.EnvRegValid(k, nr, r)
  +b = Hp.V.in(x, st, L, c)
  +t = U32.is_eq(Hp.Tg(m, c), Mc.T.nat())
  +le = U32.is_le(0, fd)
  +e = C.Term.is_eq(v, Hp.V.nat(U32.to_nat(U32.sub(fd, 0))))
  +lv = El.Quan.live(q2)
  +hn = SS.V.held.at(x, meta, st, c, 0n, n)
  +ai = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L)
  +h1 = K.bool.and_l(((a && b && t && le && e) && lv) && hn, ai, h0)
  +hai = K.bool.and_r(((a && b && t && le && e) && lv) && hn, ai, h0)
  +hhn = K.bool.and_r((a && b && t && le && e) && lv, hn, h1)
  +h3 = K.bool.and_l(a && b && t && le && e, lv, K.bool.and_l((a && b && t && le && e) && lv, hn, h1))
  +hab = K.bool.and_l(a && b, t, K.bool.and_l(a && b && t, le, K.bool.and_l(a && b && t && le, e, h3)))
  +evs : {n == v : Bk.Term} = Equal.sym(Bk.Term, v, n, tg1a.nr.ev(x, meta, k, nr, st, L, r, sub, hz, q2, v, h))
  +hh : {SS.V.held.at(x, meta, st, c, 0n, v) == True{} : Bool} =
    (%evs : {SS.V.held.at(x, meta, st, c, 0n, _) == True{} : Bool}; hhn)
  K.bool.and_i((a && b) && SS.V.held.at(x, meta, st, c, 0n, v), ai,
    K.bool.and_i(a && b, SS.V.held.at(x, meta, st, c, 0n, v), hab, hh), hai)

def tg1a.nr.vals(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +sub: U32, +hz: {sub == 0 : U32}, +q2: Bk.Quan, +v: Bk.Term,
  +h: {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, sub}, q2, v) == True{} : Bool}) ->
  {Bool.not(El.Quan.live(q2)) || El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool}:
  +n = Hp.V.nat(U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))
  +evs : {n == v : Bk.Term} = Equal.sym(Bk.Term, v, n, tg1a.nr.ev(x, meta, k, nr, st, L, r, sub, hz, q2, v, h))
  K.bool.or_r(Bool.not(El.Quan.live(q2)), El.Eval.vals(Hp.Cx.ds(x), v, False{}),
    (%evs : {El.Eval.vals(Hp.Cx.ds(x), _, False{}) == True{} : Bool};
      IP.st.vnat.vals(Hp.Cx.ds(x), U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))))))

def tg1a.nr.fit(q: Bk.Quan, +x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, +sub: U32, +hz: {sub == 0 : U32}, +q2: Bk.Quan, +v: Bk.Term,
  +h: {STM.stm.ScOk(x, meta, k, nr, st, L, Cg.Cg.Scrut.nat_rem{r, sub}, q2, v) == True{} : Bool}) ->
  {El.Quan.fits(q, v) == True{} : Bool}:
  +fd = Hp.Fd(2n, Lg.St.cells(st), Lg.St.reg(st, r))
  tg1a.fits_nat(q, v, Hp.V.nat(U32.to_nat(fd)), tg1a.nr.ev(x, meta, k, nr, st, L, r, sub, hz, q2, v, h), IP.st.vnat.data(U32.to_nat(fd)))

# =============================================================================
# A bind node
# =============================================================================

def tg1a.np.ss(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>) -> {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) == True{} : Bool}:
  match np:
    case STM.STM.NP{_, +hss, _, _, _, _, _}:
      hss

def tg1a.np.rt(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>) -> {STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}:
  match np:
    case STM.STM.NP{_, _, _, _, _, _, +hsr}:
      hsr

def tg1a.np.hh(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>) ->
  {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool}:
  match np:
    case STM.STM.NP{+pp, _, _, _, _, _, _}:
      match pp:
        case STM.STM.PP{+ep, _, _, _, _, _, _}:
          match ep:
            case STM.STM.EP{_, _, _, _, _, _, _, _, +hh}:
              hh

def tg1a.np.po(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>) -> {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool}:
  match np:
    case STM.STM.NP{+pp, _, _, _, _, _, _}:
      match pp:
        case STM.STM.PP{+ep, _, _, _, _, _, _}:
          match ep:
            case STM.STM.EP{_, _, _, _, _, +hpo, _, _, _}:
              hpo

# a bind node whose head scrutinee s binds register r: the child's statement at the same state, from the node's facts
def tg1a.bind.core(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +s: Cg.Cg.Scrut, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hsc4: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool},
  hrt: SE.se.RtOr(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, r), v),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  herb: SS.ERoom(L, body, bd),
  +pp: STM.STM.PP<x, meta, nregs, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd>,
  +hss2: {STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss2) == True{} : Bool},
  +hnp: {Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Lam{q, body}) == True{} : Bool},
  +hsg: {SG.tg5.Sg(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p) == True{} : Bool},
  +hsr2: {STM.stm.ScRt(ss2, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  kp: tg1a.KP(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match pp:
    case STM.STM.PP{+ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
      match ep:
        case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
          (+fl, k1) = kp
          (+hfl, kd) = k1
          (+hlvc, k2) = kd
          (+hhc, hwc) = k2
          +ds = Hp.Cx.ds(x)
          +ar = Cg.Cg.ctx.arity(ctx)
          +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
          +c = Lg.St.reg(st, r)
          +a1 = SS.EnvRegValid(ar, nr, r)
          +a2 = Hp.V.in(x, st, L, c)
          +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
          +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
          +vf = Bool.not(fl) || El.Eval.vals(ds, v, False{})
          +es2 : List<&2, SS.EnvItem> = Con{SS.EnvItem{r, fl, v}, es}
          +g8b : {SS.EnvOk(x, meta, ar, nr, st, L, es2) == True{} : Bool} =
            K.bool.and_i(a1 && a2 && a3 && a4 && vf, SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_i(a1 && a2 && a3 && a4, vf, hsc4, hfl), g8)
          +he2 = tg1a.ep_mk(x, meta, nregs, ctx, nr, loop_in, st, L, es2, os, p_args, rs_caller, sp, fs,
            g1, g2, g3, g4, g5, g6, g7, g8b, g9)
          +hpre2 = tg1a.pre_mk(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es2, ss2, os, p_args, rs_caller, sp, fs,
            bd, body, he2, hmr, hag, him, hrm, hmem, hvm, hss2, hnp, hlvc, hnm,
            tg1a.sg_lam(q, body, List.length(&2, STM.STM.Sc, ss2), SS.ArgsDrop(next_p, p_args), Nat.is_le(ar, next_p), hsg),
            hsr2)
          +hheld = K.bool.and_r(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, hsc4))
          er2 : SX.sx.ER(es2, st, Rs, x, meta) = (hrt, (hheld, er))
          +eenv2 : {SS.EnvItems.regs(es2) == Con{r, env} : List<&2, Nat>} =
            Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{r, z}, SS.EnvItems.regs(es), env, eenv)
          hs(st, L, es2, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv2, escr2, eown, hpre2, hhc, hwc, er2, tb, hfr, herb)

# a bind node whose head scrutinee s binds register r: the child's statement at the same state
def tg1a.bind.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +s: Cg.Cg.Scrut, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hsc4: {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool},
  hrt: SE.se.RtOr(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, r), v),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}>,
  kp: tg1a.KP(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{+pp, +hss, +hnp, _, +hnm, +hsg, +hsr}:
      +ar = Cg.Cg.ctx.arity(ctx)
      +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
      +sok0 = STM.stm.ScOk(x, meta, ar, nr, st, L, s, q2, v)
      tg1a.bind.core(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, s, body, sb, mr, ul, hs,
        st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hsc4, hrt, er, tb, hfr,
        tg1a.eroom_lam(L, q, body, bd, her), pp,
        K.bool.and_r(sok0, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss), hnp, hnm, hsg,
        K.bool.and_r(STM.stm.ScRt1(s, st, Rs), STM.stm.ScRt(ss2, st, Rs), hsr), kp)

# a bind node whose head scrutinee s binds register r (the head facts as functions of ScOk / ScRt1)
def tg1a.bind.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +s: Cg.Cg.Scrut, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{s, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{s, q2, v}, ss2})) == True{} : Bool},
  fit: @+h:{STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, s, q2, v) == True{} : Bool} -> {El.Quan.fits(q, v) == True{} : Bool},
  fh: @+h:{STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, s, q2, v) == True{} : Bool} -> {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool},
  fv: @+h:{STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, s, q2, v) == True{} : Bool} -> @+h2:{STM.stm.ScVal1(Hp.Cx.ds(x), s, q2, v) == True{} : Bool} -> {Bool.not(El.Quan.live(q2)) || El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool},
  fr: @+h0:{STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, s, q2, v) == True{} : Bool} ->
    @+hc:{SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool} ->
    @+h:{STM.stm.ScRt1(s, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} -> SE.se.RtOr(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, r), v),
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{s, q2, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}>
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
  +hss = tg1a.np.ss(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hok = K.bool.and_l(STM.stm.ScOk(x, meta, ar, nr, st, L, s, q2, v), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
  +hsr = tg1a.np.rt(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hpo = tg1a.np.po(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  tg1a.bind.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, s, body, sb, mr, ul, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2,
    fh(hok), fr(hok, tg1a.np.hh(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np), K.bool.and_l(STM.stm.ScRt1(s, st, Rs), STM.stm.ScRt(ss2, st, Rs), hsr)), er,
    tb, hfr, her, np,
    tg1a.kid.p(ds, SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, r, s, es, ss2, hhd, fit(hok), h2 => fv(hok, h2),
      w => tg1a.stk_ctx(x, meta, extra, ctx, sbody, fx, p_args, hpo, w), hw))
# a make-and-own bind node, after its prefix: the new cell of v is in nr (an owned root), the child runs at st1
def tg1a.own(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +s: Cg.Cg.Scrut, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}>,
  kp: tg1a.KP(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, nr, s, es, ss2),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +st1: Cr.Cir.State, +L1: List<&2, U32>,
  +hA0: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hM: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  herb: SS.ERoom(L1, body, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{+pp, +hss, +hnp, _, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{+ep, +hmr, _, +him, +hrm, _, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ds = Hp.Cx.ds(x)
              +sk = SE.se.ctx.self_k(ctx)
              +ar = Cg.Cg.ctx.arity(ctx)
              +qm = SE.se.ctx.qmask(ctx)
              +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
              +R1 = SX.sx.Roots(st1, os, p_args, rs_caller)
              +os1 : List<&2, SS.OwnItem> = Con{SS.OwnItem{nr, v}, os}
              +RS1 = SX.sx.Roots(st1, os1, p_args, rs_caller)
              +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), g7)
              +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), g6)
              +E = SX.sx.roots.eq(st, st1, ar, nr, os, p_args, rs_caller, hF01, hin, hpl, g1)
              +hA : {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, R1}, sp, fs, []) == True{} : Bool} =
                (%Equal.sym(List<&2, Hp.Rt>, R1, Rs, E) : {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, _}, sp, fs, []) == True{} : Bool}; hA0)
              +hmrb : {Nat.is_le(mrb, nregs) == True{} : Bool} = SE.se.nat_max_le_l(mrb, 1n+nr, nregs, hmr)
              +h1n : {Nat.is_le(1n+nr, nregs) == True{} : Bool} = SE.se.nat_max_le_r(mrb, 1n+nr, nregs, hmr)
              +mp = SX.sx.vm.mp(x, meta, st, hvm)
              +rm1 = SX.sx.vm.rm(x, meta, st1, SX.sx.vm.frame(x, meta, st, st1, hfa01, hvm))
              +sok0 = STM.stm.ScOk(x, meta, ar, nr, st, L, s, q2, v)
              +hss2 = K.bool.and_r(sok0, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +hsr2 = K.bool.and_r(STM.stm.ScRt1(s, st, Rs), STM.stm.ScRt(ss2, st, Rs), hsr)
              +hfr2 = TMK.tmk.scs.frame(ss2, x, meta, nregs, ar, nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v, g1, hin, hpl, hF01, mp, rm1, g9, hk01, hA, hss2, hsr2, K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01))
              +hss1 = K.bool.and_l(STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss2), STM.stm.ScRt(ss2, st1, RS1), hfr2)
              +hsr1 = K.bool.and_r(STM.stm.ScsOk(x, meta, ar, 1n+nr, st1, L1, ss2), STM.stm.ScRt(ss2, st1, RS1), hfr2)
              +hsc4 = TMK.tmk.head(x, meta, nregs, ar, nr, st1, L1, R1, sp, fs, v, g1, hA)
              hrt : SE.se.RtOr(RS1, st1, Lg.St.reg(st1, nr), v) =
                Inl{Inl{SE.se.sub.refl(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Lg.St.reg(st1, nr)))}}
              +eown1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.OwnItems.regs(os), owned, eown)
              +ep01 = SX.sx.prts.eq(st, st1, ar, nr, p_args, hF01, hpl, g1)
              SX.sx.er.use2(es, st1, RS1, x, meta,
                SS.Exec(x, bd, R.Funcs(extra), sb, st1,
                  st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                SX.sx.er.dup(es, st1, RS1, x, meta,
                  TMK.tmk.er1(es, x, meta, nregs, ar, nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v, hF01, g1, hin, hpl,
                    g8, mp, rm1, g9, hk01, hA, K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01), er)),
                ra => rb =>
                  +pp1 = TMK.tmk.pp1(x, meta, nregs, ctx, nr, mrb, loop_in, st, st1, L, L1, es, os, p_args, rs_caller, sp, fs, bd, v,
                    STM.STM.EP{g1, g2, g3, g4, g5, g6, g7, g8, g9}, him, hrm, hvm, hmrb, h1n, hfa01, hz1, hA, hF01, hM, ra)
                  SE.se.exec.wk(x, bd, R.Funcs(extra), sb, st1,
                    st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st1, p_args, rs_caller, sp, fs, bd, st2),
                    st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
                    +st2 => p => TL.tlet.tp.compose(x, meta, nregs, sk, ar, qm, ulb, loop_in, st, st1, L1, p_args, rs_caller, sp, fs, bd,
                      hfa01, hM, SE.se.kept.app_r(st, st1, SS.ParamRts(st, p_args), rs_caller, SE.se.kept.app_r(st, st1, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), hk01)),
                      SE.se.rts.app_r(SS.ParamRts(st, p_args), rs_caller, x, meta, st, SE.se.rts.app_r(SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), x, meta, st, SE.se.cgh.rts(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, [], g9))), ep01, st2, p),
                    tg1a.bind.core(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, Con{nr, owned}, next_p, 1n+nr, q, nr, s, body, sb, mrb, ulb, hs,
                      st1, L1, es, os1, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown1, q2, v, ss2, escr2, hsc4, hrt, rb, tb, hfr, herb,
                      pp1, hss1, hnp, hnm, hsg, hsr1, kp)))

# the root of a cell scrut: a root holds its cell, or it is the unit image cell
def tg1a.cell_rt(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +nr: Nat, +ar: Nat, +r: Nat, +q2: Bk.Quan, +v: Bk.Term,
  +h0: {STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v) == True{} : Bool},
  +hc: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +h: {STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}) ->
  SE.se.RtOr(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, r), v):
  +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
  +c = Lg.St.reg(st, r)
  +a1 = SS.EnvRegValid(ar, nr, r)
  +a2 = Hp.V.in(x, st, L, c)
  +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
  +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
  +hv = K.bool.and_r(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, h0))
  STM.stm.rtor_of(STM.stm.RtInB(Rs, st, c), Rs, st, c, v, x, meta, nregs, L, Rs, sp, fs, hc, hv, {==}, h)

def tg1a.bc.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hq: {U32.is_eq(Mc.Img.quan(q), 2) == False{} : Bool},
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{q, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.cell{r}, scruts)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, _), STM.stm.HeadOk(Bk.Term.Lam{q, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg1a.bind.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, Cg.Cg.Scrut.cell{r}, body, sb, mr, ul, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hhd1,
    _ => tg1a.fits_nq2(q, v, hq), h => h, h => h2 => h2, h0 => hc => h => tg1a.cell_rt(x, meta, nregs, st, L, os, p_args, rs_caller, sp, fs, nr, Cg.Cg.ctx.arity(ctx), r, q2, v, h0, hc, h), hw1, er, tb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, hpre1))

def tg1a.bc.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hq: {U32.is_eq(Mc.Img.quan(q), 2) == False{} : Bool},
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{q, body}, sb, mr, ul, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.bc.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, body, sb, mr, ul, hq, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, escr))

# Cg.stuck at a node whose walk is None
def tg1a.stuck_go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +nr: Nat, +mr: Nat, +next_p: Nat, +owned: List<&2, Nat>, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>,
  stk: SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      match fx:
        case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _}:
              match np:
                case STM.STM.NP{+pp, _, _, _, _, _, _}:
                  match pp:
                    case STM.STM.PP{+ep, _, _, _, _, +hmem, +hvm}:
                      match ep:
                        case STM.STM.EP{+har, +hnr, _, _, _, +hpo, +hos, _, +hh}:
                          +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
                          +rs0 : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os),
                            List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
                          +m = Lg.St.cells(st)
                          ST.st.pair_elim(SE.IncSS(extra), SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, c0),
                            SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, owned), st,
                              st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                            STM.stm.kit.op(x, meta, extra, c0, kb, st, nregs, L, rs0, sp, fs, hh, hvm), _ => r1 =>
                            ST.st.pair_elim(SE.DecSS(extra), SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m, c0),
                              SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, owned), st,
                                st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
                              r1, dec => _ =>
                              ST.st.exec.wk(x, bd, R.Funcs(extra), Cg.Cg.stuck(ar, owned), st,
                                st2 => STX.stx.Post(x, meta, nregs, ar, st, rs_caller, sp, fs, bd, st2),
                                st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
                                st2 => h => tg1a.stuck_post(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2, stk, h),
                                STX.stx.stuck(x, meta, extra, nregs, ar, qm, nr, owned, st, L, os, p_args, rs_caller, sp, fs, bd,
                                  eo, har, hnr, hpo, hos, hh, hmem, hvm, STX.stx.DBox{dec}))))

# bind_cell, q = Q2: the branch on the data flag (b = the flag = El.Term.is_data(v))
def tg1a.q2.br(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hb: {El.Term.is_data(v) == b : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{Bk.Quan.Q2{}, body}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned), sb), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match b:
    case True{}:
      tg1a.bind.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, Bk.Quan.Q2{}, r, Cg.Cg.Scrut.cell{r}, body, sb, mr, ul, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hhd,
        _ => hb, h => h, h => h2 => h2, h0 => hc => h => tg1a.cell_rt(x, meta, nregs, st, L, os, p_args, rs_caller, sp, fs, nr, Cg.Cg.ctx.arity(ctx), r, q2, v, h0, hc, h), hw, er, tb, hfr, her, np)
    case False{}:
      tg1a.stuck_go(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, owned, ul, loop_in, st, L, es,
        Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}, eown, np,
        tg1a.w2_ff(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), sbody, p_args, next_p, Bk.Quan.Q2{}, q2, v, body, r, Cg.Cg.Scrut.cell{r}, es, ss2, hb,
          h2 => h2, w => tg1a.stk_ctx(x, meta, extra, ctx, sbody, fx, p_args, hpo, w), hw), kb)

# bind_cell, q = Q2, at a state
def tg1a.q2.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{Bk.Quan.Q2{}, body}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs,
    bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned)), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{+pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{+ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +np0 : STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs,
                bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}> =
                STM.STM.NP{STM.STM.PP{STM.STM.EP{g1, g2, g3, g4, g5, g6, g7, g8, g9}, hmr, hag, him, hrm, hmem, hvm}, hss, hnp, hlv, hnm, hsg, hsr}
              +rs0 : List<&2, Hp.Rt> =
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +c = Lg.St.reg(st, r)
              +sok = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v)
              +hsc = K.bool.and_l(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +a1 = SS.EnvRegValid(ar, nr, r)
              +a2 = Hp.V.in(x, st, L, c)
              +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
              +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
              +a5 = Bool.not(El.Quan.live(q2)) || El.Eval.vals(Hp.Cx.ds(x), v, False{})
              +s3 = K.bool.and_l(a1 && a2 && a3, a4, hsc)
              +s2 = K.bool.and_l(a1 && a2, a3, s3)
              +hheld = K.bool.and_r(a1 && a2, a3, s3)
              +hin = K.bool.and_r(a1, a2, s2)
              +herv = K.bool.and_l(a1, a2, s2)
              +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hlt : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
                SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), SE.se.env_reg_lt(ar, nr, r, herv, g1),
                  SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), g2, hn))
              +hreg = ST.st.reg_some(st, r, hlt)
              +hic = tg1a.in_is_cell(x, meta, nregs, st, L, rs0, sp, fs, c, g9, hin)
              +hev = tg1a.eval_flag(st, r, c, hreg, hic)
              +hd = SE.se.cq.data_of_held(x, meta, st, c, 0n, v, hheld)
              +fl = Hp.Fl(Lg.St.cells(st), c, Mc.F.data())
              Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ul, loop_in,
                st, p_args, rs_caller, sp, fs, bd, st2)
              +stk : Cr.Cir.Stmt = Cg.Cg.stuck(ar, owned)
              exb : SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(fl)), stk, sb), st, Q) =
                (%Equal.sym(Bool, fl, El.Term.is_data(v), hd) :
                  SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), stk, sb), st, Q);
                  tg1a.q2.br(El.Term.is_data(v), x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mr, ul, hs,
                    st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, {==}, hhd, g6, hw, er, tb, hfr, her, np0, kb))
              SE.se.exec.if(x, bd, R.Funcs(extra), Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, stk, st, Bool.to_u32(fl), Q, hev, exb)

def tg1a.q2.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{Bk.Quan.Q2{}, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.cell{r}, scruts),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned)), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +q : Bk.Quan = Bk.Quan.Q2{}
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, _), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg1a.q2.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mr, ul, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown,
    q2, v, ss2, escr2, hhd1, hw1, er, tb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd,
      Bk.Term.Lam{Bk.Quan.Q2{}, body}, hpre1), kb)

# bind_cell, q = Q2: a data-flag check first
def tg1a.bc.q2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{Bk.Quan.Q2{}, body},
    Mc.M.if(Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned)), mr, ul, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.q2.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mr, ul, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, escr), kb)

def tg1a.bc.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  q: Bk.Quan, +r: Nat, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, False{}, m),
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{q, body}, True{}, Cg.Cg.bind_out(m, o => Cg.Cg.out.bind_cell(Cg.Cg.ctx.arity(ctx), q, r, owned, o))):
  match q:
    case Bk.Quan.Q0{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.bc.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, Bk.Quan.Q0{}, r, body, sb, mrb, ulb, {==}, hm)
    case Bk.Quan.Q1{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.bc.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, Bk.Quan.Q1{}, r, body, sb, mrb, ulb, {==}, hm)
    case Bk.Quan.Q2{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.bc.q2(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mrb, ulb, hm, kb)

# the unit label of the image
def tg1a.unit_fixed(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +G: Nat,
  +h: {SS.ImgOK.fixed(G, x, meta, m) == True{} : Bool}) ->
  {SS.ImgOK.lab(G, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool}:
  +a = SS.ImgOK.lab(G, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())
  K.bool.case(a, {a == True{} : Bool},
    +ht => ht,
    +hf => K.bool.ff({a == True{} : Bool},
      (%hf : {_ && SS.ImgOK.lab(G, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.con(), Pg.Program.name.con()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.true(), Pg.Program.name.true()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.false(), Pg.Program.name.false()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && SS.ImgOK.lab(G, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) && SS.ImgOK.lab(G, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && SS.ImgOK.lab(G, x, meta, m, Mc.N.main(), Pg.Program.name.main()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) && SS.ImgOK.lab(G, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) && SS.ImgOK.at(G, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) && SS.ImgOK.at(G, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) && SS.ImgOK.at(G, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) && SS.ImgOK.at(G, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) && SS.ImgOK.at(G, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) && SS.ImgOK.at(G, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) && SS.ImgOK.at(G, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) && SS.ImgOK.at(G, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])) && SS.ImgOK.at(G, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}) == True{} : Bool}; h)))

def tg1a.unit_at(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +h: {SS.ImgOK(x, meta, m) == True{} : Bool}) ->
  {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, m, Mc.I.lab(Mc.N.unit()), Bk.Term.Lab{Pg.Program.name.unit()}) == True{} : Bool}:
  +G = U32.to_nat(Hp.Cx.im(x))
  +b1 = U32.is_le(307, Hp.Cx.im(x))
  +b2 = SS.ImgOK.fixed(G, x, meta, m)
  +b3 = Hp.ImgOK.bytes(256n, 0, m)
  +b4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +b5 = SS.ImgOK.bodies(Hp.Cx.ds(x), G, x, meta, m, Mc.I.book())
  +k4 = K.bool.and_l(b1 && b2 && b3 && b4, b5, h)
  +k3 = K.bool.and_l(b1 && b2 && b3, b4, k4)
  +k2 = K.bool.and_l(b1 && b2, b3, k3)
  +hf = K.bool.and_r(b1, b2, k2)
  +hl = tg1a.unit_fixed(x, meta, m, G, hf)
  K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(Mc.N.unit())), Mc.N.unit()),
    SS.ImgOK.at(G, x, meta, m, Mc.I.lab(Mc.N.unit()), Bk.Term.Lab{Pg.Program.name.unit()}), hl)

# the unit label cell is an image root of any CgH state
def tg1a.unit_held(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), Mc.I.lab(Mc.N.unit())) && SS.V.held.at(x, meta, st, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()}) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Mc.I.lab(Mc.N.unit())), x, st, L) == True{} : Bool}:
  +room = SS.Room(x, meta, nregs, st, L)
  +cnt = Hp.Cnt(Lg.St.cells(st), L, rs)
  +clo = Hp.Clo(x, st, L)
  +rts = SS.Rts(rs, x, meta, st)
  +frs = SS.Frs(fs, x, meta, st, sp)
  +chs = SS.Chs([], x, meta, st)
  +cov = SS.Cov(x, st, L, rs, sp, fs, [])
  +h1 = K.bool.and_l(room && cnt && clo && rts && frs && chs, cov, hh)
  +h2 = K.bool.and_l(room && cnt && clo && rts && frs, chs, h1)
  +h3 = K.bool.and_l(room && cnt && clo && rts, frs, h2)
  +h4 = K.bool.and_l(room && cnt && clo, rts, h3)
  +h5 = K.bool.and_l(room && cnt, clo, h4)
  +h6 = K.bool.and_l(room, cnt, h5)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h6)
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
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +g2 = K.bool.and_l(f1 && f2, f3, g3)
  +himg = K.bool.and_l(f1, f2, g2)
  SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, Mc.I.lab(Mc.N.unit()), Bk.Term.Lab{Pg.Program.name.unit()}, hh,
    tg1a.unit_at(x, meta, Lg.St.cells(st), himg), {==})

def tg1a.fits_lab(q: Bk.Quan, +k: List<&2, Word(8n)>) -> {El.Quan.fits(q, Bk.Term.Lab{k}) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the params sit below any register at or above r.first
def tg1a.plen(+x: Hp.Cx, +ctx: Cg.Cg.Ctx, +p_args: List<&2, El.Arg>, +k: Nat,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hfk: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), k) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, El.Arg, p_args), k) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +len = List.length(&2, El.Arg, p_args)
  +hpl = K.bool.and_l(Nat.is_eq(len, ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +el = K.nat.is_eq_ok(len, ar, hpl)
  (%Equal.sym(Nat, len, ar, el) : {Nat.is_le(_, k) == True{} : Bool};
    SE.se.nat_le_trans(ar, Cg.Cg.r.first(ar), k, SE.se.nat_le_add_l(7n, ar), hfk))

def tg1a.bu.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, owned, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}, ss2})) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  +np1: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd,
    Bk.Term.Lam{q, body}>
) -> SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(nr, Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb}, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np1:
    case STM.STM.NP{+pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{+ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+har, +hnr, +hst, +hloop, +hlr, +hpo, +hos, +henv, +hh}:
              +mr = Cg.Cg.nat_max(mrb, 1n+nr)
              +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}
              +ar = Cg.Cg.ctx.arity(ctx)
              +ds = Hp.Cx.ds(x)
              +LU = Mc.I.lab(Mc.N.unit())
              +tu : Bk.Term = Bk.Term.Lab{Pg.Program.name.unit()}
              +hmrb : {Nat.is_le(mrb, nregs) == True{} : Bool} = SE.se.nat_max_le_l(mrb, 1n+nr, nregs, hmr)
              +hsn : {Nat.is_le(1n+nr, nregs) == True{} : Bool} = SE.se.nat_max_le_r(mrb, 1n+nr, nregs, hmr)
              +hkn : {Nat.is_lt(nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, nregs, hsn)
              +rs0 : List<&2, Hp.Rt> =
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, hh)
              +hlt : {Nat.is_lt(nr, Lg.St.nregs(st)) == True{} : Bool} = SE.se.nat_lt_via(nr, nregs, Lg.St.nregs(st), hkn, hn)
              +st1 = Lg.St.set(st, nr, LU)
              +hpre_s = G3P.tg3p.pre_set(x, meta, nregs, ctx, nr, mr, mrb, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args,
                rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, nr, LU, SE.se.nat_le_refl(nr), hkn, hmrb, hpre1)
              +np2 = STM.stm.np(x, meta, nregs, ctx, 1n+nr, mrb, next_p, loop_in, st1, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd,
                Bk.Term.Lam{q, body}, hpre_s)
              +hh1 = SE.se.tr.cgh_set(x, meta, nregs, st, nr, LU, L, rs0, sp, fs, [], hh)
              +hu = tg1a.unit_held(x, meta, nregs, st1, L, rs0, sp, fs, hh1)
              +uA = Hp.V.img(x, Lg.St.cells(st1), LU)
              +uB = SS.V.held.at(x, meta, st1, LU, 0n, tu)
              +uC = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), LU), x, st1, L)
              +hAB = K.bool.and_l(uA && uB, uC, hu)
              +hA = K.bool.and_l(uA, uB, hAB)
              +hB = K.bool.and_r(uA, uB, hAB)
              +hC = K.bool.and_r(uA && uB, uC, hu)
              +hin : {Hp.V.in(x, st1, L, LU) == True{} : Bool} = K.bool.or_r(K.Mem(L, LU), uA, hA)
              +e1 = SS.EnvRegValid(ar, 1n+nr, nr)
              +herv : {e1 == True{} : Bool} =
                K.bool.or_r(Nat.is_lt(nr, ar), Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_lt(nr, 1n+nr),
                  K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_lt(nr, 1n+nr), har,
                    SE.se.nat_lt_of_succ_le(nr, 1n+nr, SE.se.nat_le_refl(1n+nr))))
              +H0 : {e1 && Hp.V.in(x, st1, L, LU) && SS.V.held.at(x, meta, st1, LU, 0n, tu) &&
                  Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), LU), x, st1, L) == True{} : Bool} =
                K.bool.and_i(e1 && Hp.V.in(x, st1, L, LU) && uB, uC,
                  K.bool.and_i(e1 && Hp.V.in(x, st1, L, LU), uB, K.bool.and_i(e1, Hp.V.in(x, st1, L, LU), herv, hin), hB), hC)
              +ec : {Lg.St.reg(st1, nr) == LU : U32} = SE.se.tr.st_set_reg_hit(st, nr, LU, hlt)
              +H1 : {e1 && Hp.V.in(x, st1, L, Lg.St.reg(st1, nr)) && SS.V.held.at(x, meta, st1, Lg.St.reg(st1, nr), 0n, tu) &&
                  Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Lg.St.reg(st1, nr)), x, st1, L) == True{} : Bool} =
                (%Equal.sym(U32, Lg.St.reg(st1, nr), LU, ec) :
                  {e1 && Hp.V.in(x, st1, L, _) && SS.V.held.at(x, meta, st1, _, 0n, tu) &&
                    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), _), x, st1, L) == True{} : Bool}; H0)
              +sok0 = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.unit{}, q2, v)
              +hsc0 = K.bool.and_l(sok0, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +hcmp = K.bool.and_l(C.Term.is_eq(v, tu), El.Quan.live(q2), hsc0)
              +ev : {v == tu : Bk.Term} = C.term.is_eq_ok(v, tu, hcmp)
              +H2 : {e1 && Hp.V.in(x, st1, L, Lg.St.reg(st1, nr)) && SS.V.held.at(x, meta, st1, Lg.St.reg(st1, nr), 0n, v) &&
                  Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Lg.St.reg(st1, nr)), x, st1, L) == True{} : Bool} =
                (%Equal.sym(Bk.Term, v, tu, ev) :
                  {e1 && Hp.V.in(x, st1, L, Lg.St.reg(st1, nr)) && SS.V.held.at(x, meta, st1, Lg.St.reg(st1, nr), 0n, _) &&
                    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Lg.St.reg(st1, nr)), x, st1, L) == True{} : Bool}; H1)
              +hvv : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} =
                (%Equal.sym(Bk.Term, v, tu, ev) : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, _, False{}) == True{} : Bool};
                  K.bool.or_r(Bool.not(El.Quan.live(q2)), El.Eval.vals(ds, tu, False{}), {==}))
              er1 = G3P.tg3p.er_pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd,
                Bk.Term.Lam{q, body}, nr, LU, SE.se.nat_le_refl(nr), hpre1, er)
              +hfit : {El.Quan.fits(q, v) == True{} : Bool} =
                (%Equal.sym(Bk.Term, v, tu, ev) : {El.Quan.fits(q, _) == True{} : Bool}; tg1a.fits_lab(q, Pg.Program.name.unit()))
              qu : SE.se.RtU(Lg.St.reg(st1, nr), v) = (ec, ev)
              Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
                st, p_args, rs_caller, sp, fs, bd, st2)
              Q1 : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
                st1, p_args, rs_caller, sp, fs, bd, st2)
              ex_in : SS.Exec(x, bd, R.Funcs(extra), sb, st1, Q1) =
                tg1a.bind.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, 1n+nr, q, nr, Cg.Cg.Scrut.unit{}, body, sb, mrb, ulb, hs,
                  st1, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hhd,
                  _ => hfit, _ => H2, _ => _ => hvv, _ => _ => _ => Inr{Inl{qu}},
                  hw, er1, tb, hfr, her, np2)
              +hlen = tg1a.plen(x, ctx, p_args, nr, hpo, har)
              ex_w : SS.Exec(x, bd, R.Funcs(extra), sb, st1, Q) =
                ST.st.exec.wk(x, bd, R.Funcs(extra), sb, st1, Q1, Q,
                  s2 => h => G3P.tg3p.post_set(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in, st, nr, LU, p_args,
                    rs_caller, sp, fs, bd, s2, hlen, h), ex_in)
              ex_set = SE.se.exec.set(x, bd, R.Funcs(extra), nr, Mc.M.c(LU), st, LU, s => SS.Exec(x, bd, R.Funcs(extra), sb, s, Q), {==}, hlt, ex_w)
              SE.se.exec.seq(x, bd, R.Funcs(extra), Mc.M.set(nr, Mc.M.c(LU)), sb, st, Q, ex_set)


# bind_unit at a state
def tg1a.bu.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, owned, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{q, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.unit{}, scruts)
) -> SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.set(nr, Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb}, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.unit{}, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, _), STM.stm.HeadOk(Bk.Term.Lam{q, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg1a.bu.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, body, sb, mrb, ulb, hs, st, L, es, os, p_args,
    rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hhd1, hw1, er, hpre1, tb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd,
      Bk.Term.Lam{q, body}, hpre1))

def tg1a.bu.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, owned, next_p, 1n+nr, body, sb, mrb, ulb, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{q, body}, Cr.Cir.Stmt.seq{Mc.M.set(nr, Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb}, Cg.Cg.nat_max(mrb, 1n+nr), ulb, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.bu.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, body, sb, mrb, ulb, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
      eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her, tg1a.sh(ss, Cg.Cg.Scrut.unit{}, scruts, escr))

def tg1a.bu.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, owned, next_p, 1n+nr, body, False{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{q, body}, True{}, Cg.Cg.bind_out(m, o => Cg.Cg.out.bind_unit(nr, nr, o))):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      tg1a.bu.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, body, sb, mrb, ulb, hm)

# =============================================================================
# The cases
# =============================================================================

def tg1a.nr.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +hz: {sub == 0 : U32}, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{q, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.nat_rem{r, sub}, scruts)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.nat_rem{r, sub}, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, _), STM.stm.HeadOk(Bk.Term.Lam{q, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg1a.bind.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, Cg.Cg.Scrut.nat_rem{r, sub}, body, sb, mr, ul, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hhd1,
    h => tg1a.nr.fit(q, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, r, sub, hz, q2, v, h),
    h => tg1a.nr.head(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, r, sub, hz, q2, v, h),
    h => _ => tg1a.nr.vals(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, r, sub, hz, q2, v, h),
    _ => _ => h => Inl{STM.stm.rtin_of_b(SX.sx.Roots(st, os, p_args, rs_caller), st, Lg.St.reg(st, r), h)}, hw1, er, tb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, hpre1))

def tg1a.nr.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +hz: {sub == 0 : U32}, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{q, body}, sb, mr, ul, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.nr.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sub, hz, body, sb, mr, ul, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.nat_rem{r, sub}, scruts, escr))

def tg1a.nr.mm(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +hz: {sub == 0 : U32}, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, False{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{}, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      tg1a.nr.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sub, hz, body, sb, mrb, ulb, hm)

# the make op of an Op
def tg1a.op_mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  op: SX.sx.Op(x, meta, extra, m0, ctx)) -> SE.MakeSS(extra):
  ST.st.pair_elim(SE.IncSS(extra), SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m0, ctx), SE.MakeSS(extra), op,
    _ => r1 => ST.st.pair_elim(SE.DecSS(extra), SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m0, ctx), SE.MakeSS(extra), r1,
      _ => r2 => ST.st.pair_elim(SE.MakeSS(extra), SS.CtxOk(x, meta, extra, m0, ctx), SE.MakeSS(extra), r2, mk => _ => mk)))

# the make op of the def's kit
def tg1a.mk_of(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +st: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SE.MakeSS(extra):
  match fx:
    case STM.STM.Fx{_, _, _, _, _, _}:
          tg1a.op_mk(x, meta, extra, Lg.St.cells(st), ctx, STM.stm.kit.op(x, meta, extra, ctx, kb, st, nregs, L, rs, sp, fs, hh, hvm))

# the facts of the node's NP that a make-and-own prefix uses
def tg1a.np.pf(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +t: Bk.Term,
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>) ->
  {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_le(mr, nregs) &&
    U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) && SX.sx.VmF(x, meta, st) == True{} : Bool}:
  match np:
    case STM.STM.NP{+pp, _, _, _, _, _, _}:
      match pp:
        case STM.STM.PP{+ep, +hmr, _, _, _, _, +hvm}:
          match ep:
            case STM.STM.EP{+har, _, +hz, _, _, _, _, _, _}:
              +ar = Cg.Cg.ctx.arity(ctx)
              K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(mr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))),
                SX.sx.VmF(x, meta, st),
                K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(mr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))),
                  K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_le(mr, nregs), har, hmr), hz), hvm)

# after a make-and-own prefix (TMK.tmk.MkP at st1): the child body, then nop
def tg1a.own.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +s: Cg.Cg.Scrut, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{s, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}>,
  kp: tg1a.KP(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, nr, s, es, ss2),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +st1: Cr.Cir.State,
  p: TMK.tmk.MkP(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, bd, v, body, st1)
) -> SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.seq{sb, Cr.Cir.Stmt.nop{}}, st1,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+L1, r1) = p
  (+hmid, herb) = r1
  +ar = Cg.Cg.ctx.arity(ctx)
  +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
  +F = R.Funcs(extra)
  Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
    st, p_args, rs_caller, sp, fs, bd, st2)
  TMK.tmk.mid.k(x, meta, nregs, ar, nr, st, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v}, Rs}, Rs, sp, fs, bd, hmid,
    SS.Exec(x, bd, F, Cr.Cir.Stmt.seq{sb, Cr.Cir.Stmt.nop{}}, st1, Q),
    +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 =>
      SE.se.exec.seq(x, bd, F, sb, Cr.Cir.Stmt.nop{}, st1, Q,
        SE.se.exec.wk(x, bd, F, sb, st1, Q, s3 => SS.Exec(x, bd, F, Cr.Cir.Stmt.nop{}, s3, Q),
          +s3 => q3 => SE.se.exec.nop(x, bd, F, s3, Q, q3),
          tg1a.own(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, s, body, sb, mrb, ulb, hs,
            st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, np, kp, er, tb, hfr,
            st1, L1, h1, h2, h3, h4, K.bool.and_i(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), h5, h6),
            h7, herb))))

# the bounds of a make-and-own node: nr and ta are registers, nr is not the status register
def tg1a.mko.lt(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +mrb: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hmr: {Nat.is_le(Cg.Cg.nat_max(mrb, 1n+nr), nregs) == True{} : Bool}) ->
  {Nat.is_lt(nr, Lg.St.nregs(st)) && Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)) == True{} : Bool}:
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs, sp, fs, hh)
  +hdst : {Nat.is_lt(nr, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(nr, Lg.St.nregs(st), SE.se.nat_le_trans(1n+nr, nregs, Lg.St.nregs(st), SE.se.nat_max_le_r(mrb, 1n+nr, nregs, hmr), hn))
  +h7 : {Nat.is_le(7n+ar, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_le_trans(7n+ar, nr, Lg.St.nregs(st), har, SE.se.nat_le_of_lt(nr, Lg.St.nregs(st), hdst))
  +hta : {Nat.is_lt(4n+ar, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(4n+ar, 7n+ar, Lg.St.nregs(st), SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar)), h7)
  K.bool.and_i(Nat.is_lt(nr, Lg.St.nregs(st)), Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)), hdst, hta)

def tg1a.mko.ne(+ar: Nat, +nr: Nat, +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}) ->
  {Nat.is_eq(nr, Cg.Cg.r.st(ar)) == False{} : Bool}:
  SE.se.nat_ne_gt(nr, ar, SE.se.nat_lt_via(ar, 7n+ar, nr, SE.se.nat_lt_of_succ_le(ar, 7n+ar, SE.se.nat_le_add_l(6n, 1n+ar)), har))

# bind_nat_rem with sub != 0: ta := fd2(r) - sub, then nr owns a zero image cell or a new nat cell, then the child
def tg1a.nm.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{q, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.nat_rem{r, sub}, scruts),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sub))),
      Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(0)),
        Mc.M.set(nr, Mc.M.c(Mc.I.zero())),
        Mc.M.make(nr, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(0))),
      sb]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrb, 1n+nr)
  +ds = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +s0 : Cg.Cg.Scrut = Cg.Cg.Scrut.nat_rem{r, sub}
  +sc0 : STM.STM.Sc = STM.STM.Sc{s0, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, _), STM.stm.HeadOk(Bk.Term.Lam{q, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(ds, Bk.Term.Lam{q, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(ds, Bk.Term.Lam{q, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  +np = STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, hpre1)
  +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
  +pf = tg1a.np.pf(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +p1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
  +p2 = Nat.is_le(mr, nregs)
  +p3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
  +pf3 = K.bool.and_l(p1 && p2 && p3, SX.sx.VmF(x, meta, st), pf)
  +hvm = K.bool.and_r(p1 && p2 && p3, SX.sx.VmF(x, meta, st), pf)
  +hz0 = K.bool.and_r(p1 && p2, p3, pf3)
  +har = K.bool.and_l(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hmr = K.bool.and_r(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hh = tg1a.np.hh(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hss = tg1a.np.ss(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hsc = K.bool.and_l(STM.stm.ScOk(x, meta, ar, nr, st, L, s0, q2, v), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
  +c = Lg.St.reg(st, r)
  +m = Lg.St.cells(st)
  +fd = Hp.Fd(2n, m, c)
  +val = U32.sub(fd, sub)
  +a = SS.EnvRegValid(ar, nr, r)
  +b = Hp.V.in(x, st, L, c)
  +t = U32.is_eq(Hp.Tg(m, c), Mc.T.nat())
  +le = U32.is_le(sub, fd)
  +e = C.Term.is_eq(v, Hp.V.nat(U32.to_nat(val)))
  +lv = El.Quan.live(q2)
  +hn = SS.V.held.at(x, meta, st, c, 0n, Hp.V.nat(U32.to_nat(fd)))
  +ai = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L)
  +h3 = K.bool.and_l(a && b && t && le && e, lv, K.bool.and_l((a && b && t && le && e) && lv, hn, K.bool.and_l(((a && b && t && le && e) && lv) && hn, ai, hsc)))
  +ev : {v == Hp.V.nat(U32.to_nat(val)) : Bk.Term} = C.term.is_eq_ok(v, Hp.V.nat(U32.to_nat(val)), K.bool.and_r(a && b && t && le, e, h3))
  +hab = K.bool.and_l(a && b, t, K.bool.and_l(a && b && t, le, K.bool.and_l(a && b && t && le, e, h3)))
  +herv = K.bool.and_l(a, b, hab)
  +hin = K.bool.and_r(a, b, hab)
  +hn0 = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Rs, sp, fs, hh)
  +hlt_r : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), SE.se.env_reg_lt(ar, nr, r, herv, har),
      SE.se.nat_le_of_lt(nr, Lg.St.nregs(st), K.bool.and_l(Nat.is_lt(nr, Lg.St.nregs(st)), Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)),
        tg1a.mko.lt(x, meta, nregs, ar, nr, mrb, st, L, Rs, sp, fs, hh, har, hmr))))
  +hlts = tg1a.mko.lt(x, meta, nregs, ar, nr, mrb, st, L, Rs, sp, fs, hh, har, hmr)
  +hdst = K.bool.and_l(Nat.is_lt(nr, Lg.St.nregs(st)), Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)), hlts)
  +hta = K.bool.and_r(Nat.is_lt(nr, Lg.St.nregs(st)), Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)), hlts)
  +hreg = ST.st.reg_some(st, r, hlt_r)
  +hic = tg1a.in_is_cell(x, meta, nregs, st, L, Rs, sp, fs, c, hh, hin)
  +e1 = Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sub))
  +he1 : {Cr.Cir.eval.in(True{}, e1, st) == Some{val} : Maybe<&2, U32>} =
    OP2.ops2.ev_op(st, Cr.Cir.Op.sub{}, Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sub), fd, sub, OP2.ops2.ev_fk(st, r, c, 2n, hreg, hic), {==})
  +hfit = tg1a.fits_nat(q, v, Hp.V.nat(U32.to_nat(val)), ev, IP.st.vnat.data(U32.to_nat(val)))
  +hpo = tg1a.np.po(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hvv : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} =
    K.bool.or_r(Bool.not(El.Quan.live(q2)), El.Eval.vals(ds, v, False{}),
      (%Equal.sym(Bk.Term, v, Hp.V.nat(U32.to_nat(val)), ev) : {El.Eval.vals(ds, _, False{}) == True{} : Bool};
        IP.st.vnat.vals(ds, U32.to_nat(val))))
  kp = tg1a.kid.p(ds, SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, nr, s0, es, ss2, hhd1, hfit, _ => hvv,
    w => tg1a.stk_ctx(x, meta, extra, ctx, sbody, fx, p_args, hpo, w), hw1)
  Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
    st, p_args, rs_caller, sp, fs, bd, st2)
  TMK.tmk.nat.pre(extra, tg1a.mk_of(x, meta, extra, ctx, sbody, fx, st, nregs, L, Rs, sp, fs, hh, hvm, kb),
    x, meta, nregs, ar, nr, st, L, Rs, sp, fs, bd, q, body, v, e1, val,
    Cr.Cir.Stmt.seq{sb, Cr.Cir.Stmt.nop{}}, Q, hvm, hdst, hta, hh, tg1a.mko.ne(ar, nr, har), hz0, he1, ev, her,
    +s2 => p => tg1a.own.k(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, s0, body, sb, mrb, ulb, hs,
      st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, np, kp, er, tb, hfr, s2, p))

def tg1a.nm.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body},
    Mc.M.do([Mc.M.set(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sub))),
      Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(0)),
        Mc.M.set(nr, Mc.M.c(Mc.I.zero())),
        Mc.M.make(nr, Mc.M.c(Mc.M.h.nat()), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(0))),
      sb]), Cg.Cg.nat_max(mrb, 1n+nr), ulb, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.nm.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sub, body, sb, mrb, ulb, hs,
      st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.nat_rem{r, sub}, scruts, escr), kb)

def tg1a.nm.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, False{}, m),
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
    Cg.Cg.bind_out(m, o => Cg.Cg.out.bind_nat(Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o))):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      tg1a.nm.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sub, body, sb, mrb, ulb, hm, kb)

# bind_nat_rem with sub != 0 (a fresh nat cell for the remainder, or the zero image cell)
def tg1a.nr.make(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +f: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +hz: {U32.is_zero(sub) == False{} : Bool}, +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
    Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
      o => Cg.Cg.out.bind_nat(Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o))):
  match ih:
    case STM.STM.IH{fn}:
      tg1a.nm.m(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sub, body,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        fn(Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body}), kb)

# z = U32.is_zero(sub)
def tg1a.nr.top(z: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +f: Nat,
  +q: Bk.Quan, +r: Nat, +sub: U32, +ez: {U32.is_zero(sub) == z : Bool}, +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  hma: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, False{}, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body}))),
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
    Cg.Cg.tbr.bool(U32.is_zero(sub), u => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})), u => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
      o => Cg.Cg.out.bind_nat(Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o)))):
  match z:
    case True{}:
      (%Equal.sym(Bool, U32.is_zero(sub), True{}, ez) :
        STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
          Cg.Cg.tbr.bool(_, u => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})), u => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
      o => Cg.Cg.out.bind_nat(Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o))));
        tg1a.nr.mm(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sub, K.u32.is_zero_t(sub, ez), body, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})), hma))
    case False{}:
      (%Equal.sym(Bool, U32.is_zero(sub), False{}, ez) :
        STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{r, sub}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
          Cg.Cg.tbr.bool(_, u => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})), u => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
      o => Cg.Cg.out.bind_nat(Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o))));
        tg1a.nr.make(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, f, q, r, sub, ez, body, ih, kb))

# bind_word_val (a word cell of the remaining bits, the image's WNil, or a cached byte)
def tg1a.wv.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sh: U32, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{q, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.word_val{r, sh}, scruts),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([
      Mc.M.set(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sh))),
      Mc.M.set(Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx)), Mc.M.shr(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh))),
      Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(0)), Mc.M.set(nr, Mc.M.c(Mc.I.wnil())),
        Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(8)), Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx))))),
          Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.g(Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx)))))),
      sb]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrb, 1n+nr)
  +ds = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +s0 : Cg.Cg.Scrut = Cg.Cg.Scrut.word_val{r, sh}
  +sc0 : STM.STM.Sc = STM.STM.Sc{s0, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, _), STM.stm.HeadOk(Bk.Term.Lam{q, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(ds, Bk.Term.Lam{q, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(ds, Bk.Term.Lam{q, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  +np = STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, hpre1)
  +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
  +pf = tg1a.np.pf(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +p1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
  +p2 = Nat.is_le(mr, nregs)
  +p3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
  +pf3 = K.bool.and_l(p1 && p2 && p3, SX.sx.VmF(x, meta, st), pf)
  +hvm = K.bool.and_r(p1 && p2 && p3, SX.sx.VmF(x, meta, st), pf)
  +hz0 = K.bool.and_r(p1 && p2, p3, pf3)
  +har = K.bool.and_l(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hmr = K.bool.and_r(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hh = tg1a.np.hh(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hss = tg1a.np.ss(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hsc = K.bool.and_l(STM.stm.ScOk(x, meta, ar, nr, st, L, s0, q2, v), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
  +c = Lg.St.reg(st, r)
  +m = Lg.St.cells(st)
  +w = Hp.Fd(2n, m, c)
  +bits = Hp.Fd(3n, m, c)
  +va = U32.sub(w, sh)
  +vbits = U32.shrn(bits, U32.to_nat(sh))
  +a = SS.EnvRegValid(ar, nr, r)
  +b = Hp.V.in(x, st, L, c)
  +t = U32.is_eq(Hp.Tg(m, c), Mc.T.word())
  +wo = Hp.V.word.ok(w, bits)
  +le = U32.is_le(sh, w)
  +e = C.Term.is_eq(v, Hp.V.word(U32.to_nat(va), vbits))
  +lv = El.Quan.live(q2)
  +h3 = K.bool.and_l(a && b && t && wo && le && e, lv, hsc)
  +ev : {v == Hp.V.word(U32.to_nat(va), vbits) : Bk.Term} = C.term.is_eq_ok(v, Hp.V.word(U32.to_nat(va), vbits), K.bool.and_r(a && b && t && wo && le, e, h3))
  +h5 = K.bool.and_l(a && b && t && wo && le, e, h3)
  +hle = K.bool.and_r(a && b && t && wo, le, h5)
  +h4 = K.bool.and_l(a && b && t && wo, le, h5)
  +hwo = K.bool.and_r(a && b && t, wo, h4)
  +hab = K.bool.and_l(a && b, t, K.bool.and_l(a && b && t, wo, h4))
  +herv = K.bool.and_l(a, b, hab)
  +hin = K.bool.and_r(a, b, hab)
  +h32 = K.bool.and_l(U32.is_le(w, 32), U32.is_zero(U32.shrn(bits, U32.to_nat(w))), hwo)
  +hlts = tg1a.mko.lt(x, meta, nregs, ar, nr, mrb, st, L, Rs, sp, fs, hh, har, hmr)
  +hdst = K.bool.and_l(Nat.is_lt(nr, Lg.St.nregs(st)), Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)), hlts)
  +hlt_r : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), SE.se.env_reg_lt(ar, nr, r, herv, har), SE.se.nat_le_of_lt(nr, Lg.St.nregs(st), hdst))
  +h66 : {Nat.is_le(6n+ar, 7n+ar) == True{} : Bool} = SE.se.nat_le_add_l(1n, ar)
  +htb : {Nat.is_lt(Cg.Cg.r.tb(ar), Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(Cg.Cg.r.tb(ar), nr, Lg.St.nregs(st),
      SE.se.nat_lt_of_succ_le(Cg.Cg.r.tb(ar), nr, SE.se.nat_le_trans(6n+ar, 7n+ar, nr, h66, har)),
      SE.se.nat_le_of_lt(nr, Lg.St.nregs(st), hdst))
  +hreg = ST.st.reg_some(st, r, hlt_r)
  +hic = tg1a.in_is_cell(x, meta, nregs, st, L, Rs, sp, fs, c, hh, hin)
  +e1 = Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sh))
  +e2 = Mc.M.shr(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh))
  +vb = Cr.Cir.op.eval(Cr.Cir.Op.shr_u{}, bits, sh)
  +he1 : {Cr.Cir.eval.in(True{}, e1, st) == Some{va} : Maybe<&2, U32>} =
    OP2.ops2.ev_op(st, Cr.Cir.Op.sub{}, Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sh), w, sh, OP2.ops2.ev_fk(st, r, c, 2n, hreg, hic), {==})
  +s1 = Lg.St.set(st, Cg.Cg.r.ta(ar), va)
  +he2 : {Cr.Cir.eval.in(True{}, e2, s1) == Some{vb} : Maybe<&2, U32>} =
    OP2.ops2.ev_op(s1, Cr.Cir.Op.shr_u{}, Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh), bits, sh,
      TMK.tmk.ev_fk_set(st, Cg.Cg.r.ta(ar), va, r, c, 3n, hreg, hic, TMK.tmk.env_ne_ta(ar, nr, r, herv)), {==})
  +hfit = tg1a.fits_nat(q, v, Hp.V.word(U32.to_nat(va), vbits), ev, IP.st.vword.data(U32.to_nat(va), vbits))
  +hpo = tg1a.np.po(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hvv : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} =
    K.bool.or_r(Bool.not(El.Quan.live(q2)), El.Eval.vals(ds, v, False{}),
      (%Equal.sym(Bk.Term, v, Hp.V.word(U32.to_nat(va), vbits), ev) : {El.Eval.vals(ds, _, False{}) == True{} : Bool};
        IP.st.vword.vals(ds, U32.to_nat(va), vbits)))
  kp = tg1a.kid.p(ds, SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, nr, s0, es, ss2, hhd1, hfit, _ => hvv,
    w => tg1a.stk_ctx(x, meta, extra, ctx, sbody, fx, p_args, hpo, w), hw1)
  Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
    st, p_args, rs_caller, sp, fs, bd, st2)
  TMK.tmk.word.pre(extra, tg1a.mk_of(x, meta, extra, ctx, sbody, fx, st, nregs, L, Rs, sp, fs, hh, hvm, kb),
    x, meta, nregs, ar, nr, st, L, Rs, sp, fs, bd, q, body, v, e1, e2, va, vb, vbits,
    Cr.Cir.Stmt.seq{sb, Cr.Cir.Stmt.nop{}}, Q, hvm, hdst, htb, hh, tg1a.mko.ne(ar, nr, har), hz0, he1, he2, ev,
    hnz => TMK.tmk.shr_eq(w, sh, bits, h32, hle, TMK.tmk.nz(va, hnz)),
    _ => TMK.tmk.wok.sh(w, sh, bits, hwo, hle),
    her,
    +s2 => p => tg1a.own.k(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, s0, body, sb, mrb, ulb, hs,
      st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, np, kp, er, tb, hfr, s2, p))

def tg1a.wv.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sh: U32, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{r, sh}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body},
    Mc.M.do([
      Mc.M.set(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sh))),
      Mc.M.set(Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx)), Mc.M.shr(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh))),
      Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(0)), Mc.M.set(nr, Mc.M.c(Mc.I.wnil())),
        Mc.M.if(Mc.M.eq(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.c(8)), Mc.M.set(nr, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx))))),
          Mc.M.make(nr, Mc.M.c(Mc.M.h.word()), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))), Mc.M.g(Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx)))))),
      sb]), Cg.Cg.nat_max(mrb, 1n+nr), ulb, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.wv.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sh, body, sb, mrb, ulb, hs,
      st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.word_val{r, sh}, scruts, escr), kb)

def tg1a.wv.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +sh: U32, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, False{}, m),
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{r, sh}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
    Cg.Cg.bind_out(m, o => Cg.Cg.out.bind_word(Cg.Cg.ctx.arity(ctx), r, sh, nr, nr, o))):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      tg1a.wv.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sh, body, sb, mrb, ulb, hm, kb)

# the inc op of the def's kit
def tg1a.inc_of(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +st: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SE.IncSS(extra):
  match fx:
    case STM.STM.Fx{_, _, _, _, _, _}:
          ST.st.pair_elim(SE.IncSS(extra), SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx), SE.IncSS(extra),
            STM.stm.kit.op(x, meta, extra, ctx, kb, st, nregs, L, rs, sp, fs, hh, hvm), i => _ => i)

# the term of a con_tail scrutinee
def tg1a.ct.vt(mvt: Maybe<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +st: Cr.Cir.State, +ct: U32, +v: Bk.Term,
  +h: {SS.ScrutValOk.con_tail(mvt, ds, st, ct, v) == True{} : Bool}, -G: Type,
  k: @+vt:Bk.Term -> @+et:{mvt == Some{vt} : Maybe<&2, Bk.Term>} ->
    @+hrc:{Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct, 0n) == True{} : Bool} ->
    @+hv:{El.Eval.vals(ds, vt, False{}) == True{} : Bool} ->
    @+ev:{v == Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term} -> G) -> G:
  match mvt:
    case None{}:
      K.bool.ff(G, h)
    case Some{+vt}:
      +a = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), ct, 0n)
      +b = El.Eval.vals(ds, vt, False{})
      +c = C.Term.is_eq(v, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}})
      +hab = K.bool.and_l(a && b, c, h)
      k(vt, {==}, K.bool.and_l(a, b, hab), K.bool.and_r(a, b, hab),
        C.term.is_eq_ok(v, Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}}, K.bool.and_r(a && b, c, h)))

# bind_con_tail once the quantity fits: inc rt; a new Tup{Q1, rt's term, unit} into nr; the body
def tg1a.ct.core(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +rt: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd1: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2})) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  +hfit: {El.Quan.fits(q, v) == True{} : Bool},
  kb: STM.stm.KL(x, meta, extra, ctx)) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  +mr = Cg.Cg.nat_max(mrb, 1n+nr)
  +ds = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +s0 : Cg.Cg.Scrut = Cg.Cg.Scrut.con_tail{rt}
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}
  +np = STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, hpre1)
  +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
  +pf = tg1a.np.pf(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +p1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
  +p2 = Nat.is_le(mr, nregs)
  +p3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
  +pf3 = K.bool.and_l(p1 && p2 && p3, SX.sx.VmF(x, meta, st), pf)
  +hvm = K.bool.and_r(p1 && p2 && p3, SX.sx.VmF(x, meta, st), pf)
  +hz0 = K.bool.and_r(p1 && p2, p3, pf3)
  +har = K.bool.and_l(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hmr = K.bool.and_r(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hh = tg1a.np.hh(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hss = tg1a.np.ss(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hsc = K.bool.and_l(STM.stm.ScOk(x, meta, ar, nr, st, L, s0, q2, v), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
  +P1 = SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +P2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, Con{sc0, ss2})
  +P3 = Nat.is_le(next_p, ar)
  +P4 = (SS.LiveVarsOk(es, Bk.Term.Lam{q, body}, 0n) && STM.stm.ScVals(ds, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2}))
  +P5 = STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Lam{q, body})
  +P6 = SG.tg5.Sg(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +P7 = STM.stm.ScRt(Con{sc0, ss2}, st, Rs)
  +hP1 = K.bool.and_l(P1, P2, K.bool.and_l(P1 && P2, P3, K.bool.and_l(P1 && P2 && P3, P4, K.bool.and_l(P1 && P2 && P3 && P4, P5,
    K.bool.and_l(P1 && P2 && P3 && P4 && P5, P6, K.bool.and_l(P1 && P2 && P3 && P4 && P5 && P6, P7, hpre1))))))
  +hb64 = SX.sx.roots64(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hP1)
  +c = Lg.St.reg(st, rt)
  +m = Lg.St.cells(st)
  +a1 = SS.EnvRegValid(ar, nr, rt)
  +a2 = Hp.V.in(x, st, L, c)
  +a3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L)
  +a4 = SS.ScrutValOk.con_tail(SS.V.at(x, meta, st, c, 0n), ds, st, c, v)
  +lv = El.Quan.live(q2)
  +h4 = K.bool.and_l(a1 && a2 && a3 && a4, lv, hsc)
  +htl = K.bool.and_r(a1 && a2 && a3, a4, h4)
  +h3 = K.bool.and_l(a1 && a2 && a3, a4, h4)
  +hai = K.bool.and_r(a1 && a2, a3, h3)
  +herv = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, h3))
  +hin = K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, h3))
  +hlts = tg1a.mko.lt(x, meta, nregs, ar, nr, mrb, st, L, Rs, sp, fs, hh, har, hmr)
  +hdst = K.bool.and_l(Nat.is_lt(nr, Lg.St.nregs(st)), Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)), hlts)
  +hlt_r : {Nat.is_lt(rt, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(rt, nr, Lg.St.nregs(st), SE.se.env_reg_lt(ar, nr, rt, herv, har), SE.se.nat_le_of_lt(nr, Lg.St.nregs(st), hdst))
  +hreg = ST.st.reg_some(st, rt, hlt_r)
  +hpo = tg1a.np.po(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
    st, p_args, rs_caller, sp, fs, bd, st2)
  G : Type = SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), st, Q)
  tg1a.ct.vt(SS.V.at(x, meta, st, c, 0n), ds, st, c, v, htl, G,
    +vt => +et => +hrc => +hvals => +ev =>
      +t1 = {Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
      +his : {Hp.V.is(SS.V.at(x, meta, st, c, 0n), vt) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st, c, 0n), Some{vt}, et) : {Hp.V.is(_, vt) == True{} : Bool};
          C.term.is_eq_refl(vt))
      +hheld = K.bool.and_i(Hp.V.is(SS.V.at(x, meta, st, c, 0n), vt), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), his, hrc)
      +hv0 = K.bool.and_i(SS.V.held.at(x, meta, st, c, 0n, vt) && a2, a3, K.bool.and_i(SS.V.held.at(x, meta, st, c, 0n, vt), a2, hheld, hin), hai)
      +hvt1 : {El.Eval.vals(ds, t1, False{}) == True{} : Bool} = K.bool.and_i(El.Eval.vals(ds, vt, False{}), True{}, hvals, {==})
      +hvv : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} =
        K.bool.or_r(Bool.not(El.Quan.live(q2)), El.Eval.vals(ds, v, False{}),
          (%Equal.sym(Bk.Term, v, t1, ev) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hvt1))
      kp = tg1a.kid.p(ds, SE.se.ctx.self_k(ctx), sbody, p_args, next_p, q, q2, v, body, nr, s0, es, ss2, hhd1, hfit, _ => hvv,
        w => tg1a.stk_ctx(x, meta, extra, ctx, sbody, fx, p_args, hpo, w), hw1)
      ST.st.pair_elim(STM.STM.Kit<x, meta, extra, ctx>, STM.STM.Kit<x, meta, extra, ctx>, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)),
        STM.stm.kl.two(x, meta, extra, ctx, kb), k1 => k2 =>
        TMK.tmk.ct.pre(extra, tg1a.inc_of(x, meta, extra, ctx, sbody, fx, st, nregs, L, Rs, sp, fs, hh, hvm, k1),
          tg1a.mk_of(x, meta, extra, ctx, sbody, fx, st, nregs, L, Rs, sp, fs, hh, hvm, k2),
          x, meta, nregs, ar, nr, st, L, Rs, sp, fs, bd, q, body, rt, c, vt,
          Cr.Cir.Stmt.seq{sb, Cr.Cir.Stmt.nop{}}, Q, hvm, hdst, hh, tg1a.mko.ne(ar, nr, har), hz0, hreg, hv0, hb64, hvals, her,
          +s2 => p =>
            p2 : TMK.tmk.MkP(x, meta, nregs, ar, nr, st, Rs, sp, fs, bd, v, body, s2) =
              (%Equal.sym(Bk.Term, v, t1, ev) : TMK.tmk.MkP(x, meta, nregs, ar, nr, st, Rs, sp, fs, bd, _, body, s2); p)
            tg1a.own.k(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, s0, body, sb, mrb, ulb, hs,
              st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, np, kp, er, tb, hfr, s2, p2))))

# bind_con_tail at Q0 or Q1 (every term fits)

def tg1a.ct.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +rt: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{q, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.con_tail{rt}, scruts),
  hq: @+v:Bk.Term -> {El.Quan.fits(q, v) == True{} : Bool},
  kb: STM.stm.KL(x, meta, extra, ctx)) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrb, 1n+nr)
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{q, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, _), STM.stm.HeadOk(Bk.Term.Lam{q, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{q, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg1a.ct.core(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, rt, body, sb, mrb, ulb, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1, er, tb, hfr, her, hq(v), kb)

# bind_con_tail at Q2: b = El.Term.is_data(v)
def tg1a.ct.q2.br(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rt: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}) == True{} : Bool},
  +hhd1: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2})) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2})) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{Bk.Quan.Q2{}, body}, bd),
  +hb: {El.Term.is_data(v) == b : Bool},
  +hvv: {Bool.not(El.Quan.live(q2)) || El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool},
  kb: STM.stm.KL(x, meta, extra, ctx)) -> SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned), Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb])), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match b:
    case True{}:
      tg1a.ct.core(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, Bk.Quan.Q2{}, rt, body, sb, mrb, ulb, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1, er, tb, hfr, her, hb, kb)
    case False{}:
      +mr = Cg.Cg.nat_max(mrb, 1n+nr)
      +np = STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}, hpre1)
      +hpo = tg1a.np.po(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}, np)
      tg1a.stuck_go(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, owned, ulb, loop_in, st, L, es,
        Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}, eown, np,
        tg1a.w2_ff(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), sbody, p_args, next_p, Bk.Quan.Q2{}, q2, v, body, nr, Cg.Cg.Scrut.con_tail{rt}, es, ss2, hb,
          _ => hvv, w => tg1a.stk_ctx(x, meta, extra, ctx, sbody, fx, p_args, hpo, w), hw1), STM.stm.kl.kit(x, meta, extra, ctx, kb))

# bind_con_tail at Q2: the data flag of rt's cell first
def tg1a.ct.q2.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rt: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrb, 1n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, ss)) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  er: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{Bk.Quan.Q2{}, body}, bd),
  shp: tg1a.Sh(ss, Cg.Cg.Scrut.con_tail{rt}, scruts),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.flag(Mc.M.g(rt), Mc.F.data()), Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned)), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrb, 1n+nr)
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.con_tail{rt}, q2, v}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{Bk.Quan.Q2{}, body}) == True{} : Bool}; hpre)
  +hhd1 : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{sc0, ss2}), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, Con{sc0, ss2})) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, Con{sc0, ss2})) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, _), STM.stm.HeadOk(Bk.Term.Lam{Bk.Quan.Q2{}, body}, _)) || SG.tg5.Ef(Bk.Term.Lam{Bk.Quan.Q2{}, body}, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Lam{Bk.Quan.Q2{}, body}, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  +ds = Hp.Cx.ds(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +q : Bk.Quan = Bk.Quan.Q2{}
  +s0 : Cg.Cg.Scrut = Cg.Cg.Scrut.con_tail{rt}
  +np = STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, hpre1)
  +Rs = SX.sx.Roots(st, os, p_args, rs_caller)
  +pf = tg1a.np.pf(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +p1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
  +p2 = Nat.is_le(mr, nregs)
  +p3 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
  +pf3 = K.bool.and_l(p1 && p2 && p3, SX.sx.VmF(x, meta, st), pf)
  +har = K.bool.and_l(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hmr = K.bool.and_r(p1, p2, K.bool.and_l(p1 && p2, p3, pf3))
  +hh = tg1a.np.hh(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hss = tg1a.np.ss(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, np)
  +hsc = K.bool.and_l(STM.stm.ScOk(x, meta, ar, nr, st, L, s0, q2, v), STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
  +c = Lg.St.reg(st, rt)
  +m = Lg.St.cells(st)
  +a1 = SS.EnvRegValid(ar, nr, rt)
  +a2 = Hp.V.in(x, st, L, c)
  +a3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L)
  +a4 = SS.ScrutValOk.con_tail(SS.V.at(x, meta, st, c, 0n), ds, st, c, v)
  +lv = El.Quan.live(q2)
  +h4 = K.bool.and_l(a1 && a2 && a3 && a4, lv, hsc)
  +htl = K.bool.and_r(a1 && a2 && a3, a4, h4)
  +h3 = K.bool.and_l(a1 && a2 && a3, a4, h4)
  +herv = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, h3))
  +hin = K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, h3))
  +hlts = tg1a.mko.lt(x, meta, nregs, ar, nr, mrb, st, L, Rs, sp, fs, hh, har, hmr)
  +hdst = K.bool.and_l(Nat.is_lt(nr, Lg.St.nregs(st)), Nat.is_lt(Cg.Cg.r.ta(ar), Lg.St.nregs(st)), hlts)
  +hlt_r : {Nat.is_lt(rt, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(rt, nr, Lg.St.nregs(st), SE.se.env_reg_lt(ar, nr, rt, herv, har), SE.se.nat_le_of_lt(nr, Lg.St.nregs(st), hdst))
  +hreg = ST.st.reg_some(st, rt, hlt_r)
  +hic = tg1a.in_is_cell(x, meta, nregs, st, L, Rs, sp, fs, c, hh, hin)
  +hev = tg1a.eval_flag(st, rt, c, hreg, hic)
  +fl = Hp.Fl(m, c, Mc.F.data())
  Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ulb, loop_in,
    st, p_args, rs_caller, sp, fs, bd, st2)
  +stk : Cr.Cir.Stmt = Cg.Cg.stuck(ar, owned)
  +MK : Cr.Cir.Stmt = Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb])
  G : Type = SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(fl)), stk, MK), st, Q)
  exb : G = tg1a.ct.vt(SS.V.at(x, meta, st, c, 0n), ds, st, c, v, htl, G,
    +vt => +et => +hrc => +hvals => +ev =>
      +t1 = {Bk.Term.Tup{Bk.Quan.Q1{}, vt, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
      +his : {Hp.V.is(SS.V.at(x, meta, st, c, 0n), vt) == True{} : Bool} =
        (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.at(x, meta, st, c, 0n), Some{vt}, et) : {Hp.V.is(_, vt) == True{} : Bool};
          C.term.is_eq_refl(vt))
      +hheld = K.bool.and_i(Hp.V.is(SS.V.at(x, meta, st, c, 0n), vt), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), his, hrc)
      +hd = SE.se.cq.data_of_held(x, meta, st, c, 0n, vt, hheld)
      +hdv : {El.Term.is_data(v) == El.Term.is_data(vt) : Bool} =
        (%Equal.sym(Bk.Term, v, t1, ev) : {El.Term.is_data(_) == El.Term.is_data(vt) : Bool};
          Equal.sym(Bool, El.Term.is_data(vt), Bool.and(El.Term.is_data(vt), True{}), OP2.ops2.and_true_sym(El.Term.is_data(vt))))
      +efl : {fl == El.Term.is_data(v) : Bool} =
        Equal.trans(Bool, fl, El.Term.is_data(vt), El.Term.is_data(v), hd, Equal.sym(Bool, El.Term.is_data(v), El.Term.is_data(vt), hdv))
      +hvt1 : {El.Eval.vals(ds, t1, False{}) == True{} : Bool} = K.bool.and_i(El.Eval.vals(ds, vt, False{}), True{}, hvals, {==})
      +hvv : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} =
        K.bool.or_r(Bool.not(El.Quan.live(q2)), El.Eval.vals(ds, v, False{}),
          (%Equal.sym(Bk.Term, v, t1, ev) : {El.Eval.vals(ds, _, False{}) == True{} : Bool}; hvt1))
      (%Equal.sym(Bool, fl, El.Term.is_data(v), efl) :
        SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), stk, MK), st, Q);
        tg1a.ct.q2.br(El.Term.is_data(v), x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, rt, body, sb, mrb, ulb, hs,
          st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1, er, tb, hfr, her, {==}, hvv, kb)))
  SE.se.exec.if(x, bd, R.Funcs(extra), Mc.M.flag(Mc.M.g(rt), Mc.F.data()), MK, stk, st, Bool.to_u32(fl), Q, hev, exb)

def tg1a.ct.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +rt: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hq: @+v:Bk.Term -> {El.Quan.fits(q, v) == True{} : Bool},
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  kb: STM.stm.KL(x, meta, extra, ctx)) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body},
    Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), Cg.Cg.nat_max(mrb, 1n+nr), ulb, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.ct.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, rt, body, sb, mrb, ulb, hs,
      st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.con_tail{rt}, scruts, escr), hq, kb)

def tg1a.ct.q2.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rt: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mrb: Nat, +ulb: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, sb, mrb, ulb, False{}),
  kb: STM.stm.KL(x, meta, extra, ctx)) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, owned, next_p, nr, Bk.Term.Lam{Bk.Quan.Q2{}, body},
    Mc.M.if(Mc.M.flag(Mc.M.g(rt), Mc.F.data()), Mc.M.do([Mc.M.inc(rt), Mc.M.make(nr, OP2.ops2.hE(rt), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned)), Cg.Cg.nat_max(mrb, 1n+nr), ulb, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    tg1a.ct.q2.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, rt, body, sb, mrb, ulb, hs,
      st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, er, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.con_tail{rt}, scruts, escr), kb)

def tg1a.ct.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  q: Bk.Quan, +rt: Nat, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, body, False{}, m),
  kb: STM.stm.KL(x, meta, extra, ctx)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, True{},
    Cg.Cg.bind_out(m, o => Cg.Cg.out.bind_con_tail(Cg.Cg.ctx.arity(ctx), q, owned, rt, nr, nr, o))):
  match q:
    case Bk.Quan.Q0{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.ct.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, Bk.Quan.Q0{}, rt, body, sb, mrb, ulb, v => {==}, hm, kb)
    case Bk.Quan.Q1{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.ct.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, Bk.Quan.Q1{}, rt, body, sb, mrb, ulb, v => {==}, hm, kb)
    case Bk.Quan.Q2{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.ct.q2.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, rt, body, sb, mrb, ulb, hm, kb)

def tg1a.case.bind_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1a.bc.m(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, body,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        fn(Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body}), kb)

def tg1a.case.bind_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1a.nr.top(U32.is_zero(sub), x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, f, q, r, sub, {==}, body,
        ih2, fn(Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body}), kb)

def tg1a.case.bind_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1a.bu.m(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, body,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        fn(Con{nr, env}, scruts, owned, next_p, 1n+nr, Cg.Cg.TTask.tree{body}))

def tg1a.case.bind_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rt: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1a.ct.m(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, rt, body,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        fn(Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body}), kb)

def tg1a.case.bind_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body})):
  match ih:
    case STM.STM.IH{fn}:
      tg1a.wv.m(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, sh, body,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        fn(Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body}), kb)

def tg1a.case.bind_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body})):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{},
      st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, eown, hpre, her, kb)

def tg1a.case.bind_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => er => tb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{},
      st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, eown, hpre, her, kb)
