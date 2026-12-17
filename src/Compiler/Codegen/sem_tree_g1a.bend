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
  +g4: {U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), Bool.pick(U32, loop_in, 1, 0)) == True{} : Bool},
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
      +c4 = U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(ar)), Bool.pick(U32, loop_in, 1, 0))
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
  +hlv: {SS.LiveVarsOk(es, t, 0n) == True{} : Bool},
  +hnm: {STM.stm.NamesOk(Hp.Cx.ks(x), t) == True{} : Bool}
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
  +p4 = SS.LiveVarsOk(es, t, 0n)
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +h1 : {p1 == True{} : Bool} =
    K.bool.and_i(e && q2 && q3 && q4 && q5 && q6, q7,
      K.bool.and_i(e && q2 && q3 && q4 && q5, q6,
        K.bool.and_i(e && q2 && q3 && q4, q5,
          K.bool.and_i(e && q2 && q3, q4,
            K.bool.and_i(e && q2, q3, K.bool.and_i(e, q2, he, hmr), hag), him), hrm), hmem), hvm)
  K.bool.and_i(p1 && p2 && p3 && p4, p5,
    K.bool.and_i(p1 && p2 && p3, p4,
      K.bool.and_i(p1 && p2, p3, K.bool.and_i(p1, p2, h1, hss), hnp), hlv), hnm)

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

# bind_cell, q not Q2: the statement is the body's
def tg1a.bc.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hq: {U32.is_eq(Mc.Img.quan(q), 2) == False{} : Bool},
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hhd1: {El.Quan.lives_as(q, q2) && (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(body, 0n))) == True{} : Bool},
  +hall: {STM.stm.AllLive(ss2) == True{} : Bool},
  hw1: STM.stm.Rch(Hp.Cx.ds(x), El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(Bk.Term.Lam{q, body}, SS.EnvItems.terms(es),
    Con{El.Arg{q2, v}, List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))})),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Lam{q, body}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs,
    bd, Bk.Term.Lam{q, body}>
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{+pp, +hss, +hnp, +hlv, +hnm}:
      match pp:
        case STM.STM.PP{+ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ds = Hp.Cx.ds(x)
              +ar = Cg.Cg.ctx.arity(ctx)
              +E = SS.EnvItems.terms(es)
              +rest = List.append(&2, El.Arg, STM.stm.args(ss2), SS.ArgsDrop(next_p, p_args))
              +hla = K.bool.and_l(El.Quan.lives_as(q, q2), El.Quan.live(q) || Bool.not(Cg.Cg.free_in(body, 0n)), hhd1)
              +hbd : {El.Quan.binds(q, q2, v) == True{} : Bool} =
                K.bool.and_i(El.Quan.lives_as(q, q2), El.Quan.fits(q, v), hla, tg1a.fits_nq2(q, v, hq))
              hw2 : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk(body, Con{v, E}, rest)) =
                (%hbd : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk.if(_, El.Eval.walk(body, Con{v, E}, rest))); hw1)
              +sok = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v)
              +hsc = K.bool.and_l(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +hss2 = K.bool.and_r(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +es2 : List<&2, SS.EnvItem> = Con{SS.EnvItem{r, El.Quan.live(q2), v}, es}
              +g8b : {SS.EnvOk(x, meta, ar, nr, st, L, es2) == True{} : Bool} =
                K.bool.and_i(sok, SS.EnvOk(x, meta, ar, nr, st, L, es), hsc, g8)
              +he2 = tg1a.ep_mk(x, meta, nregs, ctx, nr, loop_in, st, L, es2, os, p_args, rs_caller, sp, fs,
                g1, g2, g3, g4, g5, g6, g7, g8b, g9)
              +X = Bool.not(Cg.Cg.free_in(body, 0n))
              +hlv0 : {SS.LiveVarsOk(es, body, 1n) == True{} : Bool} =
                (%tg1a.lvo_lam(es, q, body, 0n) : {_ == True{} : Bool}; hlv)
              +hlv2 : {SS.LiveVarsOk(es2, body, 0n) == True{} : Bool} =
                K.bool.and_i(El.Quan.live(q2) || X, SS.LiveVarsOk(es, body, 1n), tg1a.lv_head(q, q2, X, hhd1), hlv0)
              +hpre2 = tg1a.pre_mk(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es2, ss2, os, p_args, rs_caller, sp, fs,
                bd, body, he2, hmr, hag, him, hrm, hmem, hvm, hss2, hnp, hlv2, hnm)
              +eenv2 : {SS.EnvItems.regs(es2) == Con{r, env} : List<&2, Nat>} =
                Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{r, z}, SS.EnvItems.regs(es), env, eenv)
              hs(st, L, es2, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv2, escr2, eown, hpre2, hall, hw2, tb, hfr,
                tg1a.eroom_lam(L, q, body, bd, her))

def tg1a.bc.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hq: {U32.is_eq(Mc.Img.quan(q), 2) == False{} : Bool},
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, True{}, STM.stm.BindOk(Bk.Term.Lam{q, body}, ss), STM.stm.HeadOk(Bk.Term.Lam{q, body}, ss)) == True{} : Bool},
  hw: STM.stm.W(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, ss, next_p, p_args, sbody),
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
  +hbo : {El.Quan.lives_as(q, q2) && (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(body, 0n))) && STM.stm.AllLive(ss2) == True{} : Bool} =
    (%ess : {STM.stm.BindOk(Bk.Term.Lam{q, body}, _) == True{} : Bool}; hhd)
  +hhd1 = K.bool.and_l(El.Quan.lives_as(q, q2) && (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(body, 0n))), STM.stm.AllLive(ss2), hbo)
  +hall = K.bool.and_r(El.Quan.lives_as(q, q2) && (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(body, 0n))), STM.stm.AllLive(ss2), hbo)
  hw1 : STM.stm.W(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, Con{sc0, ss2}, next_p, p_args, sbody) =
    (%ess : STM.stm.W(Hp.Cx.ds(x), Bk.Term.Lam{q, body}, es, _, next_p, p_args, sbody); hw)
  tg1a.bc.fin(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, q, r, body, sb, mr, ul, hq, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown,
    q2, v, ss2, escr2, hhd1, hall, hw1, tb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd,
      Bk.Term.Lam{q, body}, hpre1))

def tg1a.bc.sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan, +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hq: {U32.is_eq(Mc.Img.quan(q), 2) == False{} : Bool},
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{q, body}, sb, mr, ul, True{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => tb => hfr => her =>
    tg1a.bc.go(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, q, r, body, sb, mr, ul, hq, hs, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, tb, hfr, her,
      tg1a.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, escr))

# bind_cell, q = Q2: a data-flag check first (open: needs is_cell of the scrutinee cell)
def tg1a.bc.q2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +body: Bk.Term, +sb: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hs: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, sb, mr, ul, False{})) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{Bk.Quan.Q2{}, body},
    Mc.M.if(Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned)), mr, ul, True{}):
  ?TODO

def tg1a.bc.m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  q: Bk.Quan, +r: Nat, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, Con{r, env}, scruts, owned, next_p, nr, body, False{}, m)) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    Bk.Term.Lam{q, body}, True{}, Cg.Cg.bind_out(m, o => Cg.Cg.out.bind_cell(Cg.Cg.ctx.arity(ctx), q, r, owned, o))):
  match q:
    case Bk.Quan.Q0{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.bc.sok(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Quan.Q0{}, r, body, sb, mrb, ulb, {==}, hm)
    case Bk.Quan.Q1{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.bc.sok(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Quan.Q1{}, r, body, sb, mrb, ulb, {==}, hm)
    case Bk.Quan.Q2{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
          tg1a.bc.q2(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, body, sb, mrb, ulb, hm)

# =============================================================================
# The cases
# =============================================================================

def tg1a.case.bind_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body})):
  match ih:
    case STM.STM.IH{+fn}:
      tg1a.bc.m(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, q, r, body,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        fn(Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body}))

def tg1a.case.bind_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  ?TODO

def tg1a.case.bind_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body})):
  ?TODO

def tg1a.case.bind_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body})):
  ?TODO

def tg1a.case.bind_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body})):
  ?TODO

def tg1a.case.bind_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body})):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => tb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{},
      st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, eown, hpre, her)

def tg1a.case.bind_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => tb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{},
      st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, eown, hpre, her)
