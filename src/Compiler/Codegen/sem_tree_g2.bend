# compiler: Cg.tree cases nat_arms_cons, mat_chain_nil, mat_chain_cons (helper file of agent treeG2)
# =================================================================================================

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
import ./sem_tree_g5s.bend as SG
import ./sem_tree_eval.bend as STE
import ./sem_tree_main.bend as STM

# =============================================================================
# Bool and Nat helpers
# =============================================================================

def tg2.sw_pre(E: Bool, a: Bool, +b: Bool, +r1: Bool, +r2: Bool, +r3: Bool, +r4: Bool, +r5: Bool, +r6: Bool,
  +r7: Bool, +r8: Bool, +r9: Bool, +r10: Bool, +r11: Bool,
  +h: {E && a && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 && r10 && r11 == True{} : Bool},
  +hab: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
  {E && b && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 && r10 && r11 == True{} : Bool}:
  match E:
    case False{}:
      K.bool.ff({False{} && b && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 && r10 && r11 == True{} : Bool}, h)
    case True{}:
      match a:
        case False{}:
          K.bool.ff({True{} && b && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 && r10 && r11 == True{} : Bool}, h)
        case True{}:
          %Equal.sym(Bool, b, True{}, hab) : {True{} && _ && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 && r10 && r11 == True{} : Bool}
          h

def tg2.sw_first5(a: Bool, +b: Bool, +r1: Bool, +r2: Bool, +r3: Bool, +r4: Bool, +r5: Bool,
  +h: {a && r1 && r2 && r3 && r4 && r5 == True{} : Bool},
  +hab: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
  {b && r1 && r2 && r3 && r4 && r5 == True{} : Bool}:
  match a:
    case False{}:
      K.bool.ff({b && r1 && r2 && r3 && r4 && r5 == True{} : Bool}, h)
    case True{}:
      %Equal.sym(Bool, b, True{}, hab) : {_ && r1 && r2 && r3 && r4 && r5 == True{} : Bool}
      h

def tg2.imp_max_l(+a: Nat, +b: Nat, +c: Nat) ->
  {Bool.or(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(a, c)) == True{} : Bool}:
  K.bool.case(Nat.is_le(Cg.Cg.nat_max(a, b), c),
    {Bool.or(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(a, c)) == True{} : Bool},
    +ht => K.bool.or_r(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(a, c), SE.se.nat_max_le_l(a, b, c, ht)),
    +hf => K.bool.or_l(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(a, c), K.bool.not_f(Nat.is_le(Cg.Cg.nat_max(a, b), c), hf)))

def tg2.imp_max_r(+a: Nat, +b: Nat, +c: Nat) ->
  {Bool.or(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(b, c)) == True{} : Bool}:
  K.bool.case(Nat.is_le(Cg.Cg.nat_max(a, b), c),
    {Bool.or(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(b, c)) == True{} : Bool},
    +ht => K.bool.or_r(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(b, c), SE.se.nat_max_le_r(a, b, c, ht)),
    +hf => K.bool.or_l(Bool.not(Nat.is_le(Cg.Cg.nat_max(a, b), c)), Nat.is_le(b, c), K.bool.not_f(Nat.is_le(Cg.Cg.nat_max(a, b), c), hf)))

def tg2.imp_or_l(a: Bool, +b: Bool) -> {Bool.or(Bool.not(a), a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def tg2.imp_or_r(a: Bool, b: Bool) -> {Bool.or(Bool.not(b), a || b) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# =============================================================================
# Weakening of a node's promise in mr (up) and ul (true wins)
# =============================================================================

def tg2.of_ul(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +ul2: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State,
  +hul: {Bool.or(Bool.not(ul), ul2) == True{} : Bool},
  h: ST.TreePost.of(code_n, x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
) -> ST.TreePost.of(code_n, x, meta, nregs, self_k, ar, qm, ul2, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  match code_n:
    case 0n:
      (+L2, h1) = h
      (+p2, h2) = h1
      (+hb, rel) = h2
      +hb2 = tg2.sw_first5(ul, ul2, U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.cont(ar)), 1),
        SS.LoopOk(True{}, Lg.St.reg(st2, Cg.Cg.r.loop(ar)), p2), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p2),
        SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st2, p2), rs_caller), sp, fs, []),
        SS.MemOk(x, st, st2, L2, bd), hb, hul)
      (L2, (p2, (hb2, rel)))
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n+p:
      Empty.absurd(ST.TreePost.of(5n+p, x, meta, nregs, self_k, ar, qm, ul2, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), h)

def tg2.post_ul(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +ul2: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State,
  +hul: {Bool.or(Bool.not(ul), ul2) == True{} : Bool},
  h: ST.TreePost(x, meta, nregs, self_k, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
) -> ST.TreePost(x, meta, nregs, self_k, ar, qm, ul2, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  (+hfa, ho) = h
  (hfa, tg2.of_ul(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, ul, ul2, loop_in,
    st, p_args, rs_caller, sp, fs, bd, st2, hul, ho))

def tg2.sok_wk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +mr2: Nat, +ul: Bool, +ul2: Bool,
  +hmr: {Bool.or(Bool.not(Nat.is_le(mr2, nregs)), Nat.is_le(mr, nregs)) == True{} : Bool},
  +hul: {Bool.or(Bool.not(ul), ul2) == True{} : Bool},
  +hb: Bool,
  h: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, s, mr, ul, hb)
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, s, mr2, ul2, hb):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her =>
    +hp1 = tg2.sw_pre(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs),
      Nat.is_le(mr2, nregs), Nat.is_le(mr, nregs),
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)),
      SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)),
      (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)), STM.stm.NamesOk(Hp.Cx.ks(x), t),
      SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p),
      STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)),
      hp, hmr)
    ex = h(st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp1, hhd, hw, hrt, htb, hfr, her)
    ST.st.exec.wk(x, bd, R.Funcs(extra), s, st,
      st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
        st, p_args, rs_caller, sp, fs, bd, st2),
      st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul2, loop_in,
        st, p_args, rs_caller, sp, fs, bd, st2),
      st2 => q => tg2.post_ul(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, ul2, loop_in,
        st, p_args, rs_caller, sp, fs, bd, st2, hul, q),
      ex)

def tg2.aok_wk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  arms: List<&2, Bk.Term>, stmts: List<&2, Cr.Cir.Stmt>, +mr: Nat, +mr2: Nat, +ul: Bool, +ul2: Bool,
  +hmr: {Bool.or(Bool.not(Nat.is_le(mr2, nregs)), Nat.is_le(mr, nregs)) == True{} : Bool},
  +hul: {Bool.or(Bool.not(ul), ul2) == True{} : Bool},
  h: STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arms, stmts, mr, ul)
) -> STM.stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arms, stmts, mr2, ul2):
  match arms stmts:
    case Con{+a, ra} Con{+s, rs}:
      (h1, h2) = h
      (tg2.sok_wk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a, s, mr, mr2, ul, ul2, hmr, hul, False{}, h1),
       tg2.aok_wk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, ra, rs, mr, mr2, ul, ul2, hmr, hul, h2))
    case Con{_, _} Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      Unit{}
    case Nil{} Nil{}:
      Unit{}

def tg2.arms_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +arm: Bk.Term, +rest: List<&2, Bk.Term>, m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.ArmsOut>,
  h1: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arm, False{}, m1),
  h2: STM.stm.AMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rest, m2)
) -> STM.stm.AMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Con{arm, rest}, Cg.Cg.arms_out.cons(m1, m2)):
  match m1 m2:
    case Some{Cg.Cg.Out{+s1, +mr1, _, _, _, +ul1, _}} Some{Cg.Cg.ArmsOut{+ss, +mr2, _, _, _, +ul2, _}}:
      (tg2.sok_wk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arm, s1, mr1, Cg.Cg.nat_max(mr1, mr2), ul1, ul1 || ul2,
         tg2.imp_max_l(mr1, mr2, nregs), tg2.imp_or_l(ul1, ul2), False{}, h1),
       tg2.aok_wk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rest, ss, mr2, Cg.Cg.nat_max(mr1, mr2), ul2, ul1 || ul2,
         tg2.imp_max_r(mr1, mr2, nregs), tg2.imp_or_r(ul1, ul2), h2))
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}

# one use of the IH box
def tg2.ihf(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +f: Nat,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +task: Cg.Cg.TTask
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, task, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, task)):
  match ih:
    case STM.STM.IH{fn}:
      fn(env, scruts, owned, next_p, nr, task)

# =============================================================================
# collect_mats with no arms
# =============================================================================

def tg2.mats_nil(m: Cg.Cg.Mats) -> Bool:
  match m:
    case Cg.Cg.Mats{Nil{}, _}:
      True{}
    case Cg.Cg.Mats{Con{_, _}, _}:
      False{}

def tg2.mats_miss(m: Cg.Cg.Mats) -> Bk.Term:
  match m:
    case Cg.Cg.Mats{_, mi}:
      mi

def tg2.mc_cons_ne(+id: U32, +hh: Bk.Term, r: Cg.Cg.Mats, +miss: Bk.Term,
  +e: {Cg.Cg.mats.cons(id, hh, r) == Cg.Cg.Mats{Nil{}, miss} : Cg.Cg.Mats}) -> Empty:
  match r:
    case Cg.Cg.Mats{+a, +mi}:
      K.bool.ff(Empty, Equal.cong(Cg.Cg.Mats, Bool, z => tg2.mats_nil(z),
        Cg.Cg.Mats{Con{Cg.Cg.MatArm{id, hh}, a}, mi}, Cg.Cg.Mats{Nil{}, miss}, e))

def tg2.cm_nil(t: Bk.Term, +ids: Mc.Img.Trie, +miss: Bk.Term,
  +h: {Cg.Cg.collect_mats(t, ids) == Cg.Cg.Mats{Nil{}, miss} : Cg.Cg.Mats}) -> {t == miss : Bk.Term}:
  match t:
    case Bk.Term.Mat{+k, +hh, +m}:
      Empty.absurd({Bk.Term.Mat{k, hh, m} == miss : Bk.Term},
        tg2.mc_cons_ne(Mc.Img.trie.find(ids, k), hh, Cg.Cg.collect_mats(m, ids), miss, h))
    case Bk.Term.Var{+i}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Var{i}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Ref{+k}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Ref{k}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Ann{+a, +b}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Ann{a, b}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Let{+q, +a, +b}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Let{q, a, b}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Typ{+a}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Typ{a}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Min{+a, +b}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Min{a, b}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.All{+q, +a, +b}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.All{q, a, b}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Lam{+q, +a}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Lam{q, a}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.App{+q, +a, +b}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.App{q, a, b}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Sig{+q, +a, +b}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Sig{q, a, b}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Tup{+q, +a, +b}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Tup{q, a, b}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Prj{+a}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Prj{a}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Enu{+ks}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Enu{ks}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Lab{+k}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Lab{k}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Efq{}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Efq{}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Eql{+a, +b, +c}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Eql{a, b, c}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Rfl{}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Rfl{}}, Cg.Cg.Mats{Nil{}, miss}, h)
    case Bk.Term.Rwt{+a, +b, +c}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_miss(z), Cg.Cg.Mats{Nil{}, Bk.Term.Rwt{a, b, c}}, Cg.Cg.Mats{Nil{}, miss}, h)

def tg2.chain_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +miss: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  h: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, scruts}},
    owned, next_p, nr, miss, False{}, m)
) -> STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, Nil{}, miss, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      +t => +hcm => +j => +q1 => +q2 => +pay => +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp =>
      +fs => +bd => +loop_in => +e1 => +e2 => +e3 => +hrl => +hrlt => +hlab => +hal => +hp => hw => hrt => htb => hfr => her =>
        +et : {t == miss : Bk.Term} = tg2.cm_nil(t, Cg.Cg.ctx.ids(ctx), miss, hcm)
        +ss2 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}
        +e2b : {STM.stm.scs(ss2) == Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, scruts}} : List<&2, Cg.Cg.Scrut>} =
          Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, z}},
            STM.stm.scs(ss), scruts, e2)
        +hp2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, miss) == True{} : Bool} =
          (%et : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, _) == True{} : Bool}; hp)
        hw2 : STM.stm.W2(Hp.Cx.ds(x), miss, es, ss2, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
          (%et : STM.stm.W2(Hp.Cx.ds(x), _, es, ss2, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
        +hal2 : {Bool.pick(Bool, False{}, STM.stm.BindOk(miss, ss2), STM.stm.HeadOk(miss, ss2)) || SG.tg5.Ef(miss, List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} =
          (%et : {STM.stm.AllLive(ss2) || SG.tg5.Ef(_, 2n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool}; hal)
        her2 : SS.ERoom(L, miss, bd) = (%et : SS.ERoom(L, _, bd); her)
        h(st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2b, e3, hp2, hal2, hw2, hrt, htb, hfr, her2)

# =============================================================================
# The cases
# =============================================================================

def tg2.case.nat_arms_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +arm: Bk.Term,
  +rest: List<&2, Bk.Term>,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}})):
  tg2.arms_cons(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arm, rest,
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{arm})),
    Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest})),
    tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{arm}),
    tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih2, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest}))

def tg2.case.mat_chain_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat,
  +rpay: Nat,
  +rlid: Nat,
  +sm: U32,
  +miss: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss})):
  +sc2 : List<&2, Cg.Cg.Scrut> = Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, scruts}}
  tg2.chain_nil(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, miss,
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, sc2, owned, next_p, nr, Cg.Cg.TTask.tree{miss})),
    tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, sc2, owned, next_p, nr, Cg.Cg.TTask.tree{miss}))

# =============================================================================
# mat_chain_cons
# =============================================================================

# Bool helpers
def tg2.pre7(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, +b2: Bool, +d2: Bool, +e2: Bool, +f2: Bool, +g2: Bool,
  +h: {a && b && c && d && e && f && g == True{} : Bool},
  +hb: {Bool.or(Bool.not(b), b2) == True{} : Bool},
  +hd: {Bool.or(Bool.not(d), d2) == True{} : Bool},
  +he: {Bool.or(Bool.not(e), e2) == True{} : Bool},
  +hf: {Bool.or(Bool.not(f), f2) == True{} : Bool},
  +hg: {Bool.or(Bool.not(g), g2) == True{} : Bool}) ->
  {a && b2 && c && d2 && e2 && f2 && g2 == True{} : Bool}:
  match a b c d e f g:
    case True{} True{} True{} True{} True{} True{} True{}:
      %Equal.sym(Bool, b2, True{}, hb) : {True{} && _ && True{} && d2 && e2 && f2 && g2 == True{} : Bool}
      %Equal.sym(Bool, d2, True{}, hd) : {True{} && True{} && True{} && _ && e2 && f2 && g2 == True{} : Bool}
      %Equal.sym(Bool, e2, True{}, he) : {True{} && True{} && True{} && True{} && _ && f2 && g2 == True{} : Bool}
      %Equal.sym(Bool, f2, True{}, hf) : {True{} && True{} && True{} && True{} && True{} && _ && g2 == True{} : Bool}
      %Equal.sym(Bool, g2, True{}, hg) : {True{} && True{} && True{} && True{} && True{} && True{} && _ == True{} : Bool}
      {==}
    case False{} _ _ _ _ _ _:
      K.bool.ff({False{} && b2 && c && d2 && e2 && f2 && g2 == True{} : Bool}, h)
    case True{} False{} _ _ _ _ _:
      K.bool.ff({True{} && b2 && c && d2 && e2 && f2 && g2 == True{} : Bool}, h)
    case True{} True{} False{} _ _ _ _:
      K.bool.ff({True{} && b2 && False{} && d2 && e2 && f2 && g2 == True{} : Bool}, h)
    case True{} True{} True{} False{} _ _ _:
      K.bool.ff({True{} && b2 && True{} && d2 && e2 && f2 && g2 == True{} : Bool}, h)
    case True{} True{} True{} True{} False{} _ _:
      K.bool.ff({True{} && b2 && True{} && d2 && e2 && f2 && g2 == True{} : Bool}, h)
    case True{} True{} True{} True{} True{} False{} _:
      K.bool.ff({True{} && b2 && True{} && d2 && e2 && f2 && g2 == True{} : Bool}, h)
    case True{} True{} True{} True{} True{} True{} False{}:
      K.bool.ff({True{} && b2 && True{} && d2 && e2 && f2 && g2 == True{} : Bool}, h)

def tg2.imp_sgx_h(eh: Bool, em: Bool, sh: Bool, sm: Bool, l: Bool) ->
  {Bool.or(Bool.not(((eh && em) || ((eh || sh) && (em || sm))) || l), (eh || sh) || l) == True{} : Bool}:
  match eh em sh sm l:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def tg2.imp_sgx_m(eh: Bool, em: Bool, sh: Bool, sm: Bool, l: Bool) ->
  {Bool.or(Bool.not(((eh && em) || ((eh || sh) && (em || sm))) || l), (em || sm) || l) == True{} : Bool}:
  match eh em sh sm l:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def tg2.imp_sg_h(eh: Bool, em: Bool, sh: Bool, sm: Bool) ->
  {Bool.or(Bool.not((eh && em) || ((eh || sh) && (em || sm))), eh || sh) == True{} : Bool}:
  match eh em sh sm:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def tg2.imp_sg_m(eh: Bool, em: Bool, sh: Bool, sm: Bool) ->
  {Bool.or(Bool.not((eh && em) || ((eh || sh) && (em || sm))), em || sm) == True{} : Bool}:
  match eh em sh sm:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def tg2.imp_and_r(a: Bool, b: Bool) -> {Bool.or(Bool.not(a && b), b) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def tg2.imp_and3_2(a: Bool, b: Bool, c: Bool) -> {Bool.or(Bool.not(a && b && c), b) == True{} : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def tg2.imp_and3_3(a: Bool, b: Bool, c: Bool) -> {Bool.or(Bool.not(a && b && c), c) == True{} : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def tg2.al_h(a: Bool, b: Bool, c: Bool, d: Bool, +h: {(a && b) || (c && d) == True{} : Bool}) ->
  {b || c == True{} : Bool}:
  match a b c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      K.bool.ff({False{} || True{} == True{} : Bool}, h)
    case True{} False{} False{} True{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h)
    case True{} False{} False{} False{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h)
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      K.bool.ff({True{} || True{} == True{} : Bool}, h)
    case False{} True{} False{} True{}:
      K.bool.ff({True{} || False{} == True{} : Bool}, h)
    case False{} True{} False{} False{}:
      K.bool.ff({True{} || False{} == True{} : Bool}, h)
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      K.bool.ff({False{} || True{} == True{} : Bool}, h)
    case False{} False{} False{} True{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h)
    case False{} False{} False{} False{}:
      K.bool.ff({False{} || False{} == True{} : Bool}, h)

def tg2.al_m(a: Bool, b: Bool, c: Bool, d: Bool, +h: {(a && b) || (c && d) == True{} : Bool}) ->
  {(a && b) || d == True{} : Bool}:
  match a b c d:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      K.bool.ff({(True{} && False{}) || False{} == True{} : Bool}, h)
    case True{} False{} False{} True{}:
      K.bool.ff({(True{} && False{}) || True{} == True{} : Bool}, h)
    case True{} False{} False{} False{}:
      K.bool.ff({(True{} && False{}) || False{} == True{} : Bool}, h)
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      K.bool.ff({(False{} && True{}) || False{} == True{} : Bool}, h)
    case False{} True{} False{} True{}:
      K.bool.ff({(False{} && True{}) || True{} == True{} : Bool}, h)
    case False{} True{} False{} False{}:
      K.bool.ff({(False{} && True{}) || False{} == True{} : Bool}, h)
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      K.bool.ff({(False{} && False{}) || False{} == True{} : Bool}, h)
    case False{} False{} False{} True{}:
      K.bool.ff({(False{} && False{}) || True{} == True{} : Bool}, h)
    case False{} False{} False{} False{}:
      K.bool.ff({(False{} && False{}) || False{} == True{} : Bool}, h)

def tg2.mp(a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +h: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
  {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.bool.ff({b == True{} : Bool}, ha)

def tg2.imp_and_l(a: Bool, b: Bool) -> {Bool.or(Bool.not(a && b), a) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the call is stuck when the def body's walk reaches no walk (copied from tg1a)
def tg2.stuck_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  +e: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}, h: SS.Eval.stuck(ds, u)) -> SS.Eval.stuck(ds, t):
  (+k, r1) = h
  (+v, r2) = r1
  (+es, r3) = r2
  (1n+k, (v, ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, e) : {El.Eval.run(k, ds, _) == Some{v} : Maybe<Bk.Term>}; es), r3)))

def tg2.stuck_of(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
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
      tg2.stuck_step(ds, SS.CallTerm(sk, p_args), u1, STE.ste.call_step(ds, sk, n, T, sbody, o, p_args, u1, hg, hv, e), h)

def tg2.stk_none(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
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
      tg2.stuck_of(ds, sk, n, T, sbody, o, p_args, hg, hv, El.Eval.walk(sbody, Nil{}, p_args), {==}, r)

# Eval steps under a spine
def tg2.and_ff(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def tg2.unsome(m: Maybe<Bk.Term>, +d: Bk.Term) -> Bk.Term:
  match m:
    case Some{u}:
      u
    case None{}:
      d

def tg2.is_some(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def tg2.run_snoc(k: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>, +b: Bk.Term, +c: Bk.Term,
  +h: {El.Eval.run(k, ds, r) == Some{b} : Maybe<Bk.Term>},
  +e: {El.Eval.step(ds, b) == Some{c} : Maybe<Bk.Term>}) -> {El.Eval.run(1n+k, ds, r) == Some{c} : Maybe<Bk.Term>}:
  match k r:
    case 0n Some{+t}:
      +et = Equal.cong(Maybe<Bk.Term>, Bk.Term, z => tg2.unsome(z, t), Some{t}, Some{b}, h)
      (%Equal.sym(Bk.Term, t, b, et) : {El.Eval.step(ds, _) == Some{c} : Maybe<Bk.Term>}; e)
    case 0n None{}:
      K.bool.ff({El.Eval.run(1n, ds, None{}) == Some{c} : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => tg2.is_some(z), None{}, Some{b}, h))
    case 1n+m None{}:
      K.bool.ff({El.Eval.run(2n+m, ds, None{}) == Some{c} : Maybe<Bk.Term>},
        Equal.cong(Maybe<Bk.Term>, Bool, z => tg2.is_some(z), None{}, Some{b}, h))
    case 1n+m Some{+t}:
      tg2.run_snoc(m, ds, El.Eval.step(ds, t), b, c, h, e)

def tg2.steps_snoc(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, h: Pr.Steps(ds, a, b),
  +e: {El.Eval.step(ds, b) == Some{c} : Maybe<Bk.Term>}) -> Pr.Steps(ds, a, c):
  (+k, hk) = h
  +hr : {El.Eval.run(2n+k, ds, Some{a}) == Some{c} : Maybe<Bk.Term>} = tg2.run_snoc(1n+k, ds, Some{a}, b, c, hk, e)
  (1n+k, hr)

def tg2.step_spine(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>, +t: Bk.Term, +t2: Bk.Term,
  +e: {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, El.Term.spine(xs, t)) == Some{El.Term.spine(xs, t2)} : Maybe<Bk.Term>}:
  match xs:
    case Nil{}:
      e
    case Con{El.Arg{+q, +x}, +rest}:
      tg2.step_spine(ds, rest, Bk.Term.App{q, t, x}, Bk.Term.App{q, t2, x},
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{t2}, e) :
          {El.Eval.step.app(q, t, x, _, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}),
            El.Eval.redex(ds, q, t, x)) == Some{Bk.Term.App{q, t2, x}} : Maybe<Bk.Term>}; {==}))

def tg2.vals_app_mat(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term,
  +eh: {El.Term.head(f) == Bk.Term.Mat{k, a, b} : Bk.Term}) ->
  {El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == False{} : Bool}:
  +ok = El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))
  (%Equal.sym(Bk.Term, El.Term.head(f), Bk.Term.Mat{k, a, b}, eh) :
    {ok && El.Eval.waits(El.Eval.callWalk.head(ds, _, El.Term.args(Bk.Term.App{q, f, x}, Nil{}))) == False{} : Bool};
    tg2.and_ff(ok))

def tg2.stk_spine(+ds: List<&2, Bk.Def>, xs: List<&2, El.Arg>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term,
  +eh: {El.Term.head(f) == Bk.Term.Mat{k, a, b} : Bk.Term},
  +hs: {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, El.Term.spine(xs, Bk.Term.App{q, f, x})) == None{} : Maybe<Bk.Term>} &
  {El.Eval.vals(ds, El.Term.spine(xs, Bk.Term.App{q, f, x}), False{}) == False{} : Bool}:
  match xs:
    case Nil{}:
      (hs, tg2.vals_app_mat(ds, q, f, x, k, a, b, eh))
    case Con{El.Arg{+q2, +x2}, +rest}:
      +u : Bk.Term = Bk.Term.App{q, f, x}
      +hv = tg2.vals_app_mat(ds, q, f, x, k, a, b, eh)
      +hs2 : {El.Eval.step(ds, Bk.Term.App{q2, u, x2}) == None{} : Maybe<Bk.Term>} =
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), None{}, hs) :
          {El.Eval.step.app(q2, u, x2, _, El.Eval.vals(ds, u, False{}), El.Quan.live(q2), El.Eval.step(ds, x2), El.Eval.vals(ds, x2, False{}),
            El.Eval.redex(ds, q2, u, x2)) == None{} : Maybe<Bk.Term>};
          (%Equal.sym(Bool, El.Eval.vals(ds, u, False{}), False{}, hv) :
            {El.Eval.step.app(q2, u, x2, None{}, _, El.Quan.live(q2), El.Eval.step(ds, x2), El.Eval.vals(ds, x2, False{}),
              El.Eval.redex(ds, q2, u, x2)) == None{} : Maybe<Bk.Term>}; {==}))
      tg2.stk_spine(ds, rest, q2, u, x2, k, a, b, eh, hs2)

def tg2.stuck_fin(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +t: Bk.Term, hf: Pr.Steps(ds, ct, t),
  hsv: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} & {El.Eval.vals(ds, t, False{}) == False{} : Bool}) -> SS.Eval.stuck(ds, ct):
  (+n, en) = hf
  (s1, v1) = hsv
  (1n+n, (t, (en, (v1, s1))))

def tg2.stuck_fwd(+ds: List<&2, Bk.Def>, +ct: Bk.Term, +xs: List<&2, El.Arg>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  +k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term,
  +eh: {El.Term.head(f) == Bk.Term.Mat{k, a, b} : Bk.Term},
  +hs: {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>},
  hf: Pr.Steps(ds, ct, El.Term.spine(xs, Bk.Term.App{q, f, x}))) -> SS.Eval.stuck(ds, ct):
  tg2.stuck_fin(ds, ct, El.Term.spine(xs, Bk.Term.App{q, f, x}), hf, tg2.stk_spine(ds, xs, q, f, x, k, a, b, eh, hs))

# the Mat redex on a label
def tg2.st_mat_h(+ds: List<&2, Bk.Def>, q: Bk.Quan, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +hb: Bk.Term, +mb: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, +he: {Sd.Name.is_eq(j, k) == True{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, hb, mb}, Bk.Term.Lab{j}}) == Some{hb} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Mat{k, hb, mb}, Bk.Term.Lab{j}}) == Some{hb} : Maybe<Bk.Term>}, hl)
    case Bk.Quan.Q1{}:
      (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, he) :
        {Some{El.Eval.redex.pick(_, hb, Bk.Term.App{Bk.Quan.Q1{}, mb, Bk.Term.Lab{j}})} == Some{hb} : Maybe<Bk.Term>}; {==})
    case Bk.Quan.Q2{}:
      (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, he) :
        {Some{El.Eval.redex.pick(_, hb, Bk.Term.App{Bk.Quan.Q2{}, mb, Bk.Term.Lab{j}})} == Some{hb} : Maybe<Bk.Term>}; {==})

def tg2.st_mat_m(+ds: List<&2, Bk.Def>, q: Bk.Quan, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +hb: Bk.Term, +mb: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, +he: {Sd.Name.is_eq(j, k) == False{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, hb, mb}, Bk.Term.Lab{j}}) == Some{Bk.Term.App{q, mb, Bk.Term.Lab{j}}} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Mat{k, hb, mb}, Bk.Term.Lab{j}}) == Some{Bk.Term.App{Bk.Quan.Q0{}, mb, Bk.Term.Lab{j}}} : Maybe<Bk.Term>}, hl)
    case Bk.Quan.Q1{}:
      (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, he) :
        {Some{El.Eval.redex.pick(_, hb, Bk.Term.App{Bk.Quan.Q1{}, mb, Bk.Term.Lab{j}})} == Some{Bk.Term.App{Bk.Quan.Q1{}, mb, Bk.Term.Lab{j}}} : Maybe<Bk.Term>}; {==})
    case Bk.Quan.Q2{}:
      (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, he) :
        {Some{El.Eval.redex.pick(_, hb, Bk.Term.App{Bk.Quan.Q2{}, mb, Bk.Term.Lab{j}})} == Some{Bk.Term.App{Bk.Quan.Q2{}, mb, Bk.Term.Lab{j}}} : Maybe<Bk.Term>}; {==})

def tg2.st_mat_dead(+ds: List<&2, Bk.Def>, q: Bk.Quan, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +hb: Bk.Term, +mb: Bk.Term,
  +hl: {El.Quan.live(q) == False{} : Bool}) ->
  {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, hb, mb}, Bk.Term.Lab{j}}) == None{} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      K.bool.tf2({El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Mat{k, hb, mb}, Bk.Term.Lab{j}}) == None{} : Maybe<Bk.Term>}, True{}, {==}, hl)
    case Bk.Quan.Q2{}:
      K.bool.tf2({El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.Mat{k, hb, mb}, Bk.Term.Lab{j}}) == None{} : Maybe<Bk.Term>}, True{}, {==}, hl)

# W2 of a Mat node on a label scrutinee, to W2 of a child (rc: its walk, Pc: its spine, efc: its Ef)
def tg2.w2_inl(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  lv: Bool, +A: Bool, +efp: Bool, +efc: Bool, r: Maybe<Maybe<Bk.Term>>, rc: Maybe<Maybe<Bk.Term>>, +P0: Bk.Term, +Pc: Bk.Term,
  +er: {r == rc : Maybe<Maybe<Bk.Term>>},
  +hef: {Bool.or(Bool.not(efp), efc) == True{} : Bool},
  +hal: {(lv && A) || efp == True{} : Bool},
  +lvp: Bool, +lvc: Bool, +hlv: {Bool.or(Bool.not(lvp), lvc) == True{} : Bool},
  +hl: {lvp == True{} : Bool},
  w: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk.if(lv, r))
) -> Or(Or(STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), rc), Pr.Steps(ds, SS.CallTerm(sk, p_args), Pc)) & {lvc == True{} : Bool},
    SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {efc == True{} : Bool}):
  match lv:
    case True{}:
      Inl{(Inl{(%er : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); w)}, tg2.mp(lvp, lvc, hl, hlv))}
    case False{}:
      Inr{(tg2.stk_none(ds, sk, n, T, sbody, o, ar, qm, p_args, hg, hpo, w), tg2.mp(efp, efc, hal, hef))}

def tg2.w2_fwd(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +p_args: List<&2, El.Arg>,
  lv: Bool, +A: Bool, +efp: Bool, +efc: Bool, r: Maybe<Maybe<Bk.Term>>, rc: Maybe<Maybe<Bk.Term>>, +P0: Bk.Term, +Pc: Bk.Term,
  +er: {r == rc : Maybe<Maybe<Bk.Term>>},
  +hef: {Bool.or(Bool.not(efp), efc) == True{} : Bool},
  +hal: {(lv && A) || efp == True{} : Bool},
  +lvp: Bool, +lvc: Bool, +hlv: {Bool.or(Bool.not(lvp), lvc) == True{} : Bool},
  hst: @+e:{lv == True{} : Bool} -> {El.Eval.step(ds, P0) == Some{Pc} : Maybe<Bk.Term>},
  hdd: @+e:{lv == False{} : Bool} -> Pr.Steps(ds, SS.CallTerm(sk, p_args), P0) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  +hl: {lvp == True{} : Bool},
  f: Pr.Steps(ds, SS.CallTerm(sk, p_args), P0)
) -> Or(Or(STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), rc), Pr.Steps(ds, SS.CallTerm(sk, p_args), Pc)) & {lvc == True{} : Bool},
    SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {efc == True{} : Bool}):
  match lv:
    case True{}:
      Inl{(Inr{tg2.steps_snoc(ds, SS.CallTerm(sk, p_args), P0, Pc, f, hst({==}))}, tg2.mp(lvp, lvc, hl, hlv))}
    case False{}:
      Inr{(hdd({==}, f), tg2.mp(efp, efc, hal, hef))}

def tg2.w2_l(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  +lv: Bool, +A: Bool, +efp: Bool, +efc: Bool, r: Maybe<Maybe<Bk.Term>>, rc: Maybe<Maybe<Bk.Term>>, +P0: Bk.Term, +Pc: Bk.Term,
  +er: {r == rc : Maybe<Maybe<Bk.Term>>},
  +hef: {Bool.or(Bool.not(efp), efc) == True{} : Bool},
  +hal: {(lv && A) || efp == True{} : Bool},
  +lvp: Bool, +lvc: Bool, +hlv: {Bool.or(Bool.not(lvp), lvc) == True{} : Bool},
  hst: @+e:{lv == True{} : Bool} -> {El.Eval.step(ds, P0) == Some{Pc} : Maybe<Bk.Term>},
  hdd: @+e:{lv == False{} : Bool} -> Pr.Steps(ds, SS.CallTerm(sk, p_args), P0) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  +hl: {lvp == True{} : Bool},
  w0: Or(STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk.if(lv, r)), Pr.Steps(ds, SS.CallTerm(sk, p_args), P0))
) -> Or(Or(STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), rc), Pr.Steps(ds, SS.CallTerm(sk, p_args), Pc)) & {lvc == True{} : Bool},
    SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {efc == True{} : Bool}):
  match w0:
    case Inl{w}:
      tg2.w2_inl(ds, sk, n, T, sbody, o, ar, qm, p_args, hg, hpo, lv, A, efp, efc, r, rc, P0, Pc, er, hef, hal, lvp, lvc, hlv, hl, w)
    case Inr{f}:
      tg2.w2_fwd(ds, sk, sbody, p_args, lv, A, efp, efc, r, rc, P0, Pc, er, hef, hal, lvp, lvc, hlv, hst, hdd, hl, f)

def tg2.w2_mat(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +ar: Nat, +qm: U32, +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hpo: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool},
  +lv: Bool, +A: Bool, +efp: Bool, +efc: Bool, r: Maybe<Maybe<Bk.Term>>, rc: Maybe<Maybe<Bk.Term>>, +P0: Bk.Term, +Pc: Bk.Term,
  +er: {r == rc : Maybe<Maybe<Bk.Term>>},
  +hef: {Bool.or(Bool.not(efp), efc) == True{} : Bool},
  +hal: {(lv && A) || efp == True{} : Bool},
  +lvp: Bool, +lvc: Bool, +hlv: {Bool.or(Bool.not(lvp), lvc) == True{} : Bool},
  hst: @+e:{lv == True{} : Bool} -> {El.Eval.step(ds, P0) == Some{Pc} : Maybe<Bk.Term>},
  hdd: @+e:{lv == False{} : Bool} -> Pr.Steps(ds, SS.CallTerm(sk, p_args), P0) -> SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)),
  hw: Or(Or(STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk.if(lv, r)), Pr.Steps(ds, SS.CallTerm(sk, p_args), P0)) & {lvp == True{} : Bool},
    SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {efp == True{} : Bool})
) -> Or(Or(STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), rc), Pr.Steps(ds, SS.CallTerm(sk, p_args), Pc)) & {lvc == True{} : Bool},
    SS.Eval.stuck(ds, SS.CallTerm(sk, p_args)) & {efc == True{} : Bool}):
  match hw:
    case Inl{pl}:
      (w0, hl) = pl
      tg2.w2_l(ds, sk, n, T, sbody, o, ar, qm, p_args, hg, hpo, lv, A, efp, efc, r, rc, P0, Pc, er, hef, hal, lvp, lvc, hlv, hst, hdd, hl, w0)
    case Inr{p}:
      (stk, he) = p
      Inr{(stk, tg2.mp(efp, efc, he, hef))}

def tg2.w2_fx(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +p_args: List<&2, El.Arg>,
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +lv: Bool, +A: Bool, +efp: Bool, +efc: Bool, r: Maybe<Maybe<Bk.Term>>, rc: Maybe<Maybe<Bk.Term>>, +P0: Bk.Term, +Pc: Bk.Term,
  +er: {r == rc : Maybe<Maybe<Bk.Term>>},
  +hef: {Bool.or(Bool.not(efp), efc) == True{} : Bool},
  +hal: {(lv && A) || efp == True{} : Bool},
  +lvp: Bool, +lvc: Bool, +hlv: {Bool.or(Bool.not(lvp), lvc) == True{} : Bool},
  hst: @+e:{lv == True{} : Bool} -> {El.Eval.step(Hp.Cx.ds(x), P0) == Some{Pc} : Maybe<Bk.Term>},
  hdd: @+e:{lv == False{} : Bool} -> Pr.Steps(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), P0) -> SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)),
  hw: Or(Or(STM.stm.Rch(Hp.Cx.ds(x), El.Eval.walk(sbody, Nil{}, p_args), El.Eval.walk.if(lv, r)), Pr.Steps(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), P0)) & {lvp == True{} : Bool},
    SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)) & {efp == True{} : Bool})
) -> Or(Or(STM.stm.Rch(Hp.Cx.ds(x), El.Eval.walk(sbody, Nil{}, p_args), rc), Pr.Steps(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), Pc)) & {lvc == True{} : Bool},
    SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)) & {efc == True{} : Bool}):
  match fx:
    case STM.STM.Fx{+fn, +fT, +fo, +hdef, _, _}:
      tg2.w2_mat(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), fn, fT, sbody, fo, Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args,
        hdef, hpo, lv, A, efp, efc, r, rc, P0, Pc, er, hef, hal, lvp, lvc, hlv, hst, hdd, hw)
def tg2.lvx_h(lm: Bool, lb: Bool, sv1: Bool, svs: Bool, efb: Bool, efm: Bool,
  +hlv: {Bool.or(Bool.not(lm), lb) == True{} : Bool}) ->
  {Bool.or(Bool.not((lm && (sv1 && svs)) || (efb && efm)), (lb && svs) || efb) == True{} : Bool}:
  match lm lb sv1 svs efb efm:
    case True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{}:
      K.bool.ff({Bool.or(Bool.not((True{} && (True{} && True{})) || (False{} && True{})), (False{} && True{}) || False{}) == True{} : Bool}, hlv)
    case True{} False{} True{} True{} False{} False{}:
      K.bool.ff({Bool.or(Bool.not((True{} && (True{} && True{})) || (False{} && False{})), (False{} && True{}) || False{}) == True{} : Bool}, hlv)
    case True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      {==}

def tg2.lvx_m(lm: Bool, lmm: Bool, sv1: Bool, svs: Bool, efb: Bool, efm: Bool,
  +hlv: {Bool.or(Bool.not(lm), lmm) == True{} : Bool}) ->
  {Bool.or(Bool.not((lm && (sv1 && svs)) || (efb && efm)), (lmm && (sv1 && svs)) || efm) == True{} : Bool}:
  match lm lmm sv1 svs efb efm:
    case True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{}:
      K.bool.ff({Bool.or(Bool.not((True{} && (True{} && True{})) || (True{} && False{})), (False{} && (True{} && True{})) || False{}) == True{} : Bool}, hlv)
    case True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{}:
      K.bool.ff({Bool.or(Bool.not((True{} && (True{} && True{})) || (False{} && False{})), (False{} && (True{} && True{})) || False{}) == True{} : Bool}, hlv)
    case True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{}:
      {==}

def tg2.lvw_h(lm: Bool, lb: Bool, sv1: Bool, svs: Bool,
  +hlv: {Bool.or(Bool.not(lm), lb) == True{} : Bool}) ->
  {Bool.or(Bool.not(lm && (sv1 && svs)), lb && svs) == True{} : Bool}:
  match lm lb sv1 svs:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      K.bool.ff({Bool.or(Bool.not(True{} && (True{} && True{})), False{} && True{}) == True{} : Bool}, hlv)
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def tg2.lvw_m(lm: Bool, lmm: Bool, sv1: Bool, svs: Bool,
  +hlv: {Bool.or(Bool.not(lm), lmm) == True{} : Bool}) ->
  {Bool.or(Bool.not(lm && (sv1 && svs)), lmm && (sv1 && svs)) == True{} : Bool}:
  match lm lmm sv1 svs:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      K.bool.ff({Bool.or(Bool.not(True{} && (True{} && True{})), False{} && (True{} && True{})) == True{} : Bool}, hlv)
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

# one level of LiveVarsOk: (live || !(fh || fm)) && A  ->  (live || !fh) && B, and -> (live || !fm) && B
def tg2.imp_live_h(live: Bool, fh: Bool, fm: Bool, a: Bool, +b: Bool, +hab: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
  {Bool.or(Bool.not((live || Bool.not(fh || fm)) && a), (live || Bool.not(fh)) && b) == True{} : Bool}:
  match live fh fm a:
    case True{} _ _ True{}:
      %Equal.sym(Bool, b, True{}, hab) : {Bool.or(Bool.not(True{} && True{}), True{} && _) == True{} : Bool}
      {==}
    case True{} _ _ False{}:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Bool, b, True{}, hab) : {Bool.or(Bool.not(True{} && True{}), True{} && _) == True{} : Bool}
      {==}
    case False{} False{} False{} False{}:
      {==}

def tg2.imp_live_m(live: Bool, fh: Bool, fm: Bool, a: Bool, +b: Bool, +hab: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
  {Bool.or(Bool.not((live || Bool.not(fh || fm)) && a), (live || Bool.not(fm)) && b) == True{} : Bool}:
  match live fh fm a:
    case True{} _ _ True{}:
      %Equal.sym(Bool, b, True{}, hab) : {Bool.or(Bool.not(True{} && True{}), True{} && _) == True{} : Bool}
      {==}
    case True{} _ _ False{}:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      %Equal.sym(Bool, b, True{}, hab) : {Bool.or(Bool.not(True{} && True{}), True{} && _) == True{} : Bool}
      {==}
    case False{} False{} False{} False{}:
      {==}

def tg2.lvo_h(es: List<&2, SS.EnvItem>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +d: Nat) ->
  {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Mat{k, h, m}, d)), SS.LiveVarsOk(es, h, d)) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, +rest}:
      tg2.imp_live_h(live, Cg.Cg.free_in(h, d), Cg.Cg.free_in(m, d),
        SS.LiveVarsOk(rest, Bk.Term.Mat{k, h, m}, 1n+d), SS.LiveVarsOk(rest, h, 1n+d), tg2.lvo_h(rest, k, h, m, 1n+d))

def tg2.lvo_m(es: List<&2, SS.EnvItem>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +d: Nat) ->
  {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.Mat{k, h, m}, d)), SS.LiveVarsOk(es, m, d)) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, +rest}:
      tg2.imp_live_m(live, Cg.Cg.free_in(h, d), Cg.Cg.free_in(m, d),
        SS.LiveVarsOk(rest, Bk.Term.Mat{k, h, m}, 1n+d), SS.LiveVarsOk(rest, m, 1n+d), tg2.lvo_m(rest, k, h, m, 1n+d))

def tg2.mul_le(n: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(n, a), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      SE.se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, tg2.mul_le(p, a, b, h))

def tg2.eroom_le(+L: List<&2, U32>, +t: Bk.Term, +b: Bk.Term, bd: SS.Bound,
  +hs: {Nat.is_le(Pg.Term.size(b), Pg.Term.size(t)) == True{} : Bool},
  h: SS.ERoom(L, t, bd)) -> SS.ERoom(L, b, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      SE.se.nat_le_trans(Nat.add(n, Nat.mul(4n, Pg.Term.size(b))), Nat.add(n, Nat.mul(4n, Pg.Term.size(t))), cap,
        SE.se.nat_le_add_both(n, n, Nat.mul(4n, Pg.Term.size(b)), Nat.mul(4n, Pg.Term.size(t)), SE.se.nat_le_refl(n),
          tg2.mul_le(4n, Pg.Term.size(b), Pg.Term.size(t), hs)), h)

def tg2.eroom_h(+L: List<&2, U32>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, bd: SS.Bound,
  e: SS.ERoom(L, Bk.Term.Mat{k, h, m}, bd)) -> SS.ERoom(L, h, bd):
  tg2.eroom_le(L, Bk.Term.Mat{k, h, m}, h, bd,
    SE.se.nat_le_succ_r(Pg.Term.size(h), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), SE.se.nat_le_add_r(Pg.Term.size(h), Pg.Term.size(m))), e)

def tg2.eroom_m(+L: List<&2, U32>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, bd: SS.Bound,
  e: SS.ERoom(L, Bk.Term.Mat{k, h, m}, bd)) -> SS.ERoom(L, m, bd):
  tg2.eroom_le(L, Bk.Term.Mat{k, h, m}, m, bd,
    SE.se.nat_le_succ_r(Pg.Term.size(m), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), SE.se.nat_le_add_l(Pg.Term.size(h), Pg.Term.size(m))), e)

# label ids: find(ids, j) == find(ids, k) iff j == k (both labels of the image's names)
def tg2.mne(n: Maybe<&2, List<&2, Word(8n)>>, +lk: List<&2, Word(8n)>,
  +h: {SE.MaybeNameEq(n, lk) == True{} : Bool}) -> {n == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case Some{+j}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, j, lk, SE.se.name_eq_ok(j, lk, h))
    case None{}:
      K.bool.ff({None{} == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}, h)

def tg2.lab_id(+x: Hp.Cx, +ids: Mc.Img.Trie, +lk: List<&2, Word(8n)>,
  +hnm: {SE.LabOk(Hp.Cx.ks(x), lk) == True{} : Bool},
  +hids: {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie}) ->
  {Mc.Img.trie.find(ids, lk) == Mc.Img.id(Hp.Cx.ks(x), lk, 0) : U32}:
  +ks = Hp.Cx.ks(x)
  +lid = Mc.Img.id(ks, lk, 0)
  +hl1 = K.bool.and_l(U32.is_eq(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), lk), lid),
    SE.MaybeNameEq(Hp.V.name(ks, lid), lk), hnm)
  SE.se.u32_eq_ok(Mc.Img.trie.find(ids, lk), lid,
    (%Equal.sym(Mc.Img.Trie, ids, Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), hids) :
      {U32.is_eq(Mc.Img.trie.find(_, lk), lid) == True{} : Bool}; hl1))

def tg2.lab_name(+x: Hp.Cx, +ids: Mc.Img.Trie, +lk: List<&2, Word(8n)>,
  +hnm: {SE.LabOk(Hp.Cx.ks(x), lk) == True{} : Bool},
  +hids: {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie}) ->
  {Hp.V.name(Hp.Cx.ks(x), Mc.Img.trie.find(ids, lk)) == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}:
  +ks = Hp.Cx.ks(x)
  +lid = Mc.Img.id(ks, lk, 0)
  +hl2 = K.bool.and_r(U32.is_eq(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), lk), lid),
    SE.MaybeNameEq(Hp.V.name(ks, lid), lk), hnm)
  +eid = tg2.lab_id(x, ids, lk, hnm, hids)
  tg2.mne(Hp.V.name(ks, Mc.Img.trie.find(ids, lk)), lk,
    (%Equal.sym(U32, Mc.Img.trie.find(ids, lk), lid, eid) : {SE.MaybeNameEq(Hp.V.name(ks, _), lk) == True{} : Bool}; hl2))

def tg2.name_eq_iff(+ks: List<&2, List<&2, Word(8n)>>, +i1: U32, +i2: U32,
  +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>,
  +en1: {Hp.V.name(ks, i1) == Some{k1} : Maybe<&2, List<&2, Word(8n)>>},
  +ei1: {i1 == Mc.Img.id(ks, k1, 0) : U32},
  +en2: {Hp.V.name(ks, i2) == Some{k2} : Maybe<&2, List<&2, Word(8n)>>},
  +ei2: {i2 == Mc.Img.id(ks, k2, 0) : U32}) ->
  {U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool}:
  K.bool.case(U32.is_eq(i1, i2), {U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool},
    +ht => (
      +ei = SE.se.u32_eq_ok(i1, i2, ht)
      +em = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{k1}, Hp.V.name(ks, i1), Some{k2},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, i1), Some{k1}, en1),
          Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, i1), Hp.V.name(ks, i2), Some{k2},
            Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(ks, z), i1, i2, ei), en2))
      +ek = Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, z => Maybe.default(&2, List<&2, Word(8n)>, z, k1), Some{k1}, Some{k2}, em)
      Equal.trans(Bool, U32.is_eq(i1, i2), True{}, Sd.Name.is_eq(k1, k2), ht,
        Equal.sym(Bool, Sd.Name.is_eq(k1, k2), True{},
          (%ek : {Sd.Name.is_eq(k1, _) == True{} : Bool}; SE.se.name_eq_refl(k1))))),
    +hf => K.bool.case(Sd.Name.is_eq(k1, k2), {U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool},
      +hnt => (
        +ek = SE.se.name_eq_ok(k1, k2, hnt)
        +ei = Equal.trans(U32, i1, Mc.Img.id(ks, k1, 0), i2, ei1,
          Equal.trans(U32, Mc.Img.id(ks, k1, 0), Mc.Img.id(ks, k2, 0), i2,
            Equal.cong(List<&2, Word(8n)>, U32, z => Mc.Img.id(ks, z, 0), k1, k2, ek),
            Equal.sym(U32, i2, Mc.Img.id(ks, k2, 0), ei2)))
        K.bool.tf2({U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool}, U32.is_eq(i1, i2),
          (%ei : {U32.is_eq(i1, _) == True{} : Bool}; ST.st.u32_eq_refl(i1)), hf)),
      +hnf => Equal.trans(Bool, U32.is_eq(i1, i2), False{}, Sd.Name.is_eq(k1, k2), hf,
        Equal.sym(Bool, Sd.Name.is_eq(k1, k2), False{}, hnf))))

def tg2.lab_iff(+x: Hp.Cx, +ids: Mc.Img.Trie, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +hj: {SE.LabOk(Hp.Cx.ks(x), j) == True{} : Bool},
  +hk: {SE.LabOk(Hp.Cx.ks(x), k) == True{} : Bool},
  +hids: {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie}) ->
  {U32.is_eq(Mc.Img.trie.find(ids, j), Mc.Img.trie.find(ids, k)) == Sd.Name.is_eq(j, k) : Bool}:
  tg2.name_eq_iff(Hp.Cx.ks(x), Mc.Img.trie.find(ids, j), Mc.Img.trie.find(ids, k), j, k,
    tg2.lab_name(x, ids, j, hj, hids), tg2.lab_id(x, ids, j, hj, hids),
    tg2.lab_name(x, ids, k, hk, hids), tg2.lab_id(x, ids, k, hk, hids))

# the ids trie of the context, from the kit
def tg2.hids_op(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m, ctx)) ->
  {Cg.Cg.ctx.ids(ctx) == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +s2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (_, r1) = o
      (_, r2) = r1
      (_, cok) = r2
      (_, p1) = cok
      (_, p2) = p1
      (_, p3) = p2
      (_, p4) = p3
      (hid, _) = p4
      hid

def tg2.hids(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +st: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  kb: STM.STM.Kit<x, meta, extra, ctx>) ->
  {Cg.Cg.ctx.ids(ctx) == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie}:
  match fx:
    case STM.STM.Fx{_, _, _, _, _, _}:
          tg2.hids_op(x, meta, extra, Lg.St.cells(st), ctx, STM.stm.kit.op(x, meta, extra, ctx, kb, st, nregs, L, rs, sp, fs, hh, hvm))

# collect_mats of a Mat
def tg2.mats_hd_id(m: Cg.Cg.Mats) -> U32:
  match m:
    case Cg.Cg.Mats{Con{Cg.Cg.MatArm{i, _}, _}, _}:
      i
    case Cg.Cg.Mats{Nil{}, _}:
      0

def tg2.mats_hd_body(m: Cg.Cg.Mats) -> Bk.Term:
  match m:
    case Cg.Cg.Mats{Con{Cg.Cg.MatArm{_, b}, _}, _}:
      b
    case Cg.Cg.Mats{Nil{}, _}:
      Bk.Term.Efq{}

def tg2.mats_tl(m: Cg.Cg.Mats) -> Cg.Cg.Mats:
  match m:
    case Cg.Cg.Mats{Con{_, r}, mi}:
      Cg.Cg.Mats{r, mi}
    case Cg.Cg.Mats{Nil{}, mi}:
      Cg.Cg.Mats{Nil{}, mi}

def tg2.mc_id(+id: U32, +hh: Bk.Term, r: Cg.Cg.Mats, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +e: {Cg.Cg.mats.cons(id, hh, r) == Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss} : Cg.Cg.Mats}) -> {id == aid : U32}:
  match r:
    case Cg.Cg.Mats{+a, +mi}:
      Equal.cong(Cg.Cg.Mats, U32, z => tg2.mats_hd_id(z),
        Cg.Cg.Mats{Con{Cg.Cg.MatArm{id, hh}, a}, mi}, Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss}, e)

def tg2.mc_body(+id: U32, +hh: Bk.Term, r: Cg.Cg.Mats, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +e: {Cg.Cg.mats.cons(id, hh, r) == Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss} : Cg.Cg.Mats}) -> {hh == body : Bk.Term}:
  match r:
    case Cg.Cg.Mats{+a, +mi}:
      Equal.cong(Cg.Cg.Mats, Bk.Term, z => tg2.mats_hd_body(z),
        Cg.Cg.Mats{Con{Cg.Cg.MatArm{id, hh}, a}, mi}, Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss}, e)

def tg2.mc_tl(+id: U32, +hh: Bk.Term, r: Cg.Cg.Mats, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +e: {Cg.Cg.mats.cons(id, hh, r) == Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss} : Cg.Cg.Mats}) ->
  {r == Cg.Cg.Mats{rest, miss} : Cg.Cg.Mats}:
  match r:
    case Cg.Cg.Mats{+a, +mi}:
      Equal.cong(Cg.Cg.Mats, Cg.Cg.Mats, z => tg2.mats_tl(z),
        Cg.Cg.Mats{Con{Cg.Cg.MatArm{id, hh}, a}, mi}, Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss}, e)

def tg2.mc_cons_ne2(+id: U32, +hh: Bk.Term, r: Cg.Cg.Mats, +t: Bk.Term, +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +e: {Cg.Cg.Mats{Nil{}, t} == Cg.Cg.Mats{Con{Cg.Cg.MatArm{id, hh}, arms}, miss} : Cg.Cg.Mats}) -> Empty:
  K.bool.ff(Empty, Equal.cong(Cg.Cg.Mats, Bool, z => Bool.not(tg2.mats_nil(z)),
    Cg.Cg.Mats{Nil{}, t}, Cg.Cg.Mats{Con{Cg.Cg.MatArm{id, hh}, arms}, miss}, e))

# the arm obligation of a chain node, on the Mat term t = Mat{k, body, m0} with j == k
def tg2.ArmOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +body: Bk.Term,
  +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool
) -> Type:
  @+k:List<&2, Word(8n)> -> @+m0:Bk.Term ->
  @+j:List<&2, Word(8n)> -> @+q1:Bk.Quan -> @+q2:Bk.Quan -> @+pay:Bk.Term ->
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}) || SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool} ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, body, m0}) == True{} : Bool} ->
  STM.stm.W2(Hp.Cx.ds(x), body, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) ->
  SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  SS.ERoom(L, Bk.Term.Mat{k, body, m0}, bd) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2))

def tg2.AMb(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +body: Bk.Term, m: Maybe<&2, Cg.Cg.Out>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, s, mr, ul)

def tg2.arm_of_sok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +body: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  h: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, body, s, mr, ul, False{})
) -> tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, s, mr, ul):
  +k => +m0 => +j => +q1 => +q2 => +pay => +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp =>
  +fs => +bd => +loop_in => +e1 => +e2 => +e3 => +hal => +hp => hw => hrt => htb => hfr => her =>
    +ss1 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}
    +e2b : {STM.stm.scs(ss1) == Con{Cg.Cg.Scrut.cell{rpay}, scruts} : List<&2, Cg.Cg.Scrut>} =
      Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.cell{rpay}, z}, STM.stm.scs(ss), scruts, e2)
    +hp1 = tg2.pre7(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})) || SG.tg5.Ef(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{k, body, m0}), SG.tg5.Sg(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, st, SX.sx.Roots(st, os, p_args, rs_caller)),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), (SS.LiveVarsOk(es, body, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss})) || SG.tg5.Ef(body, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss})), STM.stm.NamesOk(Hp.Cx.ks(x), body), SG.tg5.Sg(body, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp,
      tg2.imp_and_r(STM.stm.ScOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss})),
      tg2.lvx_h(SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n), SS.LiveVarsOk(es, body, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), tg2.lvo_h(es, k, body, m0, 0n)),
      tg2.imp_and3_2(SE.LabOk(Hp.Cx.ks(x), k), STM.stm.NamesOk(Hp.Cx.ks(x), body), STM.stm.NamesOk(Hp.Cx.ks(x), m0)),
      tg2.imp_sgx_h(SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Sg1(body, 1n+List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)), SG.tg5.Sg1(m0, 2n+List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)), Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)),
      tg2.imp_and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{rlab}, st, SX.sx.Roots(st, os, p_args, rs_caller)), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}, st, SX.sx.Roots(st, os, p_args, rs_caller))))
    her1 = tg2.eroom_h(L, k, body, m0, bd, her)
    h(st, L, es, ss1, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2b, e3, hp1, hal, hw, hrt, htb, hfr, her1)

def tg2.arm_of_bail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +body: Bk.Term,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, Cg.Cg.bail(ctx, owned), nr, False{}):
  +k => +m0 => +j => +q1 => +q2 => +pay => +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp =>
  +fs => +bd => +loop_in => +e1 => +e2 => +e3 => +hal => +hp => hw => hrt => htb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{}, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args,
      rs_caller, sp, fs, bd, Bk.Term.Mat{k, body, m0}, e3, hp, her, kb)

def tg2.hd_ok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +body: Bk.Term, isk: Bool, m: Maybe<&2, Cg.Cg.Out>,
  h: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, body, False{}, m),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> tg2.AMb(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body,
    Cg.Cg.tbr.bool(isk, _ => Some{Cg.Cg.Out{Cg.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}}, _ => m)):
  match isk:
    case True{}:
      tg2.arm_of_bail(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, kb)
    case False{}:
      match m:
        case None{}:
          Unit{}
        case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
          tg2.arm_of_sok(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, s, mr, ul, h)

def tg2.imp_or_self(a: Bool) -> {Bool.or(Bool.not(a), a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def tg2.cc_br(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, sh, mrh, ulh),
  hm: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, rest, miss, sm, mrm, ulm),
  +k: List<&2, Word(8n)>, +m0: Bk.Term,
  +eid: {Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), k) == aid : U32},
  +em: {Cg.Cg.collect_mats(m0, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{rest, miss} : Cg.Cg.Mats},
  +j: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +pay: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hrl: {Lg.St.reg(st, rlid) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32},
  +hrlt: {Nat.is_lt(rlid, nr) == True{} : Bool},
  +hlab: {Hp.V.name(Hp.Cx.ks(x), Mc.Img.id(Hp.Cx.ks(x), j, 0)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, body, m0}) == True{} : Bool},
  +hal: {STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}) || SG.tg5.Ef(Bk.Term.Mat{k, body, m0}, 2n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  b: Bool,
  +hnq: {Sd.Name.is_eq(j, k) == b : Bool},
  +hv0: {U32.is_eq(Lg.St.reg(st, rlid), aid) == b : Bool},
  +he: {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), st) == Some{Bool.to_u32(U32.is_eq(Lg.St.reg(st, rlid), aid))} : Maybe<&2, U32>},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{k, body, m0}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Mat{k, body, m0}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match b:
    case True{}:
      +ht = hnq
      +rg = Lg.St.reg(st, rlid)
      +v = Bool.to_u32(U32.is_eq(rg, aid))
      Qm : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
      +hpk : {U32.is_eq(rg, aid) == True{} : Bool} = hv0
      +hp_h = tg2.sw_pre(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs),
      Nat.is_le(Cg.Cg.nat_max(mrh, mrm), nregs), Nat.is_le(mrh, nregs),
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)),
      SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})) || SG.tg5.Ef(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{k, body, m0}), SG.tg5.Sg(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp, tg2.imp_max_l(mrh, mrm, nregs))
      +hal1 = tg2.al_h(El.Quan.live(q1), STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), hal)
      hw1 : STM.stm.W2(Hp.Cx.ds(x), body, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
        tg2.w2_fx(x, meta, extra, ctx, sbody, fx, p_args, hpo, El.Quan.live(q1), STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}),
          SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)) && SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(body, SS.EnvItems.terms(es), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}), El.Eval.walk(m0, SS.EnvItems.terms(es), Con{El.Arg{q1, Bk.Term.Lab{j}}, Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}})), El.Eval.walk(body, SS.EnvItems.terms(es), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}), El.Term.spine(Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, Bk.Term.App{q1, Bk.Term.Mat{k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}), El.Term.spine(Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, El.Term.subst(body, SS.EnvItems.terms(es), 0n)),
          Equal.cong(Bool, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk.pick(z, El.Eval.walk(body, SS.EnvItems.terms(es), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}), El.Eval.walk(m0, SS.EnvItems.terms(es), Con{El.Arg{q1, Bk.Term.Lab{j}}, Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}})), Sd.Name.is_eq(j, k), True{}, ht),
          tg2.imp_and_l(SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss))), hal,
          SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss})), SS.LiveVarsOk(es, body, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), tg2.lvw_h(SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n), SS.LiveVarsOk(es, body, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), tg2.lvo_h(es, k, body, m0, 0n)),
          +e => tg2.step_spine(Hp.Cx.ds(x), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, Bk.Term.App{q1, Bk.Term.Mat{k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}, El.Term.subst(body, SS.EnvItems.terms(es), 0n),
            tg2.st_mat_h(Hp.Cx.ds(x), q1, k, j, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n), e, ht)),
          +e => f => tg2.stuck_fwd(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, q1, Bk.Term.Mat{k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}, k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n), {==}, tg2.st_mat_dead(Hp.Cx.ds(x), q1, k, j, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n), e), f), hw)
      exh = hh(k, m0, j, q1, q2, pay, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3,
        hal1, hp_h, hw1, hrt, htb, hfr, her)
      exh2 = ST.st.exec.wk(x, bd, R.Funcs(extra), sh, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), Qm,
        st2 => q => tg2.post_ul(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh, ulh || ulm, loop_in,
          st, p_args, rs_caller, sp, fs, bd, st2, tg2.imp_or_l(ulh, ulm), q),
        exh)
      ST.st.exec.if(x, bd, R.Funcs(extra), Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm, st, v, Qm, he,
        (%Equal.sym(Bool, U32.is_eq(rg, aid), True{}, hpk) :
          SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), sm, sh), st, Qm); exh2))
    case False{}:
      +hf = hnq
      +rg = Lg.St.reg(st, rlid)
      +v = Bool.to_u32(U32.is_eq(rg, aid))
      Qm : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)
      +hpk : {U32.is_eq(rg, aid) == False{} : Bool} = hv0
      +hp_m0 = tg2.sw_pre(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs),
      Nat.is_le(Cg.Cg.nat_max(mrh, mrm), nregs), Nat.is_le(mrm, nregs),
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)),
      SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})) || SG.tg5.Ef(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{k, body, m0}), SG.tg5.Sg(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp, tg2.imp_max_r(mrh, mrm, nregs))
      +hp_m = tg2.pre7(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mrm, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), (SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})) || SG.tg5.Ef(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Mat{k, body, m0}), SG.tg5.Sg(Bk.Term.Mat{k, body, m0}, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, st, SX.sx.Roots(st, os, p_args, rs_caller)),
        STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), (SS.LiveVarsOk(es, m0, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})) || SG.tg5.Ef(m0, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})), STM.stm.NamesOk(Hp.Cx.ks(x), m0), SG.tg5.Sg(m0, List.length(&2, STM.STM.Sc, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p), STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, st, SX.sx.Roots(st, os, p_args, rs_caller)), hp_m0,
        tg2.imp_or_self(STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}})),
        tg2.lvx_m(SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n), SS.LiveVarsOk(es, m0, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), tg2.lvo_m(es, k, body, m0, 0n)),
        tg2.imp_and3_3(SE.LabOk(Hp.Cx.ks(x), k), STM.stm.NamesOk(Hp.Cx.ks(x), body), STM.stm.NamesOk(Hp.Cx.ks(x), m0)),
        tg2.imp_sgx_m(SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Sg1(body, 1n+List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)), SG.tg5.Sg1(m0, 2n+List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)), Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)),
        tg2.imp_or_self(STM.stm.ScRt(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, st, SX.sx.Roots(st, os, p_args, rs_caller))))
      +hal_m = tg2.al_m(El.Quan.live(q1), STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), hal)
      hw2 : STM.stm.W2(Hp.Cx.ds(x), m0, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
        tg2.w2_fx(x, meta, extra, ctx, sbody, fx, p_args, hpo, El.Quan.live(q1), STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}),
          SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)) && SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss)), El.Eval.walk.pick(Sd.Name.is_eq(j, k), El.Eval.walk(body, SS.EnvItems.terms(es), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}), El.Eval.walk(m0, SS.EnvItems.terms(es), Con{El.Arg{q1, Bk.Term.Lab{j}}, Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}})), El.Eval.walk(m0, SS.EnvItems.terms(es), Con{El.Arg{q1, Bk.Term.Lab{j}}, Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}}), El.Term.spine(Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, Bk.Term.App{q1, Bk.Term.Mat{k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}), El.Term.spine(Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, Bk.Term.App{q1, El.Term.subst(m0, SS.EnvItems.terms(es), 0n), Bk.Term.Lab{j}}),
          Equal.cong(Bool, Maybe<Maybe<Bk.Term>>, z => El.Eval.walk.pick(z, El.Eval.walk(body, SS.EnvItems.terms(es), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}), El.Eval.walk(m0, SS.EnvItems.terms(es), Con{El.Arg{q1, Bk.Term.Lab{j}}, Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}})), Sd.Name.is_eq(j, k), False{}, hf),
          tg2.imp_and_r(SG.tg5.Ef(body, 1n+List.length(&2, STM.STM.Sc, ss)), SG.tg5.Ef(m0, 2n+List.length(&2, STM.STM.Sc, ss))), hal,
          SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss})), SS.LiveVarsOk(es, m0, 0n) && (STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss})), tg2.lvw_m(SS.LiveVarsOk(es, Bk.Term.Mat{k, body, m0}, 0n), SS.LiveVarsOk(es, m0, 0n), STM.stm.ScVal1(Hp.Cx.ds(x), Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}), STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}), tg2.lvo_m(es, k, body, m0, 0n)),
          +e => tg2.step_spine(Hp.Cx.ds(x), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, Bk.Term.App{q1, Bk.Term.Mat{k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}}, Bk.Term.App{q1, El.Term.subst(m0, SS.EnvItems.terms(es), 0n), Bk.Term.Lab{j}},
            tg2.st_mat_m(Hp.Cx.ds(x), q1, k, j, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n), e, hf)),
          +e => f => tg2.stuck_fwd(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), Con{El.Arg{q2, pay}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}, q1, Bk.Term.Mat{k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n)}, Bk.Term.Lab{j}, k, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n), {==}, tg2.st_mat_dead(Hp.Cx.ds(x), q1, k, j, El.Term.subst(body, SS.EnvItems.terms(es), 0n), El.Term.subst(m0, SS.EnvItems.terms(es), 0n), e), f), hw)
      her_m = tg2.eroom_m(L, k, body, m0, bd, her)
      exm = hm(m0, em, j, q1, q2, pay, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hrl, hrlt, hlab, hal_m, hp_m, hw2, hrt, htb, hfr, her_m)
      exm2 = ST.st.exec.wk(x, bd, R.Funcs(extra), sm, st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), Qm,
        st2 => q => tg2.post_ul(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulm, ulh || ulm, loop_in,
          st, p_args, rs_caller, sp, fs, bd, st2, tg2.imp_or_r(ulh, ulm), q),
        exm)
      ST.st.exec.if(x, bd, R.Funcs(extra), Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm, st, v, Qm, he,
        (%Equal.sym(Bool, U32.is_eq(rg, aid), False{}, hpk) :
          SS.Exec(x, bd, R.Funcs(extra), Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), sm, sh), st, Qm); exm2))

def tg2.cc_go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, sh, mrh, ulh),
  hm: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, rest, miss, sm, mrm, ulm),
  +k: List<&2, Word(8n)>, +m0: Bk.Term,
  +eid: {Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), k) == aid : U32},
  +em: {Cg.Cg.collect_mats(m0, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{rest, miss} : Cg.Cg.Mats},
  +j: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +pay: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hrl: {Lg.St.reg(st, rlid) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32},
  +hrlt: {Nat.is_lt(rlid, nr) == True{} : Bool},
  +hlab: {Hp.V.name(Hp.Cx.ks(x), Mc.Img.id(Hp.Cx.ks(x), j, 0)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, body, m0}) == True{} : Bool},
  +hal: {STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}) || SG.tg5.Ef(Bk.Term.Mat{k, body, m0}, 2n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, body, m0}>,
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{k, body, m0}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Mat{k, body, m0}, bd),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{+pp, _, _, _, +hnm, _, _}:
      match pp:
        case STM.STM.PP{+ep, _, _, _, _, _, +hvm}:
          match ep:
            case STM.STM.EP{_, +hnr, _, _, _, +hpo, _, _, +hhc}:
              +ids = Cg.Cg.ctx.ids(ctx)
              +rs0 : List<&2, Hp.Rt> = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +hns = SE.se.tr.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, [], hhc)
              +hrl_lt : {Nat.is_lt(rlid, Lg.St.nregs(st)) == True{} : Bool} =
                SE.se.nat_lt_via(rlid, nr, Lg.St.nregs(st), hrlt, SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), hnr, hns))
              +hid = tg2.hids(x, meta, extra, ctx, sbody, fx, st, nregs, L, rs0, sp, fs, hhc, hvm, kb)
              +hlk = K.bool.and_l(SE.LabOk(Hp.Cx.ks(x), k), STM.stm.NamesOk(Hp.Cx.ks(x), body),
                K.bool.and_l(SE.LabOk(Hp.Cx.ks(x), k) && STM.stm.NamesOk(Hp.Cx.ks(x), body), STM.stm.NamesOk(Hp.Cx.ks(x), m0), hnm))
              +hiff = tg2.name_eq_iff(Hp.Cx.ks(x), Mc.Img.id(Hp.Cx.ks(x), j, 0), Mc.Img.trie.find(ids, k), j, k, hlab, {==},
                tg2.lab_name(x, ids, k, hlk, hid), tg2.lab_id(x, ids, k, hlk, hid))
              +rg = Lg.St.reg(st, rlid)
              +nq = Sd.Name.is_eq(j, k)
              +hv1 : {U32.is_eq(Mc.Img.id(Hp.Cx.ks(x), j, 0), aid) == nq : Bool} =
                (%eid : {U32.is_eq(Mc.Img.id(Hp.Cx.ks(x), j, 0), _) == nq : Bool}; hiff)
              +hv : {U32.is_eq(rg, aid) == nq : Bool} =
                (%Equal.sym(U32, rg, Mc.Img.id(Hp.Cx.ks(x), j, 0), hrl) : {U32.is_eq(_, aid) == nq : Bool}; hv1)
              +ers = ST.st.reg_some(st, rlid, hrl_lt)
              +v = Bool.to_u32(U32.is_eq(rg, aid))
              +he : {Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), st) == Some{v} : Maybe<&2, U32>} =
                (%Equal.sym(Maybe<&2, U32>, Lg.Reg(st, rlid), Some{rg}, ers) :
                  {Cr.Cir.eval.op(Cr.Cir.Op.eq{}, _, Some{aid}) == Some{v} : Maybe<&2, U32>}; {==})
              tg2.cc_br(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, aid, body, rest, miss, sh, mrh, ulh, sm, mrm, ulm, hh, hm, k, m0, eid, em, j, q1, q2, pay, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hrl, hrlt, hlab, hp, hal, hpo, nq, {==}, hv, he, hw, hrt, htb, hfr, her)



# the chain node on the Mat term Mat{k, h0, m0}
def tg2.cc_mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, sh, mrh, ulh),
  hm: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, rest, miss, sm, mrm, ulm),
  +k: List<&2, Word(8n)>, +h0: Bk.Term, +m0: Bk.Term,
  +hcm: {Cg.Cg.mats.cons(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), k), h0, Cg.Cg.collect_mats(m0, Cg.Cg.ctx.ids(ctx))) ==
    Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss} : Cg.Cg.Mats},
  +j: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +pay: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hrl: {Lg.St.reg(st, rlid) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32},
  +hrlt: {Nat.is_lt(rlid, nr) == True{} : Bool},
  +hlab: {Hp.V.name(Hp.Cx.ks(x), Mc.Img.id(Hp.Cx.ks(x), j, 0)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>},
  +hp0: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, h0, m0}) == True{} : Bool},
  +hal0: {STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}) || SG.tg5.Ef(Bk.Term.Mat{k, h0, m0}, 2n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw0: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{k, h0, m0}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her0: SS.ERoom(L, Bk.Term.Mat{k, h0, m0}, bd),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  +ids = Cg.Cg.ctx.ids(ctx)
  +eid : {Mc.Img.trie.find(ids, k) == aid : U32} =
    tg2.mc_id(Mc.Img.trie.find(ids, k), h0, Cg.Cg.collect_mats(m0, ids), aid, body, rest, miss, hcm)
  +eh : {h0 == body : Bk.Term} =
    tg2.mc_body(Mc.Img.trie.find(ids, k), h0, Cg.Cg.collect_mats(m0, ids), aid, body, rest, miss, hcm)
  +em : {Cg.Cg.collect_mats(m0, ids) == Cg.Cg.Mats{rest, miss} : Cg.Cg.Mats} =
    tg2.mc_tl(Mc.Img.trie.find(ids, k), h0, Cg.Cg.collect_mats(m0, ids), aid, body, rest, miss, hcm)
  +hp : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, body, m0}) == True{} : Bool} =
    (%eh : {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, _, m0}) == True{} : Bool}; hp0)
  +hal : {STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}) || SG.tg5.Ef(Bk.Term.Mat{k, body, m0}, 2n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool} = (%eh : {STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}) || SG.tg5.Ef(Bk.Term.Mat{k, _, m0}, 2n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool}; hal0)
  hw : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{k, body, m0}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) = (%eh : STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Mat{k, _, m0}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw0)
  her : SS.ERoom(L, Bk.Term.Mat{k, body, m0}, bd) = (%eh : SS.ERoom(L, Bk.Term.Mat{k, _, m0}, bd); her0)
  tg2.cc_go(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, aid, body, rest, miss, sh, mrh, ulh, sm, mrm, ulm, hh, hm, k, m0, eid, em, j, q1, q2, pay, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hrl, hrlt, hlab, hp, hal,
    STM.stm.np(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Mat{k, body, m0}, hp),
    hw, hrt, htb, hfr, her, kb)

# the chain node on any t (its collect_mats has a first arm, so t is a Mat)
def tg2.cc_t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, sh, mrh, ulh),
  hm: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, rest, miss, sm, mrm, ulm),
  t: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(t, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{Con{Cg.Cg.MatArm{aid, body}, rest}, miss} : Cg.Cg.Mats},
  +j: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +pay: Bk.Term,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +e1: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +e2: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +e3: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hrl: {Lg.St.reg(st, rlid) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32},
  +hrlt: {Nat.is_lt(rlid, nr) == True{} : Bool},
  +hlab: {Hp.V.name(Hp.Cx.ks(x), Mc.Img.id(Hp.Cx.ks(x), j, 0)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>},
  +hp: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrh, mrm), next_p, loop_in, st, L, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool},
  +hal: {STM.stm.AllLive(Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}) || SG.tg5.Ef(t, 2n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), t, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hrt: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  htb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, t, bd),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  match t:
    case Bk.Term.Mat{+k, +h0, +m0}:
      tg2.cc_mat(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, aid, body, rest, miss, sh, mrh, ulh, sm, mrm, ulm, hh, hm, k, h0, m0, hcm, j, q1, q2, pay, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hrl, hrlt, hlab, hp, hal, hw, hrt, htb, hfr, her, kb)
    case Bk.Term.Var{+i}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Var{i}, rest, miss, hcm))
    case Bk.Term.Ref{+k}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Ref{k}, rest, miss, hcm))
    case Bk.Term.Ann{+a, +b}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Ann{a, b}, rest, miss, hcm))
    case Bk.Term.Let{+q, +a, +b}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Let{q, a, b}, rest, miss, hcm))
    case Bk.Term.Typ{+a}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Typ{a}, rest, miss, hcm))
    case Bk.Term.Min{+a, +b}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Min{a, b}, rest, miss, hcm))
    case Bk.Term.All{+q, +a, +b}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.All{q, a, b}, rest, miss, hcm))
    case Bk.Term.Lam{+q, +a}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Lam{q, a}, rest, miss, hcm))
    case Bk.Term.App{+q, +a, +b}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.App{q, a, b}, rest, miss, hcm))
    case Bk.Term.Sig{+q, +a, +b}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Sig{q, a, b}, rest, miss, hcm))
    case Bk.Term.Tup{+q, +a, +b}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Tup{q, a, b}, rest, miss, hcm))
    case Bk.Term.Prj{+a}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Prj{a}, rest, miss, hcm))
    case Bk.Term.Enu{+ks}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Enu{ks}, rest, miss, hcm))
    case Bk.Term.Lab{+k}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Lab{k}, rest, miss, hcm))
    case Bk.Term.Efq{}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Efq{}, rest, miss, hcm))
    case Bk.Term.Eql{+a, +b, +c}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Eql{a, b, c}, rest, miss, hcm))
    case Bk.Term.Rfl{}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Rfl{}, rest, miss, hcm))
    case Bk.Term.Rwt{+a, +b, +c}:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), st, st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulh || ulm, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
        tg2.mc_cons_ne2(aid, body, Cg.Cg.Mats{rest, miss}, Bk.Term.Rwt{a, b, c}, rest, miss, hcm))

def tg2.chain_cons_out(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: tg2.ArmOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, sh, mrh, ulh),
  hm: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, rest, miss, sm, mrm, ulm),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, Con{Cg.Cg.MatArm{aid, body}, rest}, miss,
    Mc.M.if(Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm), Cg.Cg.nat_max(mrh, mrm), ulh || ulm):
  +t => +hcm => +j => +q1 => +q2 => +pay => +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp =>
  +fs => +bd => +loop_in => +e1 => +e2 => +e3 => +hrl => +hrlt => +hlab => +hal => +hp => hw => hrt => htb => hfr => her =>
    tg2.cc_t(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, aid, body, rest, miss, sh, mrh, ulh, sm, mrm, ulm, hh, hm, t, hcm, j, q1, q2, pay, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hrl, hrlt, hlab, hp, hal, hw, hrt, htb, hfr, her, kb)

def tg2.chain_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +aid: U32, +body: Bk.Term, +rest: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  mh: Maybe<&2, Cg.Cg.Out>, mm: Maybe<&2, Cg.Cg.Out>,
  hh: tg2.AMb(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, mh),
  hm: STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, rest, miss, mm),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, Con{Cg.Cg.MatArm{aid, body}, rest}, miss,
    Cg.Cg.bind_out(mh, oh => Cg.Cg.bind_out(mm, om => Cg.Cg.out.if_eq(rlid, aid, oh, om)))):
  match mh mm:
    case Some{Cg.Cg.Out{+sh, +mrh, +dph, +cfh, +ueh, +ulh, +hnth}} Some{Cg.Cg.Out{+sm, +mrm, +dpm, +cfm, +uem, +ulm, +hntm}}:
      tg2.chain_cons_out(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, aid, body, rest, miss, sh, mrh, ulh, sm, mrm, ulm, hh, hm, kb)
    case None{} _:
      Unit{}
    case Some{Cg.Cg.Out{_, _, _, _, _, _, _}} None{}:
      Unit{}

def tg2.case.mat_chain_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat,
  +rpay: Nat,
  +rlid: Nat,
  +sm: U32,
  +aid: U32,
  +body: Bk.Term,
  +rest: List<&2, Cg.Cg.MatArm>,
  +miss: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss})):
  ST.st.pair_elim(STM.STM.Kit<x, meta, extra, ctx>, STM.STM.Kit<x, meta, extra, ctx>,
    STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss})),
    STM.stm.kl.two(x, meta, extra, ctx, kb), k1 => k2 =>
    tg2.chain_cons(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, aid, body, rest, miss,
      Cg.Cg.tbr.bool(((U32.is_eq(sm, 1) && U32.is_eq(aid, Mc.N.con())) || (U32.is_eq(sm, 2) && (U32.is_eq(aid, Mc.N.wnil()) || U32.is_eq(aid, Mc.N.wcon())))), _ => Some{Cg.Cg.Out{Cg.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}}, _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))), Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})),
      tg2.hd_ok(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, fx, rlab, rpay, rlid, body, ((U32.is_eq(sm, 1) && U32.is_eq(aid, Mc.N.con())) || (U32.is_eq(sm, 2) && (U32.is_eq(aid, Mc.N.wnil()) || U32.is_eq(aid, Mc.N.wcon())))), Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{body}), k1),
      tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih2, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss}), k2))
