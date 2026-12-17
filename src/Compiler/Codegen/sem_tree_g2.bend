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
import ./sem_tree_main.bend as STM

# =============================================================================
# Bool and Nat helpers
# =============================================================================

def tg2.sw_pre(E: Bool, a: Bool, +b: Bool, +r1: Bool, +r2: Bool, +r3: Bool, +r4: Bool, +r5: Bool, +r6: Bool,
  +r7: Bool, +r8: Bool, +r9: Bool,
  +h: {E && a && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 == True{} : Bool},
  +hab: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
  {E && b && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 == True{} : Bool}:
  match E:
    case False{}:
      K.bool.ff({False{} && b && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 == True{} : Bool}, h)
    case True{}:
      match a:
        case False{}:
          K.bool.ff({True{} && b && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 == True{} : Bool}, h)
        case True{}:
          %Equal.sym(Bool, b, True{}, hab) : {True{} && _ && r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9 == True{} : Bool}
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
        U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.loop(ar)), 1), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p2),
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
  +e1 => +e2 => +e3 => +hp => +hhd => hw => htb => hfr => her =>
    +hp1 = tg2.sw_pre(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs),
      Nat.is_le(mr2, nregs), Nat.is_le(mr, nregs),
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)),
      SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st),
      STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss), Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)),
      SS.LiveVarsOk(es, t, 0n), STM.stm.NamesOk(Hp.Cx.ks(x), t),
      hp, hmr)
    ex = h(st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp1, hhd, hw, htb, hfr, her)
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
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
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
      +fs => +bd => +loop_in => +e1 => +e2 => +e3 => +hrl => +hrlt => +hlab => +hp => hw => htb => hfr => her =>
        +et : {t == miss : Bk.Term} = tg2.cm_nil(t, Cg.Cg.ctx.ids(ctx), miss, hcm)
        +ss2 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}}
        +e2b : {STM.stm.scs(ss2) == Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, scruts}} : List<&2, Cg.Cg.Scrut>} =
          Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, z}},
            STM.stm.scs(ss), scruts, e2)
        +hp2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, miss) == True{} : Bool} =
          (%et : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, _) == True{} : Bool}; hp)
        hw2 : STM.stm.W(Hp.Cx.ds(x), miss, es, ss2, next_p, p_args, sbody) =
          (%et : STM.stm.W(Hp.Cx.ds(x), _, es, ss2, next_p, p_args, sbody); hw)
        her2 : SS.ERoom(L, miss, bd) = (%et : SS.ERoom(L, _, bd); her)
        h(st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2b, e3, hp2, {==}, hw2, htb, hfr, her2)

# =============================================================================
# The cases
# =============================================================================

def tg2.case.nat_arms_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +arm: Bk.Term,
  +rest: List<&2, Bk.Term>,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}})):
  tg2.arms_cons(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arm, rest,
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{arm})),
    Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest})),
    tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{arm}),
    tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest}))

def tg2.case.mat_chain_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat,
  +rpay: Nat,
  +rlid: Nat,
  +sm: U32,
  +miss: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss})):
  +sc2 : List<&2, Cg.Cg.Scrut> = Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, scruts}}
  tg2.chain_nil(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, miss,
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, sc2, owned, next_p, nr, Cg.Cg.TTask.tree{miss})),
    tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, sc2, owned, next_p, nr, Cg.Cg.TTask.tree{miss}))
