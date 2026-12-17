# tree helper treeG4: Cg.tree's leaf, app, app_var and let cases (copies of stm.case.* statements)
# ==============================================================================================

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
import ./sem_expr_mr.bend as MR
import ./sem_tree_eval.bend as STE
import ./sem_tree_exit.bend as STX
import ./sem_tree_main.bend as STM

# =============================================================================
# 1. Small facts
# =============================================================================

def tg4.args_nil(ss: List<&2, STM.STM.Sc>, +h: {STM.stm.scs(ss) == Nil{} : List<&2, Cg.Cg.Scrut>}) ->
  {STM.stm.args(ss) == Nil{} : List<&2, El.Arg>}:
  match ss:
    case Nil{}:
      {==}
    case Con{STM.STM.Sc{+s, +q, +v}, +rest}:
      K.bool.ff({STM.stm.args(Con{STM.STM.Sc{s, q, v}, rest}) == Nil{} : List<&2, El.Arg>},
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => List.is_empty(&2, Cg.Cg.Scrut, z), Con{s, STM.stm.scs(rest)}, Nil{}, h))

def tg4.drop_len(xs: List<&2, El.Arg>) -> {SS.ArgsDrop(List.length(&2, El.Arg, xs), xs) == Nil{} : List<&2, El.Arg>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      tg4.drop_len(rest)

def tg4.names_imp(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +h: {STM.stm.NamesOk(ks, t) == True{} : Bool}) ->
  {SE.ExprNamesOk(ks, t) == True{} : Bool}:
  match t:
    case Bk.Term.Lam{+q, +b}:
      {==}
    case Bk.Term.Prj{+b}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      tg4.names_imp(a, ks, h)
    case Bk.Term.Let{+q, +v, +b}:
      K.bool.and_i(SE.ExprNamesOk(ks, v), SE.ExprNamesOk(ks, b),
        K.bool.and_l(SE.ExprNamesOk(ks, v), STM.stm.NamesOk(ks, b), h),
        tg4.names_imp(b, ks, K.bool.and_r(SE.ExprNamesOk(ks, v), STM.stm.NamesOk(ks, b), h)))
    case Bk.Term.App{+q, +g, +a}:
      K.bool.and_i(SE.ExprNamesOk(ks, g), SE.ExprNamesOk(ks, a),
        tg4.names_imp(g, ks, K.bool.and_l(STM.stm.NamesOk(ks, g), SE.ExprNamesOk(ks, a), h)),
        K.bool.and_r(STM.stm.NamesOk(ks, g), SE.ExprNamesOk(ks, a), h))
    case Bk.Term.Var{+i}:
      h
    case Bk.Term.Ref{+k}:
      h
    case Bk.Term.Typ{+a}:
      h
    case Bk.Term.Min{+a, +b}:
      h
    case Bk.Term.All{+q, +a, +b}:
      h
    case Bk.Term.Sig{+q, +a, +b}:
      h
    case Bk.Term.Tup{+q, +a, +b}:
      h
    case Bk.Term.Enu{+k}:
      h
    case Bk.Term.Lab{+k}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{+a, +b, +c}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{+a, +b, +c}:
      h

def tg4.walk_leaf(t: Bk.Term, +e: List<&2, Bk.Term>, +hlf: {STM.stm.is_leaf(t) == True{} : Bool}) ->
  {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>}:
  match t:
    case Bk.Term.Lam{+q, +b}:
      K.bool.ff({El.Eval.walk(Bk.Term.Lam{q, b}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.Lam{q, b}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, hlf)
    case Bk.Term.Prj{+b}:
      K.bool.ff({El.Eval.walk(Bk.Term.Prj{b}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.Prj{b}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, hlf)
    case Bk.Term.Mat{+k, +a, +b}:
      K.bool.ff({El.Eval.walk(Bk.Term.Mat{k, a, b}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.Mat{k, a, b}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, hlf)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Eval.walk(Bk.Term.Efq{}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.Efq{}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, hlf)
    case Bk.Term.Ann{+a, +b}:
      K.bool.ff({El.Eval.walk(Bk.Term.Ann{a, b}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.Ann{a, b}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, hlf)
    case Bk.Term.Let{+q, +a, +b}:
      K.bool.ff({El.Eval.walk(Bk.Term.Let{q, a, b}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.Let{q, a, b}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, hlf)
    case Bk.Term.App{+q, +a, +b}:
      K.bool.ff({El.Eval.walk(Bk.Term.App{q, a, b}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.App{q, a, b}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, hlf)
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Typ{+a}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +a, +b}:
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Enu{+k}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Eql{+a, +b, +c}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +c}:
      {==}

# =============================================================================
# 2. Resources for sx.main from the body's kit
# =============================================================================

def tg4.KFn(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx) -> Type:
  @+st0:Cr.Cir.State -> @+nregs:Nat -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+sp:U32 ->
    @+fs:List<&2, A.AF> -> @+hh:{SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool} ->
    SX.sx.Op(x, meta, extra, Lg.St.cells(st0), ctx)

def tg4.kfn(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>) -> tg4.KFn(x, meta, extra, ctx):
  match kb:
    case STM.STM.Kit{fn}:
      fn

def tg4.op(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>, +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +hh: {SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool}) ->
  SX.sx.Op(x, meta, extra, Lg.St.cells(st0), ctx):
  tg4.kfn(x, meta, extra, ctx, kb)(st0, nregs, L, rs, sp, fs, hh)

def tg4.kit(n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>, +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +hh: {SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool}) ->
  SX.sx.Kit(n, x, meta, extra, Lg.St.cells(st0), ctx):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (tg4.op(x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh), tg4.kit(p, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh))

def tg4.res(fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>, +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +hh: {SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool}) ->
  SX.sx.Res(fuel, x, meta, extra, Lg.St.cells(st0), ctx):
  match fuel:
    case 0n:
      Unit{}
    case 1n++g:
      (+n => tg4.kit(n, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh),
        (tg4.res(g, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh),
         tg4.res(g, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh)))

# =============================================================================
# 3. The expression precondition of a child at 1+nr writing into nr
# =============================================================================

def tg4.xpre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +e: Bk.Term,
  +hsx: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  +hnm: {SE.ExprNamesOk(Hp.Cx.ks(x), e) == True{} : Bool},
  +hlv: {SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  +hmr: {Nat.is_le(1n+nr, mr) == True{} : Bool}
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
      SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) &&
      SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
  +hmrle = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
  +hag = SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
  +him = SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
  +hrm = SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
  +hmem = SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hsx)
  +hnr1 = SE.se.nat_le_trans(1n+nr, mr, nregs, hmr, hmrle)
  +hep1 = SX.sx.ep.up(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep, hnr1)
  +Z = Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), ar), List.length(&2, Hp.Rt, rs_caller)), nregs)
  +hrm1 : {SX.sx.Room(os, ar, rs_caller, nregs, 1n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(Z, Nat.add(64n, nr), hrm)
  +P1 = SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
  +P2 = Nat.is_le(mr, nregs)
  +P3 = I.ImgOK.agree(x, m0, Lg.St.cells(st))
  +P4 = U32.is_le(307, Hp.Cx.im(x))
  +P5 = SX.sx.Room(os, ar, rs_caller, nregs, 1n+nr)
  +P6 = SS.MemOk(x, st, st, L, bd)
  +P7 = SX.sx.VmF(x, meta, st)
  +hP : {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool} =
    K.bool.and_i(P1 && P2 && P3 && P4 && P5 && P6, P7,
      K.bool.and_i(P1 && P2 && P3 && P4 && P5, P6,
        K.bool.and_i(P1 && P2 && P3 && P4, P5,
          K.bool.and_i(P1 && P2 && P3, P4,
            K.bool.and_i(P1 && P2, P3, K.bool.and_i(P1, P2, hep1, hmrle), hag), him), hrm1), hmem), hvm)
  +D1 = Nat.is_le(Cg.Cg.r.first(ar), nr)
  +D2 = Nat.is_lt(nr, 1n+nr)
  +D3 = Bool.not(K.Has(SS.OwnItems.regs(os), nr))
  +D4 = Bool.not(K.Has(SS.EnvItems.regs(es), nr))
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hown = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hd3 = K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr),
    SX.sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr,
      K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hown)))
  +hd4 = K.bool.not_f(K.Has(SS.EnvItems.regs(es), nr), SX.sx.env.nh(es, x, meta, ar, nr, st, L, henv, hfirst))
  +hD : {SE.DstFresh(ar, 1n+nr, nr, es, os) == True{} : Bool} =
    K.bool.and_i(D1 && D2 && D3, D4, K.bool.and_i(D1 && D2, D3, K.bool.and_i(D1, D2, hfirst, SX.sx.nat.lt_succ(nr)), hd3), hd4)
  +Q1 = SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +Q2 = SE.DstFresh(ar, 1n+nr, nr, es, os)
  +Q3 = SE.ExprNamesOk(Hp.Cx.ks(x), e)
  +Q4 = SS.LiveVarsOk(es, e, 0n)
  K.bool.and_i(Q1 && Q2 && Q3, Q4, K.bool.and_i(Q1 && Q2, Q3, K.bool.and_i(Q1, Q2, hP, hD), hnm), hlv)

# =============================================================================
# 4. Semantics of a leaf node: the call steps to the leaf's target
# =============================================================================

def tg4.steps_cons(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +v: Bk.Term,
  +hst: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}, hs: Pr.Steps(ds, u, v)) -> Pr.Steps(ds, t, v):
  (+k, ek) = hs
  (1n+k, %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, hst) : {El.Eval.run(1n+k, ds, _) == Some{v} : Maybe<Bk.Term>}
    ek)

def tg4.Rch1Leaf(+ds: List<&2, Bk.Def>, r1: Maybe<Maybe<Bk.Term>>, +tgt: Bk.Term) -> Type:
  &u1:Bk.Term -> {r1 == Some{Some{u1}} : Maybe<Maybe<Bk.Term>>} & Pr.Steps(ds, u1, tgt)

def tg4.rch1(+ds: List<&2, Bk.Def>, r1: Maybe<Maybe<Bk.Term>>, +tgt: Bk.Term,
  h: STM.stm.Rch1(ds, r1, Some{Some{tgt}})) -> tg4.Rch1Leaf(ds, r1, tgt):
  match r1 h:
    case Some{m} h1:
      match m h1:
        case Some{+u1} h2:
          (u1, ({==}, h2))
        case None{} h2:
          Empty.absurd(tg4.Rch1Leaf(ds, Some{None{}}, tgt), h2)
    case None{} h1:
      Empty.absurd(tg4.Rch1Leaf(ds, None{}, tgt), h1)

def tg4.leaf_steps_r(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +p_args: List<&2, El.Arg>, +tgt: Bk.Term, bd: SS.Bound,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  pr: tg4.Rch1Leaf(ds, El.Eval.walk(sbody, Nil{}, p_args), tgt),
  tb: SS.TermBound(ds, SS.CallTerm(sk, p_args), bd)) -> SS.Steps1B(ds, SS.CallTerm(sk, p_args), tgt, bd):
  (+u1, p) = pr
  (+e1, hs) = p
  SE.se.steps1.of_steps(ds, SS.CallTerm(sk, p_args), tgt, bd,
    tg4.steps_cons(ds, SS.CallTerm(sk, p_args), u1, tgt, STE.ste.call_step(ds, sk, n, T, sbody, o, p_args, u1, hg, hv, e1), hs), tb)

def tg4.leaf_steps(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +p_args: List<&2, El.Arg>, +tgt: Bk.Term, bd: SS.Bound,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  hw: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), Some{Some{tgt}}),
  tb: SS.TermBound(ds, SS.CallTerm(sk, p_args), bd)) -> SS.Steps1B(ds, SS.CallTerm(sk, p_args), tgt, bd):
  match hw:
    case Inl{e}:
      STE.ste.call_leaf(ds, sk, n, T, sbody, o, p_args, tgt, bd, hg, hv,
        Equal.sym(Maybe<Maybe<Bk.Term>>, Some{Some{tgt}}, El.Eval.walk(sbody, Nil{}, p_args), e), tb)
    case Inr{r}:
      tg4.leaf_steps_r(ds, sk, n, T, sbody, o, p_args, tgt, bd, hg, hv, tg4.rch1(ds, El.Eval.walk(sbody, Nil{}, p_args), tgt, r), tb)

# =============================================================================
# 9. The cases (statements exactly as stm.case.*)
# =============================================================================

def tg4.case.let(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +v: Bk.Term,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}})):
  ?TODO

def tg4.case.app_var(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan,
  +fn: Bk.Term,
  +vi: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}})):
  ?TODO

def tg4.case.app(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan,
  +fn: Bk.Term,
  +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  ?TODO

def tg4.case.leaf(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term,
  +hlf: {STM.stm.is_leaf(t) == True{} : Bool},
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t})):
  ?TODO

