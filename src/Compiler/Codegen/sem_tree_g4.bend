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
# 5. A tail node: the node is the tail expression of its term
# =============================================================================

# env items are held by roots (pending: stm.Pre does not carry it yet)
def tg4.rooted_hole(+es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie) -> SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta):
  ?TODO

def tg4.tp2tree(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +tgt: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  h1: SS.Steps1B(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), tgt, bd),
  hq: SS.TailPost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, tgt, bd, st2)
) -> ST.TreePost(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2):
  (+hf, ht) = hq
  (hf, ST.st.tail_to_tree_post(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, ul, loop_in, st,
    p_args, rs_caller, sp, fs, tgt, bd, st2, tb, h1, ht))

def tg4.steps_re(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, +k: Nat,
  +ek: {El.Eval.steps(1n+k, ds, t) == Some{v} : Maybe<Bk.Term>}) -> Pr.Steps(ds, t, v):
  (k, ek)

def tg4.steps_dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, hs: Pr.Steps(ds, t, v), -R: Type,
  kf: Pr.Steps(ds, t, v) -> Pr.Steps(ds, t, v) -> R) -> R:
  (+k, ek) = hs
  +ek2 : {El.Eval.steps(1n+k, ds, t) == Some{v} : Maybe<Bk.Term>} = ek
  kf(tg4.steps_re(ds, t, v, k, ek2), tg4.steps_re(ds, t, v, k, ek2))

def tg4.tail.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +s: Cr.Cir.Stmt, +nr1: Nat, +dst: Nat, +cf: Bool, +ul: Bool, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tgt: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hs: Pr.Steps(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), tgt),
  ex: SS.TermBound(Hp.Cx.ds(x), tgt, bd) -> SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr1, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, tgt, bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +sk = SE.se.ctx.self_k(ctx)
  +ar = Cg.Cg.ctx.arity(ctx)
  +qm = SE.se.ctx.qmask(ctx)
  +CT = SS.CallTerm(sk, p_args)
  tg4.steps_dup(ds, CT, tgt, hs, SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), hsA => hsB =>
  SE.se.termbound.with_dup(ds, CT, bd, tb, SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), tb1 => tb2 =>
    SE.se.termbound.with_dup(ds, CT, bd, tb2, SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), tb3 => tb4 =>
      SE.se.termbound.with_dup(ds, CT, bd, tb4, SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), tb5 => tb6 =>
        SE.se.exec.wk(x, bd, R.Funcs(extra), s, st,
          st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr1, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, tgt, bd, st2),
          st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
          st2 => hq => tg4.tp2tree(x, meta, nregs, sk, ar, qm, ul, loop_in, st, p_args, rs_caller, sp, fs, tgt, bd, st2,
            tb3, SE.se.steps1.of_steps(ds, CT, tgt, bd, hsA, tb5), hq),
          ex(SE.se.termbound.step0(ds, CT, tgt, bd, tb1,
            SE.se.steps0.of_1(ds, CT, tgt, bd, SE.se.steps1.of_steps(ds, CT, tgt, bd, hsB, tb6)))))))))

def tg4.tail.run(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +heq: {Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})) : Maybe<&2, Cg.Cg.Out>},
  +hc: {Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +ee: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +esc: {STM.stm.scs(ss) == Nil{} : List<&2, Cg.Cg.Scrut>},
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool},
  hw: STM.stm.W(Hp.Cx.ds(x), t, es, ss, next_p, p_args, sbody),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hro: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +sk = SE.se.ctx.self_k(ctx)
  +ar = Cg.Cg.ctx.arity(ctx)
  +qm = SE.se.ctx.qmask(ctx)
  +E = SS.EnvItems.terms(es)
  +tgt = SX.sx.Tgt(es, t)
  +m0 = Lg.St.cells(st)
  +p1 = SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +p4 = SS.LiveVarsOk(es, t, 0n)
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, hpre)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  +hp1 = K.bool.and_l(p1, p2, g2)
  +hlv = K.bool.and_r(p1 && p2 && p3, p4, g4)
  +hnm = K.bool.and_r(p1 && p2 && p3 && p4, p5, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +hpo = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hmr1 : {Nat.is_le(1n+nr, mr) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})), heq) : MR.sxm.MrE(1n+nr, _);
      MR.sxm.main(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr}))
  +hpre1 = tg4.xpre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, t, hp1,
    tg4.names_imp(t, Hp.Cx.ks(x), hnm), hlv, hmr1)
  +ea : {STM.stm.args(ss) == Nil{} : List<&2, El.Arg>} = tg4.args_nil(ss, esc)
  +LEN = List.length(&2, El.Arg, p_args)
  +hpl = K.bool.and_l(Nat.is_eq(LEN, ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
  +hamm = K.bool.and_r(Nat.is_eq(LEN, ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
  +elen : {LEN == ar : Nat} = K.nat.is_eq_ok(LEN, ar, hpl)
  +enp : {next_p == ar : Nat} = K.nat.is_eq_ok(next_p, ar, hc)
  +enl : {LEN == next_p : Nat} = Equal.trans(Nat, LEN, ar, next_p, elen, Equal.sym(Nat, next_p, ar, enp))
  +edrop : {SS.ArgsDrop(next_p, p_args) == Nil{} : List<&2, El.Arg>} =
    (%enl : {SS.ArgsDrop(_, p_args) == Nil{} : List<&2, El.Arg>}; tg4.drop_len(p_args))
  +ew : {El.Eval.walk(t, E, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))) == Some{Some{tgt}} : Maybe<Maybe<Bk.Term>>} =
    (%Equal.sym(List<&2, El.Arg>, STM.stm.args(ss), Nil{}, ea) :
      {El.Eval.walk(t, E, List.append(&2, El.Arg, _, SS.ArgsDrop(next_p, p_args))) == Some{Some{tgt}} : Maybe<Maybe<Bk.Term>>};
      (%Equal.sym(List<&2, El.Arg>, SS.ArgsDrop(next_p, p_args), Nil{}, edrop) :
        {El.Eval.walk(t, E, List.append(&2, El.Arg, Nil{}, _)) == Some{Some{tgt}} : Maybe<Maybe<Bk.Term>>};
        hwl(E)))
  hw2 : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), Some{Some{tgt}}) = (%ew : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); hw)
  +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
  eok : SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, True{}, t, nr, Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}}) =
    (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})), heq) :
      SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, True{}, t, nr, _);
      SX.sx.main(128n, x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr},
        tg4.res(128n, x, meta, extra, ctx, kb, st, nregs, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcgh)))
  SE.se.termbound.with_dup(ds, SS.CallTerm(sk, p_args), bd, tb, SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), tbA => tbR =>
    tg4.tail.fin(x, meta, extra, nregs, ctx, s, 1n+nr, nr, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, tgt, bd, tbR,
      SE.se.steps1.to_steps(ds, SS.CallTerm(sk, p_args), tgt, bd,
        tg4.leaf_steps(ds, sk, n, T, sbody, o, p_args, tgt, bd, hdef, hv, hw2, tbA)),
      tbT => eok(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, ee, eo, hpre1, tbT, hro)))

def tg4.tail.so(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +heq: {Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})) : Maybe<&2, Cg.Cg.Out>},
  +hc: {Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Nil{}, owned, next_p, nr, t, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
    +ee => +esc => +eo => +hpre => +hhd => hw => tb => hfr => her =>
    tg4.tail.run(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, owned, next_p, nr, t, hwl, s, mr, dp, cf, ue, ul, hnt, heq, hc, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, ee, esc, eo, hpre, hw, tb,
      tg4.rooted_hole(es, st, os, p_args, rs_caller, x, meta))

def tg4.tail.scr(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +heq: {Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})) : Maybe<&2, Cg.Cg.Out>},
  scruts: List<&2, Cg.Cg.Scrut>
) -> {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool} -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, s, mr, ul, False{}):
  match scruts:
    case Nil{}:
      +hc => tg4.tail.so(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, owned, next_p, nr, t, hwl, s, mr, dp, cf, ue, ul, hnt, heq, hc)
    case Con{+c, +rest}:
      +hc => K.bool.ff(STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{c, rest}, owned, next_p, nr, t, s, mr, ul, False{}), hc)

def tg4.tail.mok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  m: Maybe<&2, Cg.Cg.Out>
) -> {m == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})) : Maybe<&2, Cg.Cg.Out>} -> {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, False{}, m):
  match m:
    case None{}:
      +heq => +hc => Unit{}
    case Some{Cg.Cg.Out{+s, +mr, +dp, +cf, +ue, +ul, +hnt}}:
      +heq => +hc => tg4.tail.scr(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, owned, next_p, nr, t, hwl, s, mr, dp, cf, ue, ul, hnt, heq, scruts)(hc)

# the tail branch of a node: tbr.bool(scruts empty && next_p == ar, tail expr of t, None)
def tg4.tail.sel(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  b: Bool
) -> {b == List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, False{},
    Cg.Cg.tbr.bool(b, _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})), _ => None{})):
  match b:
    case True{}:
      +hb => tg4.tail.mok(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, t, hwl, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})))({==}, Equal.sym(Bool, True{}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)), hb))
    case False{}:
      +hb => Unit{}

# =============================================================================
# 6. The leaf case
# =============================================================================

def tg4.leaf.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  t: Bk.Term,
  +hlf: {STM.stm.is_leaf(t) == True{} : Bool}
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t})):
  match t:
    case Bk.Term.Lam{+q, +b}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, b}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, b}})), hlf)
    case Bk.Term.Prj{+b}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{b}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{b}})), hlf)
    case Bk.Term.Mat{+k, +a, +b}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{k, a, b}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{k, a, b}})), hlf)
    case Bk.Term.Efq{}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}})), hlf)
    case Bk.Term.Ann{+a, +b}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, b}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, b}})), hlf)
    case Bk.Term.Let{+q, +a, +b}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, a, b}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, a, b}})), hlf)
    case Bk.Term.App{+q, +a, +b}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{q, a, b}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{q, a, b}})), hlf)
    case Bk.Term.Var{+i}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Var{i}, +e => tg4.walk_leaf(Bk.Term.Var{i}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Ref{+k}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Ref{k}, +e => tg4.walk_leaf(Bk.Term.Ref{k}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Typ{+a}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Typ{a}, +e => tg4.walk_leaf(Bk.Term.Typ{a}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Min{+a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Min{a, b}, +e => tg4.walk_leaf(Bk.Term.Min{a, b}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.All{+q, +a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.All{q, a, b}, +e => tg4.walk_leaf(Bk.Term.All{q, a, b}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Sig{+q, +a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Sig{q, a, b}, +e => tg4.walk_leaf(Bk.Term.Sig{q, a, b}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Tup{+q, +a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Tup{q, a, b}, +e => tg4.walk_leaf(Bk.Term.Tup{q, a, b}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Enu{+k}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Enu{k}, +e => tg4.walk_leaf(Bk.Term.Enu{k}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Lab{+k}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Lab{k}, +e => tg4.walk_leaf(Bk.Term.Lab{k}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Eql{+a, +b, +c}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Eql{a, b, c}, +e => tg4.walk_leaf(Bk.Term.Eql{a, b, c}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rfl{}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Rfl{}, +e => tg4.walk_leaf(Bk.Term.Rfl{}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rwt{+a, +b, +c}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Rwt{a, b, c}, +e => tg4.walk_leaf(Bk.Term.Rwt{a, b, c}, e, {==}), List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})

def tg4.leaf.fx(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term,
  +hlf: {STM.stm.is_leaf(t) == True{} : Bool},
  fx: STM.STM.Fx<x, meta, extra, ctx, sbody>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t})):
  match fx:
    case STM.STM.Fx{+n, +T, +o, +hdef, +har4, +hnm, +kb}:
      tg4.leaf.go(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, t, hlf)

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
  tg4.leaf.fx(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, t, hlf, fx)

