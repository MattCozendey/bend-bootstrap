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
import ./sem_expr_top.bend as SXT
import ./sem_expr_mr.bend as MR
import ./sem_tree_eval.bend as STE
import ./sem_tree_exit.bend as STX
import ./sem_tree_g5s.bend as SG
import ./sem_tree_main.bend as STM
import ./sem_bit_root.bend as SBR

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
    @+hvm:{SX.sx.VmF(x, meta, st0) == True{} : Bool} ->
    SX.sx.Op(x, meta, extra, Lg.St.cells(st0), ctx)

def tg4.kfn(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>) -> tg4.KFn(x, meta, extra, ctx):
  match kb:
    case STM.STM.Kit{fn}:
      fn

def tg4.op(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>, +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +hh: {SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st0) == True{} : Bool}) ->
  SX.sx.Op(x, meta, extra, Lg.St.cells(st0), ctx):
  tg4.kfn(x, meta, extra, ctx, kb)(st0, nregs, L, rs, sp, fs, hh, hvm)

def tg4.kit(n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>, +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +hh: {SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st0) == True{} : Bool}) ->
  SX.sx.Kit(n, x, meta, extra, Lg.St.cells(st0), ctx):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (tg4.op(x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh, hvm), tg4.kit(p, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh, hvm))

def tg4.res(fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx,
  +kb: STM.STM.Kit<x, meta, extra, ctx>, +st0: Cr.Cir.State, +nregs: Nat, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +hh: {SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st0) == True{} : Bool}) ->
  SX.sx.Res(fuel, x, meta, extra, Lg.St.cells(st0), ctx):
  match fuel:
    case 0n:
      Unit{}
    case 1n++g:
      (+n => tg4.kit(n, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh, hvm),
        (tg4.res(g, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh, hvm),
         tg4.res(g, x, meta, extra, ctx, kb, st0, nregs, L, rs, sp, fs, hh, hvm)))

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

def tg4.w2steps.a(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +next_p: Nat, +bd: SS.Bound,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  +ea: {STM.stm.args(ss) == Nil{} : List<&2, El.Arg>},
  +edrop: {SS.ArgsDrop(next_p, p_args) == Nil{} : List<&2, El.Arg>},
  +ew: {El.Eval.walk(t, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))) == Some{Some{El.Term.subst(t, SS.EnvItems.terms(es), 0n)}} : Maybe<Maybe<Bk.Term>>},
  h1: Or(STM.stm.W(ds, t, es, ss, next_p, p_args, sbody), STM.stm.Fwd(ds, t, es, ss, next_p, p_args, sk)),
  tb: SS.TermBound(ds, SS.CallTerm(sk, p_args), bd)) -> Pr.Steps(ds, SS.CallTerm(sk, p_args), El.Term.subst(t, SS.EnvItems.terms(es), 0n)):
  match h1:
    case Inl{w}:
      SE.se.steps1.to_steps(ds, SS.CallTerm(sk, p_args), El.Term.subst(t, SS.EnvItems.terms(es), 0n), bd,
        tg4.leaf_steps(ds, sk, n, T, sbody, o, p_args, El.Term.subst(t, SS.EnvItems.terms(es), 0n), bd, hg, hv,
          (%ew : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args), _); w), tb))
    case Inr{fw}:
      (%edrop :
        Pr.Steps(ds, SS.CallTerm(sk, p_args), El.Term.spine(List.append(&2, El.Arg, Nil{}, _), El.Term.subst(t, SS.EnvItems.terms(es), 0n)));
        (%ea :
          Pr.Steps(ds, SS.CallTerm(sk, p_args), El.Term.spine(List.append(&2, El.Arg, _, SS.ArgsDrop(next_p, p_args)), El.Term.subst(t, SS.EnvItems.terms(es), 0n)));
          fw))

def tg4.w2steps(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term, +o: Bool,
  +p_args: List<&2, El.Arg>, +t: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +next_p: Nat, +bd: SS.Bound,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  +ea: {STM.stm.args(ss) == Nil{} : List<&2, El.Arg>},
  +edrop: {SS.ArgsDrop(next_p, p_args) == Nil{} : List<&2, El.Arg>},
  +ew: {El.Eval.walk(t, SS.EnvItems.terms(es), List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))) == Some{Some{El.Term.subst(t, SS.EnvItems.terms(es), 0n)}} : Maybe<Maybe<Bk.Term>>},
  +hn: {SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)) == False{} : Bool},
  hw: STM.stm.W2(ds, t, es, ss, next_p, p_args, sbody, sk),
  tb: SS.TermBound(ds, SS.CallTerm(sk, p_args), bd)) -> Pr.Steps(ds, SS.CallTerm(sk, p_args), El.Term.subst(t, SS.EnvItems.terms(es), 0n)):
  match hw:
    case Inl{pq}:
      (h1, hls) = pq
      tg4.w2steps.a(ds, sk, n, T, sbody, o, p_args, t, es, ss, next_p, bd, hg, hv, ea, edrop, ew, h1, tb)
    case Inr{p}:
      (stk, hef) = p
      K.bool.ff(Pr.Steps(ds, SS.CallTerm(sk, p_args), El.Term.subst(t, SS.EnvItems.terms(es), 0n)),
        Equal.trans(Bool, False{}, SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)), True{},
          Equal.sym(Bool, SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)), False{}, hn), hef))

def tg4.or_l_of(a: Bool, +b: Bool, +h: {a || b == True{} : Bool}, +hb: {b == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.ff({False{} == True{} : Bool}, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, hb), h))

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
  hw: STM.stm.W2(Hp.Cx.ds(x), t, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  +hn: {SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)) == False{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hro: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, t, bd)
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
  +p4 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(ds, ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
  +p5 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
  +p6 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hpre)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  +hp1 = K.bool.and_l(p1, p2, g2)
  +hlv = K.bool.and_l(SS.LiveVarsOk(es, t, 0n), STM.stm.ScVals(ds, ss),
    tg4.or_l_of(SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(ds, ss), SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)),
      K.bool.and_r(p1 && p2 && p3, p4, g4), hn))
  +hnm = K.bool.and_r(p1 && p2 && p3 && p4, p5, h5)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +hvmk = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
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
  +hv = STE.ste.ct_vals(ds, sk, p_args, qm, hamm)
  eok : SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, True{}, t, nr, Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}}) =
    (%Equal.sym(Maybe<&2, Cg.Cg.Out>, Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}}, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})), heq) :
      SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, True{}, t, nr, _);
      SXT.sxt.main(128n, x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr},
        tg4.res(128n, x, meta, extra, ctx, kb, st, nregs, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hcgh, hvmk)))
  SE.se.termbound.with_dup(ds, SS.CallTerm(sk, p_args), bd, tb, SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)), tbA => tbR =>
    tg4.tail.fin(x, meta, extra, nregs, ctx, s, 1n+nr, nr, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, tgt, bd, tbR,
      tg4.w2steps(ds, sk, n, T, sbody, o, p_args, t, es, ss, next_p, bd, hdef, hv, ea, edrop, ew, hn, hw, tbA),
      tbT => eok(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hfr, ee, eo, hpre1, tbT, her, hro)))

def tg4.tail.so(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  hnef: @+n:Nat -> {SG.tg5.Ef(t, n) == False{} : Bool},
  +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +heq: {Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})) : Maybe<&2, Cg.Cg.Out>},
  +hc: {Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool}
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Nil{}, owned, next_p, nr, t, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
    +ee => +esc => +eo => +hpre => +hhd => hw => hro => tb => hfr => her =>
    tg4.tail.run(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, owned, next_p, nr, t, hwl, s, mr, dp, cf, ue, ul, hnt, heq, hc, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, ee, esc, eo, hpre,
      hw, hnef(List.length(&2, STM.STM.Sc, ss)), tb, hro, hfr, her)

def tg4.tail.scr(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  hnef: @+n:Nat -> {SG.tg5.Ef(t, n) == False{} : Bool},
  +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +heq: {Some{Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt}} == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})) : Maybe<&2, Cg.Cg.Out>},
  scruts: List<&2, Cg.Cg.Scrut>
) -> {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool} -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, s, mr, ul, False{}):
  match scruts:
    case Nil{}:
      +hc => tg4.tail.so(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, owned, next_p, nr, t, hwl, hnef, s, mr, dp, cf, ue, ul, hnt, heq, hc)
    case Con{+c, +rest}:
      +hc => K.bool.ff(STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{c, rest}, owned, next_p, nr, t, s, mr, ul, False{}), hc)

def tg4.tail.mok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  hnef: @+n:Nat -> {SG.tg5.Ef(t, n) == False{} : Bool},
  m: Maybe<&2, Cg.Cg.Out>
) -> {m == Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})) : Maybe<&2, Cg.Cg.Out>} -> {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, False{}, m):
  match m:
    case None{}:
      +heq => +hc => Unit{}
    case Some{Cg.Cg.Out{+s, +mr, +dp, +cf, +ue, +ul, +hnt}}:
      +heq => +hc => tg4.tail.scr(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, owned, next_p, nr, t, hwl, hnef, s, mr, dp, cf, ue, ul, hnt, heq, scruts)(hc)

# the tail branch of a node: tbr.bool(scruts empty && next_p == ar, tail expr of t, None)
def tg4.tail.sel(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term,
  hwl: @+e:List<&2, Bk.Term> -> {El.Eval.walk(t, e, Nil{}) == Some{Some{El.Term.subst(t, e, 0n)}} : Maybe<Maybe<Bk.Term>>},
  hnef: @+n:Nat -> {SG.tg5.Ef(t, n) == False{} : Bool},
  b: Bool
) -> {b == List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, False{},
    Cg.Cg.tbr.bool(b, _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})), _ => None{})):
  match b:
    case True{}:
      +hb => tg4.tail.mok(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, t, hwl, hnef, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, t, nr})))({==}, Equal.sym(Bool, True{}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)), hb))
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
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Var{i}, +e => tg4.walk_leaf(Bk.Term.Var{i}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Ref{+k}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Ref{k}, +e => tg4.walk_leaf(Bk.Term.Ref{k}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Typ{+a}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Typ{a}, +e => tg4.walk_leaf(Bk.Term.Typ{a}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Min{+a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Min{a, b}, +e => tg4.walk_leaf(Bk.Term.Min{a, b}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.All{+q, +a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.All{q, a, b}, +e => tg4.walk_leaf(Bk.Term.All{q, a, b}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Sig{+q, +a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Sig{q, a, b}, +e => tg4.walk_leaf(Bk.Term.Sig{q, a, b}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Tup{+q, +a, +b}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Tup{q, a, b}, +e => tg4.walk_leaf(Bk.Term.Tup{q, a, b}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Enu{+k}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Enu{k}, +e => tg4.walk_leaf(Bk.Term.Enu{k}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Lab{+k}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Lab{k}, +e => tg4.walk_leaf(Bk.Term.Lab{k}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Eql{+a, +b, +c}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Eql{a, b, c}, +e => tg4.walk_leaf(Bk.Term.Eql{a, b, c}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rfl{}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Rfl{}, +e => tg4.walk_leaf(Bk.Term.Rfl{}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rwt{+a, +b, +c}:
      tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.Rwt{a, b, c}, +e => tg4.walk_leaf(Bk.Term.Rwt{a, b, c}, e, {==}), +n => {==}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})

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
# 7. App nodes
# =============================================================================

def tg4.app_takes_eq(t: Bk.Term) -> {Cg.Cg.app_takes(t) == El.Term.takes(El.Term.head(t)) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      {==}
    case Bk.Term.Typ{+a}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +a, +b}:
      {==}
    case Bk.Term.Lam{+q, +b}:
      {==}
    case Bk.Term.App{+q, +a, +b}:
      tg4.app_takes_eq(a)
    case Bk.Term.Sig{+q, +a, +b}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+b}:
      {==}
    case Bk.Term.Enu{+k}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +c}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +c}:
      {==}

def tg4.walk_appv(+aq: Bk.Quan, +fn: Bk.Term, +vi: Nat,
  +hnt: {El.Term.takes(El.Term.head(fn)) == False{} : Bool}, +e: List<&2, Bk.Term>) -> {El.Eval.walk(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}:
  (%Equal.sym(Bool, El.Term.takes(El.Term.head(fn)), False{}, hnt) :
    {El.Eval.walk.app(_, El.Eval.walk(fn, e, Con{El.Arg{aq, El.Env.sub(e, vi)}, Nil{}}),
      El.Term.spine(Nil{}, El.Term.subst(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, e, 0n))) == Some{Some{El.Term.subst(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, e, 0n)}} : Maybe<Maybe<Bk.Term>>};
    {==})

def tg4.walk_app(+aq: Bk.Quan, +fn: Bk.Term, arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +e: List<&2, Bk.Term>) -> {El.Eval.walk(Bk.Term.App{aq, fn, arg}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.App{aq, fn, arg}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}:
  match arg:
    case Bk.Term.Var{+i}:
      K.bool.ff({El.Eval.walk(Bk.Term.App{aq, fn, Bk.Term.Var{i}}, e, Nil{}) == Some{Some{El.Term.subst(Bk.Term.App{aq, fn, Bk.Term.Var{i}}, e, 0n)}} : Maybe<Maybe<Bk.Term>>}, Equal.sym(Bool, True{}, False{}, hnv))
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      {==}
    case Bk.Term.Typ{+a}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +a, +b}:
      {==}
    case Bk.Term.Lam{+q, +b}:
      {==}
    case Bk.Term.App{+q, +a, +b}:
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+b}:
      {==}
    case Bk.Term.Enu{+k}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +c}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +c}:
      {==}

def tg4.ef_app(+aq: Bk.Quan, +fn: Bk.Term, arg: Bk.Term, +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +n: Nat) -> {SG.tg5.Ef(Bk.Term.App{aq, fn, arg}, n) == False{} : Bool}:
  match arg:
    case Bk.Term.Var{+i}:
      K.bool.ff({SG.tg5.Ef(Bk.Term.App{aq, fn, Bk.Term.Var{i}}, n) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hnv))
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      {==}
    case Bk.Term.Typ{+a}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +a, +b}:
      {==}
    case Bk.Term.Lam{+q, +b}:
      {==}
    case Bk.Term.App{+q, +a, +b}:
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+b}:
      {==}
    case Bk.Term.Enu{+k}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +c}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +c}:
      {==}

# the seq branch (live arg into a fresh cell, then fn's tree on it): OPEN, see the report
def tg4.app.inner(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  c: Bool
) -> {c == El.Quan.live(aq) && Cg.Cg.takes_term(fn) : Bool} -> {List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) == True{} : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, False{},
    Cg.Cg.tbr.bool(c, _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), oa =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
          Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob))), _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})))):
  match c:
    case True{}:
      +hc => +hB => ?TODO
    case False{}:
      +hc => +hB => tg4.tail.mok(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, +e => tg4.walk_app(aq, fn, arg, hnv, e), +n => tg4.ef_app(aq, fn, arg, hnv, n), Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})))({==}, hB)

def tg4.app.sel(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  b: Bool
) -> {b == List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)) : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, arg}, False{},
    Cg.Cg.tbr.bool(b, _ => Cg.Cg.tbr.bool(El.Quan.live(aq) && Cg.Cg.takes_term(fn), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), oa =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
          Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob))), _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))), _ => None{})):
  match b:
    case True{}:
      +hb => tg4.app.inner(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, arg, hnv, ih, El.Quan.live(aq) && Cg.Cg.takes_term(fn))({==}, Equal.sym(Bool, True{}, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)), hb))
    case False{}:
      +hb => Unit{}

def tg4.app.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  match arg:
    case Bk.Term.Var{+i}:
      K.bool.ff(STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{i}}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{i}}})), Equal.sym(Bool, True{}, False{}, hnv))
    case Bk.Term.Ref{+k}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{k}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Ann{+a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Let{+q, +a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Typ{+a}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{a}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Min{+a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.All{+q, +a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Lam{+q, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{q, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.App{+q, +a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Sig{+q, +a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Tup{+q, +a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{q, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Prj{+b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Enu{+k}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{k}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Lab{+k}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{k}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Mat{+k, +a, +b}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{k, a, b}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Efq{}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Eql{+a, +b, +c}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{a, b, c}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rfl{}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})
    case Bk.Term.Rwt{+a, +b, +c}:
      tg4.app.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{a, b, c}, hnv, ih, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})

def tg4.app.fx(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hnv: {STM.stm.is_var(arg) == False{} : Bool},
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  fx: STM.STM.Fx<x, meta, extra, ctx, sbody>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  match fx:
    case STM.STM.Fx{+n, +T, +o, +hdef, +har4, +hnm, +kb}:
      tg4.app.go(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, arg, hnv, ih)

# =============================================================================
# 8. The App-on-a-var recursion: fn's tree on the var's cell
# =============================================================================

# one level of LiveVarsOk: (live || !(fh || fm)) && A  ->  (live || !fh) && B, and -> (live || !fm) && B
def tg4.imp_l(live: Bool, fh: Bool, fm: Bool, a: Bool, +b: Bool, +hab: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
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

def tg4.imp_r(live: Bool, fh: Bool, fm: Bool, a: Bool, +b: Bool, +hab: {Bool.or(Bool.not(a), b) == True{} : Bool}) ->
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

def tg4.mp(a: Bool, +b: Bool, +h: {Bool.or(Bool.not(a), b) == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.bool.ff({b == True{} : Bool}, ha)

def tg4.lvo_appl(es: List<&2, SS.EnvItem>, aq: Bk.Quan, +fn: Bk.Term, +a: Bk.Term, +d: Nat,
  +hq: {El.Quan.live(aq) == True{} : Bool}) -> {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.App{aq, fn, a}, d)), SS.LiveVarsOk(es, fn, d)) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r0, +live, +t0}, +rest}:
      match aq:
        case Bk.Quan.Q0{}:
          K.bool.ff({Bool.or(Bool.not(SS.LiveVarsOk(Con{SS.EnvItem{r0, live, t0}, rest}, Bk.Term.App{Bk.Quan.Q0{}, fn, a}, d)), SS.LiveVarsOk(Con{SS.EnvItem{r0, live, t0}, rest}, fn, d)) == True{} : Bool}, hq)
        case Bk.Quan.Q1{}:
          tg4.imp_l(live, Cg.Cg.free_in(fn, d), Cg.Cg.free_in(a, d), SS.LiveVarsOk(rest, Bk.Term.App{Bk.Quan.Q1{}, fn, a}, 1n+d),
            SS.LiveVarsOk(rest, fn, 1n+d), tg4.lvo_appl(rest, Bk.Quan.Q1{}, fn, a, 1n+d, hq))
        case Bk.Quan.Q2{}:
          tg4.imp_l(live, Cg.Cg.free_in(fn, d), Cg.Cg.free_in(a, d), SS.LiveVarsOk(rest, Bk.Term.App{Bk.Quan.Q2{}, fn, a}, 1n+d),
            SS.LiveVarsOk(rest, fn, 1n+d), tg4.lvo_appl(rest, Bk.Quan.Q2{}, fn, a, 1n+d, hq))

def tg4.lvo_appr(es: List<&2, SS.EnvItem>, aq: Bk.Quan, +fn: Bk.Term, +a: Bk.Term, +d: Nat,
  +hq: {El.Quan.live(aq) == True{} : Bool}) -> {Bool.or(Bool.not(SS.LiveVarsOk(es, Bk.Term.App{aq, fn, a}, d)), SS.LiveVarsOk(es, a, d)) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r0, +live, +t0}, +rest}:
      match aq:
        case Bk.Quan.Q0{}:
          K.bool.ff({Bool.or(Bool.not(SS.LiveVarsOk(Con{SS.EnvItem{r0, live, t0}, rest}, Bk.Term.App{Bk.Quan.Q0{}, fn, a}, d)), SS.LiveVarsOk(Con{SS.EnvItem{r0, live, t0}, rest}, a, d)) == True{} : Bool}, hq)
        case Bk.Quan.Q1{}:
          tg4.imp_r(live, Cg.Cg.free_in(fn, d), Cg.Cg.free_in(a, d), SS.LiveVarsOk(rest, Bk.Term.App{Bk.Quan.Q1{}, fn, a}, 1n+d),
            SS.LiveVarsOk(rest, a, 1n+d), tg4.lvo_appr(rest, Bk.Quan.Q1{}, fn, a, 1n+d, hq))
        case Bk.Quan.Q2{}:
          tg4.imp_r(live, Cg.Cg.free_in(fn, d), Cg.Cg.free_in(a, d), SS.LiveVarsOk(rest, Bk.Term.App{Bk.Quan.Q2{}, fn, a}, 1n+d),
            SS.LiveVarsOk(rest, a, 1n+d), tg4.lvo_appr(rest, Bk.Quan.Q2{}, fn, a, 1n+d, hq))

def tg4.mul_le(n: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(n, a), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      SE.se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, tg4.mul_le(p, a, b, h))

def tg4.eroom_fn(+L: List<&2, U32>, +aq: Bk.Quan, +fn: Bk.Term, +a: Bk.Term, bd: SS.Bound,
  h: SS.ERoom(L, Bk.Term.App{aq, fn, a}, bd)) -> SS.ERoom(L, fn, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      +sf = Pg.Term.size(fn)
      +st = Pg.Term.size(Bk.Term.App{aq, fn, a})
      +hs : {Nat.is_le(sf, st) == True{} : Bool} = SE.se.nat_le_succ_r(sf, Nat.add(sf, Pg.Term.size(a)), SE.se.nat_le_add_r(sf, Pg.Term.size(a)))
      SE.se.nat_le_trans(Nat.add(n, Nat.mul(4n, sf)), Nat.add(n, Nat.mul(4n, st)), cap,
        SE.se.nat_le_add_both(n, n, Nat.mul(4n, sf), Nat.mul(4n, st), SE.se.nat_le_refl(n), tg4.mul_le(4n, sf, st, hs)), h)

def tg4.IHFn(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +f: Nat) -> Type:
  @+env:List<&2, Nat> -> @+scruts:List<&2, Cg.Cg.Scrut> -> @+owned:List<&2, Nat> -> @+next_p:Nat ->
    @+nr:Nat -> @+task:Cg.Cg.TTask ->
    STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, task,
      Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, task))

def tg4.ihfn(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +f: Nat, +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>) -> tg4.IHFn(x, meta, extra, nregs, ctx, sbody, f):
  match ih:
    case STM.STM.IH{fn}:
      fn

def tg4.or_r(a: Bool, +b: Bool, +hb: {b == True{} : Bool}) -> {a || b == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hb

def tg4.rtin_dup.r(+c0: U32, +d0: Nat, +t0: Bk.Term, +rest: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32,
  pr: {STM.stm.RtInB(rest, st, c) == True{} : Bool} & SE.se.RtIn(rest, st, c)) ->
  {STM.stm.RtInB(Con{Hp.Rt{c0, d0, t0}, rest}, st, c) == True{} : Bool} & SE.se.RtIn(Con{Hp.Rt{c0, d0, t0}, rest}, st, c):
  (bb, r2) = pr
  (tg4.or_r(SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)), STM.stm.RtInB(rest, st, c), bb), Inr{r2})

def tg4.rtin_dup(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, h: SE.se.RtIn(rs, st, c)) ->
  {STM.stm.RtInB(rs, st, c) == True{} : Bool} & SE.se.RtIn(rs, st, c):
  match rs:
    case Nil{}:
      Empty.absurd({STM.stm.RtInB(Nil{}, st, c) == True{} : Bool} & SE.se.RtIn(Nil{}, st, c), h)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest}:
      match h:
        case Inl{+e}:
          ((%Equal.sym(Bool, SE.se.Sub(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c0)), True{}, e) : {Bool.or(_, STM.stm.RtInB(rest, st, c)) == True{} : Bool}; {==}), Inl{e})
        case Inr{r}:
          tg4.rtin_dup.r(c0, d0, t0, rest, st, c, tg4.rtin_dup(rest, st, c, r))

def tg4.ERL(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, m: Maybe<&2, Nat>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{+r}:
      {STM.stm.RtInB(rs, st, Lg.St.reg(st, r)) || STM.stm.StB(st, Lg.St.reg(st, r)) == True{} : Bool}

def tg4.rtor_l(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  pr: {STM.stm.RtInB(rs, st, c) == True{} : Bool} & SE.se.RtIn(rs, st, c)) ->
  {STM.stm.RtInB(rs, st, c) || STM.stm.StB(st, c) == True{} : Bool} & SE.se.RtOr(rs, st, c, t):
  (+bb, r2) = pr
  (K.bool.or_l(STM.stm.RtInB(rs, st, c), STM.stm.StB(st, c), bb), Inl{r2})

def tg4.rtor_b(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  pr: {STM.stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool} & SE.se.RtIn(SBR.sbr.Rts(), st, c)) ->
  {STM.stm.RtInB(rs, st, c) || STM.stm.StB(st, c) == True{} : Bool} & SE.se.RtOr(rs, st, c, t):
  (+bb, r2) = pr
  (tg4.or_r(STM.stm.RtInB(rs, st, c), STM.stm.StB(st, c), K.bool.or_r(U32.is_eq(c, Mc.I.lab(Mc.N.unit())), STM.stm.RtInB(SBR.sbr.Rts(), st, c), bb)), Inr{Inr{r2}})

def tg4.rtor_dup.u(+rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term, h: Or(SE.se.RtU(c, t), SE.se.RtB(st, c))) ->
  {STM.stm.RtInB(rs, st, c) || STM.stm.StB(st, c) == True{} : Bool} & SE.se.RtOr(rs, st, c, t):
  match h:
    case Inr{bb}:
      tg4.rtor_b(rs, st, c, t, tg4.rtin_dup(SBR.sbr.Rts(), st, c, bb))
    case Inl{u}:
      (+e0, et) = u
      u2 : SE.se.RtU(c, t) = (e0, et)
      +hq : {U32.is_eq(c, Mc.I.lab(Mc.N.unit())) == True{} : Bool} =
        (%Equal.sym(U32, c, Mc.I.lab(Mc.N.unit()), e0) : {U32.is_eq(_, Mc.I.lab(Mc.N.unit())) == True{} : Bool}; ST.st.u32_eq_refl(Mc.I.lab(Mc.N.unit())))
      (tg4.or_r(STM.stm.RtInB(rs, st, c), STM.stm.StB(st, c), K.bool.or_l(U32.is_eq(c, Mc.I.lab(Mc.N.unit())), STM.stm.RtInB(SBR.sbr.Rts(), st, c), hq)), Inr{Inl{u2}})

def tg4.rtor_dup(+rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term, h: SE.se.RtOr(rs, st, c, t)) ->
  {STM.stm.RtInB(rs, st, c) || STM.stm.StB(st, c) == True{} : Bool} & SE.se.RtOr(rs, st, c, t):
  match h:
    case Inl{r}:
      tg4.rtor_l(rs, st, c, t, tg4.rtin_dup(rs, st, c, r))
    case Inr{bu}:
      tg4.rtor_dup.u(rs, st, c, t, bu)

def tg4.er_look.hd(+r: Nat, +lv: Bool, +t: Bk.Term, +rest: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +x: Hp.Cx, +meta: Mc.Img.Trie,
  pr: {STM.stm.RtInB(rs, st, Lg.St.reg(st, r)) || STM.stm.StB(st, Lg.St.reg(st, r)) == True{} : Bool} & SE.se.RtOr(rs, st, Lg.St.reg(st, r), t),
  p: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) == True{} : Bool} & SE.se.EnvRooted(rest, st, rs, x, meta)) ->
  {STM.stm.RtInB(rs, st, Lg.St.reg(st, r)) || STM.stm.StB(st, Lg.St.reg(st, r)) == True{} : Bool} & SE.se.EnvRooted(Con{SS.EnvItem{r, lv, t}, rest}, st, rs, x, meta):
  (bb, h2) = pr
  (bb, (h2, p))

def tg4.er_look.tl(+r: Nat, +lv: Bool, +t: Bk.Term, +rest: List<&2, SS.EnvItem>, +j: Nat, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +x: Hp.Cx, +meta: Mc.Img.Trie,
  hrt: SE.se.RtOr(rs, st, Lg.St.reg(st, r), t),
  +hh: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) == True{} : Bool},
  pr: tg4.ERL(rs, st, Cg.Cg.env.get(SS.EnvItems.regs(rest), j)) & SE.se.EnvRooted(rest, st, rs, x, meta)) ->
  tg4.ERL(rs, st, Cg.Cg.env.get(SS.EnvItems.regs(rest), j)) & SE.se.EnvRooted(Con{SS.EnvItem{r, lv, t}, rest}, st, rs, x, meta):
  (bl, r2) = pr
  (bl, (hrt, (hh, r2)))

def tg4.er_look(es: List<&2, SS.EnvItem>, i: Nat, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie,
  h: SE.se.EnvRooted(es, st, rs, x, meta)) ->
  tg4.ERL(rs, st, Cg.Cg.env.get(SS.EnvItems.regs(es), i)) & SE.se.EnvRooted(es, st, rs, x, meta):
  match es i:
    case Nil{} _:
      (Unit{}, h)
    case Con{SS.EnvItem{+r, +lv, +t}, +rest} 0n:
      (hrt, p) = h
      tg4.er_look.hd(r, lv, t, rest, st, rs, x, meta, tg4.rtor_dup(rs, st, Lg.St.reg(st, r), t, hrt), p)
    case Con{SS.EnvItem{+r, +lv, +t}, +rest} 1n++j:
      (hrt, p) = h
      (hh, rest_er) = p
      tg4.er_look.tl(r, lv, t, rest, j, st, rs, x, meta, hrt, hh, tg4.er_look(rest, j, st, rs, x, meta, rest_er))

def tg4.sg_app2(a: Bool, l: Bool, e: Bool, +g: Bool, +lf: Bool, +le: Bool, +ha: {a == True{} : Bool}, +hl: {l == True{} : Bool},
  +h: {Bool.or(Bool.or(a && l && e, Bool.pick(Bool, a, l && (e || g), lf)), le) == True{} : Bool}) -> {(e || g) || le == True{} : Bool}:
  match a l e:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      h
    case False{} _ _:
      K.bool.ff({(e || g) || le == True{} : Bool}, ha)
    case True{} False{} _:
      K.bool.ff({(e || g) || le == True{} : Bool}, hl)

def tg4.sg_app(a: Bool, l: Bool, e: Bool, +g: Bool, +lf: Bool, +ha: {a == True{} : Bool}, +hl: {l == True{} : Bool},
  +h: {Bool.or(a && l && e, Bool.pick(Bool, a, l && (e || g), lf)) == True{} : Bool}) -> {e || g == True{} : Bool}:
  match a l e:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      h
    case False{} _ _:
      K.bool.ff({e || g == True{} : Bool}, ha)
    case True{} False{} _:
      K.bool.ff({e || g == True{} : Bool}, hl)

def tg4.hd_app(a: Bool, l: Bool, al: Bool, +e: Bool, +ha: {a == True{} : Bool}, +hl: {l == True{} : Bool},
  +h: {Bool.or(al, a && l && e) == True{} : Bool}) -> {Bool.or(l && al, e) == True{} : Bool}:
  match a l al:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      h
    case False{} _ _:
      K.bool.ff({Bool.or(l && al, e) == True{} : Bool}, ha)
    case True{} False{} _:
      K.bool.ff({Bool.or(l && al, e) == True{} : Bool}, hl)

def tg4.LookQ(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Bk.Term, m: Maybe<&2, Nat>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{+r}:
      {SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, v) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) == True{} : Bool}

def tg4.env_look(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  es: List<&2, SS.EnvItem>, i: Nat,
  +he: {SS.EnvOk(x, meta, k, nr, st, L, es) == True{} : Bool}
) -> tg4.LookQ(x, meta, k, nr, st, L, El.Env.sub(SS.EnvItems.terms(es), i), Cg.Cg.env.get(SS.EnvItems.regs(es), i)):
  match es i:
    case Nil{} _:
      Unit{}
    case Con{SS.EnvItem{+r, +lv, +t}, +rest} 0n:
      K.bool.and_l(SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), Bool.not(lv) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
        K.bool.and_l(SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(lv) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, k, nr, st, L, rest), he))
    case Con{SS.EnvItem{+r, +lv, +t}, +rest} 1n++j:
      tg4.env_look(x, meta, k, nr, st, L, rest, j,
        K.bool.and_r(SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(lv) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, k, nr, st, L, rest), he))

def tg4.or_lt(a: Bool, +b: Bool, +ha: {a == True{} : Bool}) -> {a || b == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.ff({False{} || b == True{} : Bool}, ha)

def tg4.appv.p4c(+x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +env: List<&2, Nat>, +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat, +rv: Nat,
  +hm: {Some{rv} == Cg.Cg.env.get(env, vi) : Maybe<&2, Nat>},
  +ee: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +hlive: {El.Quan.live(aq) == True{} : Bool},
  +henv: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool},
  +hA: {SS.LiveVarsOk(es, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss) == True{} : Bool}
) -> {SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss}) == True{} : Bool}:
  +ds = Hp.Cx.ds(x)
  +v = El.Env.sub(SS.EnvItems.terms(es), vi)
  +c = Lg.St.reg(st, rv)
  +LA = SS.LiveVarsOk(es, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, 0n)
  +hlvA = K.bool.and_l(LA, STM.stm.ScVals(ds, ss), hA)
  +hsv = K.bool.and_r(LA, STM.stm.ScVals(ds, ss), hA)
  +hlvf = tg4.mp(LA, SS.LiveVarsOk(es, fn, 0n), tg4.lvo_appl(es, aq, fn, Bk.Term.Var{vi}, 0n, hlive), hlvA)
  +hlvv = tg4.mp(LA, SS.LiveVarsOk(es, Bk.Term.Var{vi}, 0n), tg4.lvo_appr(es, aq, fn, Bk.Term.Var{vi}, 0n, hlive), hlvA)
  hlook0 = SX.sx.var.look(x, meta, ar, nr, st, L, es, vi, henv, hlvv)
  +R = SS.EnvRegValid(ar, nr, rv)
  +H = SS.V.held.at(x, meta, st, c, 0n, v)
  +I = Hp.V.in(x, st, L, c)
  +A = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
  +V = El.Eval.vals(ds, v, False{})
  +hlook : {R && (H && I && A && V) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Nat>, Some{rv}, Cg.Cg.env.get(env, vi), hm) : SX.sx.LookR(x, meta, ar, nr, st, L, _, v);
      (%ee : SX.sx.LookR(x, meta, ar, nr, st, L, Cg.Cg.env.get(_, vi), v); hlook0))
  +hV = K.bool.and_r(H && I && A, V, K.bool.and_r(R, H && I && A && V, hlook))
  +Q = Bool.or(Bool.not(El.Quan.live(aq)), V)
  +hQ : {Q == True{} : Bool} = (%Equal.sym(Bool, El.Quan.live(aq), True{}, hlive) : {Bool.or(Bool.not(_), V) == True{} : Bool}; hV)
  K.bool.and_i(SS.LiveVarsOk(es, fn, 0n), Q && STM.stm.ScVals(ds, ss), hlvf, K.bool.and_i(Q, STM.stm.ScVals(ds, ss), hQ, hsv))

def tg4.appv.p4(+x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +env: List<&2, Nat>, +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat, +rv: Nat,
  +hm: {Some{rv} == Cg.Cg.env.get(env, vi) : Maybe<&2, Nat>},
  +ee: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +hlive: {El.Quan.live(aq) == True{} : Bool},
  +henv: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool},
  c: Bool
) -> {c == (SS.LiveVarsOk(es, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) : Bool} ->
  {c || SG.tg5.Ef(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool} ->
  {(SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss})) || SG.tg5.Ef(fn, 1n+List.length(&2, STM.STM.Sc, ss)) == True{} : Bool}:
  match c:
    case True{}:
      +hc => +h =>
        tg4.or_lt(SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss}), SG.tg5.Ef(fn, 1n+List.length(&2, STM.STM.Sc, ss)),
          tg4.appv.p4c(x, meta, ar, nr, st, L, es, ss, env, aq, fn, vi, rv, hm, ee, hlive, henv,
            Equal.sym(Bool, True{}, SS.LiveVarsOk(es, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss), hc)))
    case False{}:
      +hc => +h =>
        tg4.or_r(SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss}), SG.tg5.Ef(fn, 1n+List.length(&2, STM.STM.Sc, ss)),
          K.bool.and_r(Cg.Cg.app_takes(fn) && El.Quan.live(aq), SG.tg5.Ef(fn, 1n+List.length(&2, STM.STM.Sc, ss)), h))

def tg4.appv.w2a(+ds: List<&2, Bk.Def>, +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat, +rv: Nat, +es: List<&2, SS.EnvItem>,
  +ss: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>, +sbody: Bk.Term, +sk: List<&2, Word(8n)>,
  +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool},
  h1: Or(STM.stm.W(ds, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, es, ss, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, es, ss, next_p, p_args, sk))) ->
  Or(STM.stm.W(ds, fn, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss}, next_p, p_args, sbody), STM.stm.Fwd(ds, fn, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss}, next_p, p_args, sk)):
  match h1:
    case Inl{w}:
      Inl{(%ht : STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, p_args),
        El.Eval.walk.app(_, El.Eval.walk(fn, SS.EnvItems.terms(es), Con{El.Arg{aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args))}),
          El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args)), El.Term.subst(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, SS.EnvItems.terms(es), 0n))));
        w)}
    case Inr{fw}:
      Inr{fw}

def tg4.appv.w2(+ds: List<&2, Bk.Def>, +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat, +rv: Nat, +es: List<&2, SS.EnvItem>,
  +ss: List<&2, STM.STM.Sc>, +next_p: Nat, +p_args: List<&2, El.Arg>, +sbody: Bk.Term, +sk: List<&2, Word(8n)>,
  +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool},
  k: {SS.LiveVarsOk(es, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, 0n) && STM.stm.ScVals(ds, ss) == True{} : Bool} ->
    {SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(ds, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss}) == True{} : Bool},
  hw: STM.stm.W2(ds, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, es, ss, next_p, p_args, sbody, sk)) -> STM.stm.W2(ds, fn, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, El.Env.sub(SS.EnvItems.terms(es), vi)}, ss}, next_p, p_args, sbody, sk):
  match hw:
    case Inl{pq}:
      (h1, hls) = pq
      Inl{(tg4.appv.w2a(ds, aq, fn, vi, rv, es, ss, next_p, p_args, sbody, sk, ht, h1), k(hls))}
    case Inr{p}:
      (stk, hef) = p
      +n = List.length(&2, STM.STM.Sc, ss)
      Inr{(stk, K.bool.and_r(Cg.Cg.app_takes(fn) && El.Quan.live(aq), SG.tg5.Ef(fn, 1n+n), hef))}

def tg4.appv.run(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat, +rv: Nat,
  +hm: {Some{rv} == Cg.Cg.env.get(env, vi) : Maybe<&2, Nat>}, +hlive: {El.Quan.live(aq) == True{} : Bool}, +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool},
  +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, fn, s, mr, ul, False{}),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +ee: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +esc: {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>},
  +eo: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, ss), STM.stm.HeadOk(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, ss)) || SG.tg5.Ef(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  pr: tg4.ERL(SX.sx.Roots(st, os, p_args, rs_caller), st, Cg.Cg.env.get(SS.EnvItems.regs(es), vi)) &
    SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)):
  (hbl0, hro) = pr
  +ds = Hp.Cx.ds(x)
  +ks = Hp.Cx.ks(x)
  +ar = Cg.Cg.ctx.arity(ctx)
  +E = SS.EnvItems.terms(es)
  +v = El.Env.sub(E, vi)
  +c = Lg.St.reg(st, rv)
  +m0 = Lg.St.cells(st)
  +ss2 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{rv}, aq, v}, ss}
  +p1 = SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +p2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
  +p3 = Nat.is_le(next_p, ar)
  +n = List.length(&2, STM.STM.Sc, ss)
  +p4 = (SS.LiveVarsOk(es, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, 0n) && STM.stm.ScVals(ds, ss)) || SG.tg5.Ef(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, n)
  +p5 = STM.stm.NamesOk(ks, Bk.Term.App{aq, fn, Bk.Term.Var{vi}})
  +D = SS.ArgsDrop(next_p, p_args)
  +RT = SX.sx.Roots(st, os, p_args, rs_caller)
  +p6 = SG.tg5.Sg(Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, n, D) || Nat.is_le(ar, next_p)
  +p7 = STM.stm.ScRt(ss, st, RT)
  +h6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hpre)
  +hsr = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, hpre)
  +h5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +hsgp = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +hta : {Cg.Cg.app_takes(fn) == True{} : Bool} =
    Equal.trans(Bool, Cg.Cg.app_takes(fn), El.Term.takes(El.Term.head(fn)), True{}, tg4.app_takes_eq(fn), ht)
  +g4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h5)
  +g3 = K.bool.and_l(p1 && p2 && p3, p4, g4)
  +g2 = K.bool.and_l(p1 && p2, p3, g3)
  +hp1 = K.bool.and_l(p1, p2, g2)
  +hss = K.bool.and_r(p1, p2, g2)
  +hnp = K.bool.and_r(p1 && p2, p3, g3)
  +hnm = K.bool.and_r(p1 && p2 && p3 && p4, p5, h5)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hp1)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hP4 = K.bool.and_r(p1 && p2 && p3, p4, g4)
  hlq0 = tg4.env_look(x, meta, ar, nr, st, L, es, vi, henv)
  +hsc : {STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{rv}, aq, v) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Nat>, Some{rv}, Cg.Cg.env.get(env, vi), hm) : tg4.LookQ(x, meta, ar, nr, st, L, v, _);
      (%ee : tg4.LookQ(x, meta, ar, nr, st, L, v, Cg.Cg.env.get(_, vi)); hlq0))
  +q2 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2)
  +hscs2 : {q2 == True{} : Bool} = K.bool.and_i(STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{rv}, aq, v), p2, hsc, hss)
  +q4 = (SS.LiveVarsOk(es, fn, 0n) && STM.stm.ScVals(ds, ss2)) || SG.tg5.Ef(fn, 1n+n)
  +hq4 : {q4 == True{} : Bool} = tg4.appv.p4(x, meta, ar, nr, st, L, es, ss, env, aq, fn, vi, rv, hm, ee, hlive, henv,
    SS.LiveVarsOk(es, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, 0n) && STM.stm.ScVals(ds, ss))({==}, hP4)
  +q5 = STM.stm.NamesOk(ks, fn)
  +hnmf = K.bool.and_l(q5, SE.ExprNamesOk(ks, Bk.Term.Var{vi}), hnm)
  +q6 = SG.tg5.Sg(fn, 1n+n, D) || Nat.is_le(ar, next_p)
  +hbl : {STM.stm.RtInB(RT, st, c) || STM.stm.StB(st, c) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Nat>, Some{rv}, Cg.Cg.env.get(env, vi), hm) : tg4.ERL(RT, st, _);
      (%ee : tg4.ERL(RT, st, Cg.Cg.env.get(_, vi)); hbl0))
  +hpre2 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, fn) == True{} : Bool} =
    K.bool.and_i(p1 && q2 && p3 && q4 && q5 && q6, STM.stm.ScRt(ss2, st, RT),
    K.bool.and_i(p1 && q2 && p3 && q4 && q5, q6,
      K.bool.and_i(p1 && q2 && p3 && q4, q5, K.bool.and_i(p1 && q2 && p3, q4, K.bool.and_i(p1 && q2, p3, K.bool.and_i(p1, q2, hp1, hscs2), hnp), hq4), hnmf),
      tg4.sg_app2(Cg.Cg.app_takes(fn), El.Quan.live(aq), SG.tg5.Ef(fn, 1n+n), SG.tg5.Sg1(fn, 1n+n, D), SG.tg5.Sg.leaf(n, D),
        Nat.is_le(ar, next_p), hta, hlive, hsgp)),
    K.bool.and_i(STM.stm.RtInB(RT, st, c) || STM.stm.StB(st, c), p7, hbl, hsr))
  +esc2 : {STM.stm.scs(ss2) == Con{Cg.Cg.Scrut.cell{rv}, scruts} : List<&2, Cg.Cg.Scrut>} =
    Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => Con{Cg.Cg.Scrut.cell{rv}, z}, STM.stm.scs(ss), scruts, esc)
  +hhd2 : {Bool.pick(Bool, False{}, STM.stm.BindOk(fn, ss2), STM.stm.HeadOk(fn, ss2)) || SG.tg5.Ef(fn, 1n+n) == True{} : Bool} =
    tg4.hd_app(Cg.Cg.app_takes(fn), El.Quan.live(aq), STM.stm.AllLive(ss), SG.tg5.Ef(fn, 1n+n), hta, hlive, hhd)
  hc(st, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, ee, esc2, eo, hpre2, hhd2,
    tg4.appv.w2(ds, aq, fn, vi, rv, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx), ht,
      hls => tg4.appv.p4c(x, meta, ar, nr, st, L, es, ss, env, aq, fn, vi, rv, hm, ee, hlive, henv, hls), hw), hro, tb, hfr,
    tg4.eroom_fn(L, aq, fn, Bk.Term.Var{vi}, bd, her))

def tg4.appv.sok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat, +rv: Nat,
  +hm: {Some{rv} == Cg.Cg.env.get(env, vi) : Maybe<&2, Nat>}, +hlive: {El.Quan.live(aq) == True{} : Bool}, +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool},
  +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, fn, s, mr, ul, False{})
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, s, mr, ul, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
    +ee => +esc => +eo => +hpre => +hhd => hw => hro => tb => hfr => her =>
    tg4.appv.run(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, aq, fn, vi, rv, hm, hlive, ht, s, mr, ul, hc, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, ee, esc, eo, hpre, hhd, hw,
      tg4.er_look(es, vi, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, hro), tb, hfr, her)

def tg4.appv.mok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat, +rv: Nat,
  +hm: {Some{rv} == Cg.Cg.env.get(env, vi) : Maybe<&2, Nat>}, +hlive: {El.Quan.live(aq) == True{} : Bool}, +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool},
  mm: Maybe<&2, Cg.Cg.Out>
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, fn, False{},
    mm) ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, False{},
    mm):
  match mm:
    case None{}:
      h => Unit{}
    case Some{Cg.Cg.Out{+s, +mr, +dp, +cf, +ue, +ul, +hnt}}:
      hc => tg4.appv.sok(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, aq, fn, vi, rv, hm, hlive, ht, s, mr, ul, hc)

def tg4.appv.get(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +hlive: {El.Quan.live(aq) == True{} : Bool}, +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool},
  m: Maybe<&2, Nat>
) -> {m == Cg.Cg.env.get(env, vi) : Maybe<&2, Nat>} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, False{},
    Cg.Cg.tbr.env_var(m, rv => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn})))):
  match m:
    case None{}:
      +hm => Unit{}
    case Some{+rv}:
      +hm => tg4.appv.mok(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, aq, fn, vi, rv, hm, hlive, ht, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn})))(
        tg4.ihfn(x, meta, extra, nregs, ctx, sbody, f, ih)(env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}))

def tg4.appv.live(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool},
  b: Bool
) -> {b == El.Quan.live(aq) : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, False{},
    Cg.Cg.tbr.bool(b, _ => Cg.Cg.tbr.env_var(Cg.Cg.env.get(env, vi), rv => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}))), _ => None{})):
  match b:
    case True{}:
      +hb => tg4.appv.get(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, aq, fn, vi, ih, Equal.sym(Bool, True{}, El.Quan.live(aq), hb), ht,
        Cg.Cg.env.get(env, vi))({==})
    case False{}:
      +hb => Unit{}

# the recursion branch (fn's tree on the var's cell): OPEN, see the report
def tg4.appv.rec(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +ht: {El.Term.takes(El.Term.head(fn)) == True{} : Bool}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, False{},
    Cg.Cg.tbr.bool(El.Quan.live(aq),
      _ => Cg.Cg.tbr.env_var(Cg.Cg.env.get(env, vi),
        rv => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}))),
      _ => None{})):
  tg4.appv.live(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, aq, fn, vi, ih, ht, El.Quan.live(aq))({==})

def tg4.appv.sel(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +kb: STM.STM.Kit<x, meta, extra, ctx>,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  b: Bool
) -> {b == Cg.Cg.app_takes(fn) : Bool} ->
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, False{},
    Cg.Cg.tbr.bool(b, _ => Cg.Cg.tbr.bool(El.Quan.live(aq),
      _ => Cg.Cg.tbr.env_var(Cg.Cg.env.get(env, vi),
        rv => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}))),
      _ => None{}), _ => Cg.Cg.tbr.bool(List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)), _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr})), _ => None{}))):
  match b:
    case True{}:
      +hb => tg4.appv.rec(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, vi, ih,
        Equal.trans(Bool, El.Term.takes(El.Term.head(fn)), Cg.Cg.app_takes(fn), True{},
          Equal.sym(Bool, Cg.Cg.app_takes(fn), El.Term.takes(El.Term.head(fn)), tg4.app_takes_eq(fn)),
          Equal.sym(Bool, True{}, Cg.Cg.app_takes(fn), hb)))
    case False{}:
      +hb => tg4.tail.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}},
        +e => tg4.walk_appv(aq, fn, vi,
          Equal.trans(Bool, El.Term.takes(El.Term.head(fn)), Cg.Cg.app_takes(fn), False{},
            Equal.sym(Bool, Cg.Cg.app_takes(fn), El.Term.takes(El.Term.head(fn)), tg4.app_takes_eq(fn)),
            Equal.sym(Bool, False{}, Cg.Cg.app_takes(fn), hb)), e),
        +n => (%hb : {(_ && El.Quan.live(aq)) && SG.tg5.Ef(fn, 1n+n) == False{} : Bool}; {==}),
        List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)))({==})

def tg4.appv.fx(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +f: Nat, +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +vi: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  fx: STM.STM.Fx<x, meta, extra, ctx, sbody>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}},
      Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}})):
  match fx:
    case STM.STM.Fx{+n, +T, +o, +hdef, +har4, +hnm, +kb}:
      tg4.appv.sel(x, meta, extra, nregs, ctx, sbody, n, T, o, hdef, kb, f, env, scruts, owned, next_p, nr, aq, fn, vi, ih, Cg.Cg.app_takes(fn))({==})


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
  tg4.appv.fx(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, aq, fn, vi, ih, fx)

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
  tg4.app.fx(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, aq, fn, arg, hnv, ih, fx)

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

