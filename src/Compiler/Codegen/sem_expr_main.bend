# compiler: main simulation theorem of Cg.expr (ETask.expr and ETask.args)
# =======================================================================
#
# sx.main: when Cg.expr(fuel, ctx, env, owned, nr, task) gives Some out, running
# out's statement from a state that satisfies sx.Pre gives ExprPost (expr tasks)
# or sx.ArgsPost (args tasks). By induction on fuel, case by case on the term.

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
import ../Machine/am/spec.bend as A
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_expr.bend as SE

# =============================================================================
# Section 1: Resources (premises that are functions, so they can be used once)
# =============================================================================

# one use of each lifted micro-op, and of the context invariant at the cells m0
def sx.Op(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx) -> Type:
  SE.IncSS(extra) & SE.DecSS(extra) & SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m0, ctx)

def sx.Kit(n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      sx.Op(x, meta, extra, m0, ctx) & sx.Kit(p, x, meta, extra, m0, ctx)

# a node of Cg.expr's recursion takes any number of ops, and has at most two children
def sx.Res(fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx) -> Type:
  match fuel:
    case 0n:
      Unit
    case 1n+f:
      (@+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)) &
      sx.Res(f, x, meta, extra, m0, ctx) & sx.Res(f, x, meta, extra, m0, ctx)

# =============================================================================
# Section 2: Pre- and postconditions
# =============================================================================

# all the roots a compiled body holds while it runs an expression
def sx.Roots(+st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>) -> List<&2, Hp.Rt>:
  List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))

# R.inc.spec takes at most 64 roots: each new register of the expression can add one
def sx.Room(+os: List<&2, SS.OwnItem>, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +nregs: Nat, +nr: Nat) -> Bool:
  Nat.is_le(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), ar), List.length(&2, Hp.Rt, rs_caller)), nregs),
    Nat.add(64n, nr))

# the facts (all Bool) shared by expression and argument tasks
def sx.Pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound
) -> Bool:
  SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) &&
    Nat.is_le(mr, nregs) &&
    I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) &&
    sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) &&
    SS.MemOk(x, st, st, L, bd)

# the target of an expression task: the term under the environment's terms
def sx.Tgt(+es: List<&2, SS.EnvItem>, +e: Bk.Term) -> Bk.Term:
  El.Term.subst(e, SS.EnvItems.terms(es), 0n)

# what an Out of an expression task promises
def sx.ExprOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +e: Bk.Term, +dst: Nat, o: Cg.Cg.Out
) -> Type:
  match o:
    case Cg.Cg.Out{+s, +mr, _, +cf, _, +ul, _}:
      @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+os:List<&2, SS.OwnItem> ->
      @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> ->
      @+bd:SS.Bound -> @+loop_in:Bool ->
      {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
      {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
      {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
        SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
        SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool} ->
      SS.TermBound(Hp.Cx.ds(x), sx.Tgt(es, e), bd) ->
      SS.Exec(x, bd, R.Funcs(extra), s, st,
        st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
          nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, e), bd, st2))

def sx.MOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +e: Bk.Term, +dst: Nat, m: Maybe<&2, Cg.Cg.Out>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{o}:
      sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst, o)

# arguments: a TermBound for each live argument (the call site gets them from its spine)
def sx.ArgsTB(+ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>, bd: SS.Bound) -> Type:
  match args:
    case Nil{}:
      Unit
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, _}, rest}:
      sx.ArgsTB(ds, env_ts, rest, bd)
    case Con{Cg.Cg.Arg{_, t}, rest}:
      SS.TermBound(ds, El.Term.subst(t, env_ts, 0n), bd) & sx.ArgsTB(ds, env_ts, rest, bd)

# arguments: some live argument gets stuck after the live ones before it reached values
def sx.ArgsStuck(+ds: List<&2, Bk.Def>, +env_ts: List<&2, Bk.Term>, args: List<&2, Cg.Cg.Arg>, bd: SS.Bound) -> Type:
  match args:
    case Nil{}:
      Empty
    case Con{Cg.Cg.Arg{Bk.Quan.Q0{}, _}, rest}:
      sx.ArgsStuck(ds, env_ts, rest, bd)
    case Con{Cg.Cg.Arg{_, t}, rest}:
      Or(SS.Eval.stuck(ds, El.Term.subst(t, env_ts, 0n)),
        &v:Bk.Term -> {El.Eval.vals(ds, v, False{}) == True{} : Bool} &
          SS.Steps0B(ds, El.Term.subst(t, env_ts, 0n), v, bd) & sx.ArgsStuck(ds, env_ts, rest, bd))

# SS.ArgsPost with the stuck case as sx.ArgsStuck (the call site, which knows the
# head, turns it into a stuck spine)
def sx.ArgsPost.of(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>,
  +bd: SS.Bound, +st2: Cr.Cir.State
) -> Type:
  match code_n:
    case 0n:
      &L2:List<&2, U32> -> &vargs:List<&2, El.Arg> ->
        {Nat.is_eq(List.length(&2, Nat, rs_out), List.length(&2, El.Arg, vargs)) &&
          SS.CgH(x, meta, nregs, st2, L2,
            List.append(&2, Hp.Rt, SS.ArgsRts(st2, rs_out, vargs), sx.Roots(st, os, p_args, rs_caller)),
            sp, fs, []) &&
          SS.FrameBelow(st, st2, nr, SS.Scratch(ar)) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        SS.ArgsSteps(Hp.Cx.ds(x), env_ts, args, vargs, bd)
    case 2n:
      &L2:List<&2, U32> ->
        {can_fail && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(self_k, p_args)}, rs_caller}, sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case 3n:
      &L2:List<&2, U32> ->
        {can_fail && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool} &
        sx.ArgsStuck(Hp.Cx.ds(x), env_ts, args, bd)
    case 4n:
      &L2:List<&2, U32> ->
        {can_fail && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
          SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) &&
          SS.MemOk(x, st, st2, L2, bd) == True{} : Bool}
    case _:
      Empty

def sx.ArgsPost(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +rs_out: List<&2, Nat>, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +env_ts: List<&2, Bk.Term>, +args: List<&2, Cg.Cg.Arg>,
  +bd: SS.Bound, +st2: Cr.Cir.State
) -> Type:
  {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool} &
  sx.ArgsPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, rs_out,
    can_fail, loop_in, st, os, p_args, rs_caller, sp, fs, env_ts, args, bd, st2)

# what an ArgsOut of an argument task promises
def sx.ArgsOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +args: List<&2, Cg.Cg.Arg>, ao: Cg.Cg.ArgsOut
) -> Type:
  match ao:
    case Cg.Cg.ArgsOut{+s, +rs, _, +mr, _, +cf, _}:
      @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+os:List<&2, SS.OwnItem> ->
      @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> ->
      @+bd:SS.Bound -> @+loop_in:Bool ->
      {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
      {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
      {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
        SE.ArgsNamesOk(Hp.Cx.ks(x), args) && SE.ArgsLiveVarsOk(es, args) == True{} : Bool} ->
      sx.ArgsTB(Hp.Cx.ds(x), SS.EnvItems.terms(es), args, bd) ->
      SS.Exec(x, bd, R.Funcs(extra), s, st,
        st2 => sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, rs, cf, loop_in,
          st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), args, bd, st2))

def sx.MArgsOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +args: List<&2, Cg.Cg.Arg>, m: Maybe<&2, Cg.Cg.ArgsOut>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{ao}:
      sx.ArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, args, ao)

# the promise of Cg.expr's result for a task
def sx.ResOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  task: Cg.Cg.ETask, r: Cg.Cg.ERes
) -> Type:
  match task:
    case Cg.Cg.ETask.expr{+tail, +e, +dst}:
      sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst, Cg.Cg.eres.out(r))
    case Cg.Cg.ETask.args{+args}:
      sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, args, Cg.Cg.eres.args(r))

# =============================================================================
# Section 3: Retargeting posts along Eval steps
# =============================================================================

def sx.nt.retarget(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat,
  +dst: Nat, +can_fail: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +t1: Bk.Term, +t2: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  hs: SS.Steps0B(Hp.Cx.ds(x), t1, t2, bd), tb: SS.TermBound(Hp.Cx.ds(x), t1, bd),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
       st, os, p_args, rs_caller, sp, fs, t2, bd, st2)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
       st, os, p_args, rs_caller, sp, fs, t1, bd, st2):
  match code_n h:
    case 0n h0:
      (+L2, p1) = h0
      (+v, p2) = p1
      (+hb, hst) = p2
      (L2, (v, (hb, SE.se.steps0.trans(Hp.Cx.ds(x), t1, t2, v, bd, hs, hst, tb))))
    case 1n he:
      he
    case 2n h2:
      h2
    case 3n h3:
      (+L2, p1) = h3
      (+hb, hstk) = p1
      (L2, (hb, SE.se.eval_stuck.of_steps0(Hp.Cx.ds(x), t1, t2, SE.se.steps0.to_steps(Hp.Cx.ds(x), t1, t2, bd, hs), hstk)))
    case 4n h4:
      h4
    case 5n+_ he:
      he

def sx.tp.retarget(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +t1: Bk.Term, +t2: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  hs: SS.Steps0B(Hp.Cx.ds(x), t1, t2, bd), tb: SS.TermBound(Hp.Cx.ds(x), t1, bd),
  h: SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
       st, p_args, rs_caller, sp, fs, t2, bd, st2)
) -> SS.TailPost.of(code_n, x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
       st, p_args, rs_caller, sp, fs, t1, bd, st2):
  match code_n h:
    case 0n h0:
      (+L2, p1) = h0
      (+pa2, p2) = p1
      (+hb, hor) = p2
      (L2, (pa2, (hb, SE.se.spine.combine_live(Hp.Cx.ds(x), t1, t2, SS.CallTerm(self_k, pa2), bd, hs, tb, hor))))
    case 1n h1:
      (+L2, p1) = h1
      (+v, p2) = p1
      (+hb, hst) = p2
      (L2, (v, (hb, SE.se.steps0.trans(Hp.Cx.ds(x), t1, t2, v, bd, hs, hst, tb))))
    case 2n h2:
      (+L2, p1) = h2
      (+u, p2) = p1
      (+hb, hor) = p2
      match hor:
        case Inl{hl}:
          (L2, (u, (hb, Inl{SE.se.spine.combine_live(Hp.Cx.ds(x), t1, t2, u, bd, hs, tb, hl)})))
        case Inr{hr}:
          (L2, (u, (hb, Inr{hr})))
    case 3n h3:
      (+L2, p1) = h3
      (+hb, hstk) = p1
      (L2, (hb, SE.se.eval_stuck.of_steps0(Hp.Cx.ds(x), t1, t2, SE.se.steps0.to_steps(Hp.Cx.ds(x), t1, t2, bd, hs), hstk)))
    case 4n h4:
      h4
    case 5n+_ he:
      he

def sx.post.retarget(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +can_fail: Bool, +uses_loop: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +t1: Bk.Term, +t2: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  hs: SS.Steps0B(Hp.Cx.ds(x), t1, t2, bd), tb: SS.TermBound(Hp.Cx.ds(x), t1, bd),
  h: SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, can_fail, uses_loop, loop_in,
       st, os, p_args, rs_caller, sp, fs, t2, bd, st2)
) -> SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, can_fail, uses_loop, loop_in,
       st, os, p_args, rs_caller, sp, fs, t1, bd, st2):
  match tail:
    case False{}:
      (+hfa, hp) = h
      (hfa, sx.nt.retarget(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, can_fail, loop_in,
        st, os, p_args, rs_caller, sp, fs, t1, t2, bd, st2, hs, tb, hp))
    case True{}:
      (+hfa, hp) = h
      (hfa, sx.tp.retarget(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, uses_loop, loop_in,
        st, p_args, rs_caller, sp, fs, t1, t2, bd, st2, hs, tb, hp))

# =============================================================================
# Section 4: Small helpers
# =============================================================================

def sx.tb.dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: SS.Bound, tb: SS.TermBound(ds, t, bd)) ->
  SS.TermBound(ds, t, bd) & SS.TermBound(ds, t, bd):
  SE.se.termbound.with_dup(ds, t, bd, tb, SS.TermBound(ds, t, bd) & SS.TermBound(ds, t, bd), a => b => (a, b))

def sx.TB4(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: SS.Bound) -> Type:
  SS.TermBound(ds, t, bd) & SS.TermBound(ds, t, bd) & SS.TermBound(ds, t, bd) & SS.TermBound(ds, t, bd)

def sx.tb.dup4(+ds: List<&2, Bk.Def>, +t: Bk.Term, +bd: SS.Bound, tb: SS.TermBound(ds, t, bd)) -> sx.TB4(ds, t, bd):
  SE.se.termbound.with_dup(ds, t, bd, tb, sx.TB4(ds, t, bd), a => b =>
    SE.se.termbound.with_dup(ds, t, bd, a, sx.TB4(ds, t, bd), a1 => a2 =>
      SE.se.termbound.with_dup(ds, t, bd, b, sx.TB4(ds, t, bd), b1 => b2 => (a1, (a2, (b1, b2))))))

def sx.s0.dup(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, bd: SS.Bound, hs: SS.Steps0B(ds, t, u, bd)) ->
  SS.Steps0B(ds, t, u, bd) & SS.Steps0B(ds, t, u, bd):
  SE.se.steps0.with_dup(ds, t, u, bd, hs, SS.Steps0B(ds, t, u, bd) & SS.Steps0B(ds, t, u, bd), a => b => (a, b))

def sx.lvo.ann(es: List<&2, SS.EnvItem>, +a: Bk.Term, +T: Bk.Term, +d: Nat) ->
  {SS.LiveVarsOk(es, Bk.Term.Ann{a, T}, d) == SS.LiveVarsOk(es, a, d) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, +rest}:
      %Equal.sym(Bool, SS.LiveVarsOk(rest, Bk.Term.Ann{a, T}, 1n+d), SS.LiveVarsOk(rest, a, 1n+d), sx.lvo.ann(rest, a, T, 1n+d)) :
        {(live || Bool.not(Cg.Cg.free_in(a, d))) && _ == (live || Bool.not(Cg.Cg.free_in(a, d))) && SS.LiveVarsOk(rest, a, 1n+d) : Bool}
      {==}

# the induction hypothesis: Cg.expr at fuel f keeps its promise on any task
def sx.Rec(
  +f: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx
) -> Type:
  @+env2:List<&2, Nat> -> @+owned2:List<&2, Nat> -> @+nr2:Nat -> @+task:Cg.Cg.ETask ->
  sx.ResOk(x, meta, extra, nregs, m0, ctx, env2, owned2, nr2, task, Cg.Cg.expr(f, ctx, env2, owned2, nr2, task))

# =============================================================================
# Section 8: The cases of Cg.expr
# =============================================================================

def sx.case.args_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat
) -> sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Nil{}, Some{Cg.Cg.ArgsOut{Mc.M.nop(), Nil{}, nr, nr, 0, False{}, False{}}}):
  ?TODO

def sx.case.args_q0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +f: Nat, rec1: sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{Bk.Quan.Q0{}, t}, rest},
       Cg.Cg.ebr.args_one(Cg.Cg.expr.q0_arg(t, Cg.Cg.ctx.arity(ctx), env, owned, nr, 1n+nr),
         o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1,
           Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))))):
  ?TODO

def sx.case.args_live(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool},
  +t: Bk.Term, +rest: List<&2, Cg.Cg.Arg>, +f: Nat, rec1: sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Con{Cg.Cg.Arg{q, t}, rest},
       Cg.Cg.ebr.args_one(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})),
         o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1,
           Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))))):
  ?TODO

def sx.case.var(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +i: Nat, +dst: Nat, kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Var{i}, dst,
       Cg.Cg.expr.var(Cg.Cg.env.get(env, i), tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr)):
  ?TODO

def sx.case.lab(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +lk: List<&2, Word(8n)>, +dst: Nat, kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Lab{lk}, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
         Cg.Cg.Out{Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16),
           Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))),
           Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)), Mc.M.c(0))),
           Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})):
  ?TODO

def sx.case.ref(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +rk: List<&2, Word(8n)>, +dst: Nat, kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ref{rk}, dst,
       Cg.Cg.expr.ref.const(U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2),
         U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1), Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk),
         tail, ctx, owned, rk, dst, nr)):
  ?TODO

def sx.case.rfl(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +dst: Nat, kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Rfl{}, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
         Cg.Cg.Out{Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)),
           Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})):
  ?TODO

def sx.ann.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +a: Bk.Term, +T: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  tbs: sx.TB4(Hp.Cx.ds(x), sx.Tgt(es, Bk.Term.Ann{a, T}), bd),
  ih: SS.TermBound(Hp.Cx.ds(x), sx.Tgt(es, a), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), s, st,
      st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
        nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, a), bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra), s, st,
      st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
        nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, Bk.Term.Ann{a, T}), bd, st2)):
  (tb1, p1) = tbs
  (tb2, p2) = p1
  (tb3, tb4) = p2
  +ds = Hp.Cx.ds(x)
  +t1 = sx.Tgt(es, Bk.Term.Ann{a, T})
  +t2 = sx.Tgt(es, a)
  SE.se.exec.wk(x, bd, R.Funcs(extra), s, st,
    st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
      nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, t2, bd, st2),
    st2 => SE.ExprPost(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
      nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, t1, bd, st2),
    +st2 => hq => sx.post.retarget(tail, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
      nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, t1, t2, bd, st2,
      SE.se.steps0.of_1(ds, t1, t2, bd, SE.se.steps1.of_step(ds, t1, t2, bd, {==}, tb1)), tb2, hq),
    ih(SE.se.termbound.step0(ds, t1, t2, bd, tb3,
      SE.se.steps0.of_1(ds, t1, t2, bd, SE.se.steps1.of_step(ds, t1, t2, bd, {==}, tb4)))))

def sx.ann.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +a: Bk.Term, +T: Bk.Term, +dst: Nat, o: Cg.Cg.Out,
  ih: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, dst, o)
) -> sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ann{a, T}, dst, o):
  match o:
    case Cg.Cg.Out{+s, +mr, +dp, +cf, +ue, +ul, +hn}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb =>
        +hpre2 : {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
          SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
          SE.ExprNamesOk(Hp.Cx.ks(x), a) && SS.LiveVarsOk(es, a, 0n) == True{} : Bool} =
          %sx.lvo.ann(es, a, T, 0n) : {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
            SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
            SE.ExprNamesOk(Hp.Cx.ks(x), a) && _ == True{} : Bool}
          hpre
        sx.ann.fin(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, T, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          sx.tb.dup4(Hp.Cx.ds(x), sx.Tgt(es, Bk.Term.Ann{a, T}), bd, tb),
          ih(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre2))

def sx.case.ann(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +a: Bk.Term, +T: Bk.Term, +dst: Nat, m: Maybe<&2, Cg.Cg.Out>,
  ih: sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, dst, m)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ann{a, T}, dst, m):
  match m:
    case None{}:
      Unit{}
    case Some{o}:
      sx.ann.go(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, T, dst, o, ih)

def sx.case.let(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +dst: Nat, +f: Nat, rec1: sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Let{q, v, body}, dst,
       Cg.Cg.ebr.live(El.Quan.live(q), _ =>
         Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), ov =>
           Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})), ob =>
             Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob))))):
  ?TODO

def sx.case.tup(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.ebr.maybe(Cr.Cir.Cell, Mc.Img.fold(Bk.Term.Tup{q, a, b}),
        cell => Cg.Cg.expr_fold(tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr, cell),
        _ => Cg.Cg.ebr.maybe(U32, Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}),
          sc => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
            Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
          _ => Cg.Cg.ebr.maybe(Cg.Cg.ConParts, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}),
            cp => Cg.Cg.tbr.con_parts(cp, ch => ct =>
              Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
                  Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))),
            _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}),
              sn =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                  Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)),
              _ => Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))))):
  ?TODO

def sx.case.app(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +aq: Bk.Quan, +af: Bk.Term, +ax: Bk.Term, +dst: Nat, +f: Nat, rec1: sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.App{aq, af, ax}, dst,
       Cg.Cg.ebr.spine(Cg.Cg.spine(Bk.Term.App{aq, af, ax}), tail,
        hk => +args =>
          Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})),
            ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)),
        head => +args =>
          Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh =>
            Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
              Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa))))):
  ?TODO

# =============================================================================
# Section 9: The main theorem
# =============================================================================

def sx.main(
  fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, task: Cg.Cg.ETask,
  hres: sx.Res(fuel, x, meta, extra, m0, ctx)
) -> sx.ResOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, task, Cg.Cg.expr(fuel, ctx, env, owned, nr, task)):
  match fuel task:
    case 0n Cg.Cg.ETask.expr{_, _, _}:
      Unit{}
    case 0n Cg.Cg.ETask.args{_}:
      Unit{}
    case 1n++f Cg.Cg.ETask.args{Nil{}}:
      sx.case.args_nil(x, meta, extra, nregs, m0, ctx, env, owned, nr)
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}}:
      (kit, p1) = hres
      (r1, r2) = p1
      sx.case.args_q0(x, meta, extra, nregs, m0, ctx, env, owned, nr, t, rest, f,
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}}:
      (kit, p1) = hres
      (r1, r2) = p1
      sx.case.args_live(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Quan.Q1{}, {==}, t, rest, f,
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}}:
      (kit, p1) = hres
      (r1, r2) = p1
      sx.case.args_live(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Quan.Q2{}, {==}, t, rest, f,
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Var{+i}, +dst}:
      (kit, _) = hres
      sx.case.var(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, i, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Lab{+lk}, +dst}:
      (kit, _) = hres
      sx.case.lab(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, lk, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Ref{+rk}, +dst}:
      (kit, _) = hres
      sx.case.ref(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, rk, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Rfl{}, +dst}:
      (kit, _) = hres
      sx.case.rfl(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, dst, kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Ann{+a, T}, +dst}:
      (_, p1) = hres
      (r1, _) = p1
      sx.case.ann(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, T, dst, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.expr{tail, a, dst})),
        sx.main(f, x, meta, extra, nregs, m0, ctx, env, owned, nr, Cg.Cg.ETask.expr{tail, a, dst}, r1))
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Let{+q, +v, +body}, +dst}:
      (kit, p1) = hres
      (r1, r2) = p1
      sx.case.let(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, v, body, dst, f,
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Tup{+q, +a, +b}, +dst}:
      (kit, p1) = hres
      (r1, r2) = p1
      sx.case.tup(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f,
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.App{+aq, +af, +ax}, +dst}:
      (kit, p1) = hres
      (r1, r2) = p1
      sx.case.app(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, aq, af, ax, dst, f,
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r1),
        +e2 => +o2 => +n2 => +tk => sx.main(f, x, meta, extra, nregs, m0, ctx, e2, o2, n2, tk, r2), kit)
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Typ{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Min{_, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.All{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Lam{_, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Sig{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Prj{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Enu{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Mat{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Efq{}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Eql{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Rwt{_, _, _}, _}:
      Unit{}
