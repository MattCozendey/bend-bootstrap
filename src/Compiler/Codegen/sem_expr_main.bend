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
import ./sem_vm.bend as VM
import ./sem_expr_mr.bend as MR
import ./sem_mem_room.bend as MRM
import ./sem_post_mono.bend as PM
import ./sem_expr_room.bend as XR
import ./sem_unit_root.bend as UR
import ./sem_bit_root.bend as SBR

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

# the facts the VM bridge of the micro-ops asks: the meta of prims, and the image's Ref cells
def sx.VmF(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State) -> Bool:
  VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st))

def sx.vm.mp(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +h: {sx.VmF(x, meta, st) == True{} : Bool}) -> VM.MetaPrimOk(x, meta):
  K.bool.and_l(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(st)),
    K.bool.and_l(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)), Hp.ImgOK.cg(x, Lg.St.cells(st)), h))

def sx.vm.rm(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +h: {sx.VmF(x, meta, st) == True{} : Bool}) -> VM.RefMetaOk(x, meta, Lg.St.cells(st)):
  K.bool.and_r(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(st)),
    K.bool.and_l(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)), Hp.ImgOK.cg(x, Lg.St.cells(st)), h))

def sx.vm.ic(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +h: {sx.VmF(x, meta, st) == True{} : Bool}) -> {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_r(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)), Hp.ImgOK.cg(x, Lg.St.cells(st)), h)

# the facts hold on after a statement that keeps the image
def sx.vm.frame(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +h: {sx.VmF(x, meta, st) == True{} : Bool}) -> {sx.VmF(x, meta, st1) == True{} : Bool}:
  +rm1 = SE.se.g.rm(x, meta, st, st1, sx.vm.rm(x, meta, st, h), hfa)
  K.bool.and_i(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st1)), Hp.ImgOK.cg(x, Lg.St.cells(st1)),
    K.bool.and_i(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, Lg.St.cells(st1)), sx.vm.mp(x, meta, st, h), rm1),
    SE.se.g.ic(x, meta, st, st1, sx.vm.rm(x, meta, st, h), sx.vm.ic(x, meta, st, h), hfa))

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
    SS.MemOk(x, st, st, L, bd) && sx.VmF(x, meta, st)

# Pre under BdShrink(bd, k), for a child c with its ERoom there
def sx.pre.shrink(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +k: Nat, +c: Bk.Term,
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool},
  her: SS.ERoom(L, c, SS.BdShrink(bd, k))
) -> {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, k)) == True{} : Bool}:
  +a = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) &&
    Nat.is_le(mr, nregs) &&
    I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) &&
    sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr)
  +v = sx.VmF(x, meta, st)
  +h1 = K.bool.and_l(a && SS.MemOk(x, st, st, L, bd), v, hpre)
  +hv = K.bool.and_r(a && SS.MemOk(x, st, st, L, bd), v, hpre)
  +ha = K.bool.and_l(a, SS.MemOk(x, st, st, L, bd), h1)
  +hm = K.bool.and_r(a, SS.MemOk(x, st, st, L, bd), h1)
  K.bool.and_i(a && SS.MemOk(x, st, st, L, SS.BdShrink(bd, k)), v,
    K.bool.and_i(a, SS.MemOk(x, st, st, L, SS.BdShrink(bd, k)), ha, XR.xr.mem.shrink(x, st, L, c, bd, k, hm, her)), hv)

# the target of an expression task: the term under the environment's terms
def sx.Tgt(+es: List<&2, SS.EnvItem>, +e: Bk.Term) -> Bk.Term:
  El.Term.subst(e, SS.EnvItems.terms(es), 0n)

# each env item is held by a root (seop/envr's se.EnvRooted; x, meta are for its next version)
def sx.ER(es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie) -> Type:
  SE.se.EnvRooted(es, st, rs, x, meta)

# the frame room that a call in tail position needs (nothing in other positions)
def sx.FR(tail: Bool, +x: Hp.Cx, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound) -> Type:
  match tail:
    case True{}:
      SS.FRoom(x, rs_caller, fs, bd)
    case False{}:
      Unit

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
      @+bd:SS.Bound -> @+loop_in:Bool -> sx.FR(tail, x, rs_caller, fs, bd) ->
      {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
      {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
      {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
        SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
        SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool} ->
      SS.TermBound(Hp.Cx.ds(x), sx.Tgt(es, e), bd) ->
      SS.ERoom(L, e, bd) ->
      sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta) ->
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

# the arguments as one term, for their ERoom: a Tup for each argument but the last, so
# that a call's spine keeps room for the call after its arguments
def sx.args.tm1(rest: List<&2, Cg.Cg.Arg>, t: Bk.Term) -> Bk.Term:
  match rest:
    case Nil{}:
      t
    case Con{Cg.Cg.Arg{_, t2}, r}:
      Bk.Term.Tup{Bk.Quan.Q1{}, t, sx.args.tm1(r, t2)}

def sx.args.tm(args: List<&2, Cg.Cg.Arg>) -> Bk.Term:
  match args:
    case Nil{}:
      Bk.Term.Rfl{}
    case Con{Cg.Cg.Arg{_, t}, rest}:
      sx.args.tm1(rest, t)

# the room that the arguments before the rest leave to it
def sx.args.kr(rest: List<&2, Cg.Cg.Arg>) -> Nat:
  match rest:
    case Nil{}:
      0n
    case Con{Cg.Cg.Arg{_, t}, r}:
      Nat.mul(4n, Pg.Term.size(sx.args.tm1(r, t)))

# the ERoom of an argument task (no arguments need no room)
def sx.args.room(+L: List<&2, U32>, args: List<&2, Cg.Cg.Arg>, bd: SS.Bound) -> Type:
  match args:
    case Nil{}:
      Unit
    case Con{Cg.Cg.Arg{_, t}, rest}:
      SS.ERoom(L, sx.args.tm1(rest, t), bd)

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
        (SS.ArgsSteps(Hp.Cx.ds(x), env_ts, args, vargs, bd) &
          {SS.Kept(st, st2, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool})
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
      sx.args.room(L, args, bd) ->
      sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta) ->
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

def sx.sk(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, bd: SS.Bound, +st: Cr.Cir.State, +st2: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  hs: SS.Steps0B(ds, t, v, bd), +hk: {SS.Kept(st, st2, rs) == True{} : Bool}) ->
  SS.Steps0B(ds, t, v, bd) & {SS.Kept(st, st2, rs) == True{} : Bool}:
  (hs, hk)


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
      (+hb, p3) = p2
      (hst, hk) = p3
      (L2, (v, (hb, sx.sk(Hp.Cx.ds(x), t1, v, bd, st, st2, sx.Roots(st, os, p_args, rs_caller), SE.se.steps0.trans(Hp.Cx.ds(x), t1, t2, v, bd, hs, hst, tb), hk))))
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

# =============================================================================
# Section 5: Projections of the precondition
# =============================================================================

def sx.pe.pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +dst: Nat, +e: Bk.Term,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool}
) -> {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}:
  K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), e), K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e), SS.LiveVarsOk(es, e, 0n), h)))

def sx.pe.dst(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +dst: Nat, +e: Bk.Term,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool}
) -> {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool}:
  K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), e), K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e), SS.LiveVarsOk(es, e, 0n), h)))

def sx.pe.names(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +dst: Nat, +e: Bk.Term,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool}
) -> {SE.ExprNamesOk(Hp.Cx.ks(x), e) == True{} : Bool}:
  K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), e), K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e), SS.LiveVarsOk(es, e, 0n), h))

def sx.pe.lvo(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +dst: Nat, +e: Bk.Term,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool}
) -> {SS.LiveVarsOk(es, e, 0n) == True{} : Bool}:
  K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), e), SS.LiveVarsOk(es, e, 0n), h)

def sx.pa.pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +args: List<&2, Cg.Cg.Arg>,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), args) && SE.ArgsLiveVarsOk(es, args) == True{} : Bool}
) -> {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}:
  K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.ArgsNamesOk(Hp.Cx.ks(x), args), K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), args), SE.ArgsLiveVarsOk(es, args), h))

def sx.pa.names(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +args: List<&2, Cg.Cg.Arg>,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), args) && SE.ArgsLiveVarsOk(es, args) == True{} : Bool}
) -> {SE.ArgsNamesOk(Hp.Cx.ks(x), args) == True{} : Bool}:
  K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.ArgsNamesOk(Hp.Cx.ks(x), args), K.bool.and_l(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), args), SE.ArgsLiveVarsOk(es, args), h))

def sx.pa.lvo(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +args: List<&2, Cg.Cg.Arg>,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), args) && SE.ArgsLiveVarsOk(es, args) == True{} : Bool}
) -> {SE.ArgsLiveVarsOk(es, args) == True{} : Bool}:
  K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.ArgsNamesOk(Hp.Cx.ks(x), args), SE.ArgsLiveVarsOk(es, args), h)

def sx.pp.ep(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}:
  K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mr, nregs), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), h))))))

def sx.pp.mr(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {Nat.is_le(mr, nregs) == True{} : Bool}:
  K.bool.and_r(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mr, nregs), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), h))))))

def sx.pp.agree(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_r(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), h)))))

def sx.pp.im(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  K.bool.and_r(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), h))))

def sx.pp.room(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool}:
  K.bool.and_r(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), h)))

def sx.pp.mem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {SS.MemOk(x, st, st, L, bd) == True{} : Bool}:
  K.bool.and_r(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr), SS.MemOk(x, st, st, L, bd), K.bool.and_l(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), h))

def sx.pp.vm(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {sx.VmF(x, meta, st) == True{} : Bool}:
  K.bool.and_r(SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mr, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), h)

def sx.ep.first(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_le(nr, nregs), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))))))

def sx.ep.nrle(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {Nat.is_le(nr, nregs) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_le(nr, nregs), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))))))

def sx.ep.st0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h)))))))

def sx.ep.loop(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))))

def sx.ep.lref(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {SS.LoopRefOk(loop_in, ctx) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h)))))

def sx.ep.params(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))

def sx.ep.owned(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h)))

def sx.ep.env(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {SS.EnvOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, es) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))

def sx.ep.cgh(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h)


# =============================================================================
# Section 6: Kits, lengths, the root bound, the leaf lemma
# =============================================================================

def sx.kit.one(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  k: sx.Kit(1n, x, meta, extra, m0, ctx)) -> sx.Op(x, meta, extra, m0, ctx):
  (o, _) = k
  o

def sx.op.inc(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: sx.Op(x, meta, extra, m0, ctx)) -> SE.IncSS(extra):
  (i, _) = o
  i

def sx.kit.cons(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +p: Nat, +b: Nat, o: sx.Op(x, meta, extra, m0, ctx),
  pr: sx.Kit(p, x, meta, extra, m0, ctx) & sx.Kit(b, x, meta, extra, m0, ctx)
) -> sx.Kit(1n+p, x, meta, extra, m0, ctx) & sx.Kit(b, x, meta, extra, m0, ctx):
  (ka, kb) = pr
  ((o, ka), kb)

def sx.kit.split(a: Nat, +b: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  k: sx.Kit(Nat.add(a, b), x, meta, extra, m0, ctx)
) -> sx.Kit(a, x, meta, extra, m0, ctx) & sx.Kit(b, x, meta, extra, m0, ctx):
  match a:
    case 0n:
      (Unit{}, k)
    case 1n++p:
      (o, k2) = k
      sx.kit.cons(x, meta, extra, m0, ctx, p, b, o, sx.kit.split(p, b, x, meta, extra, m0, ctx, k2))

def sx.kit.decs.cons(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +p: Nat, o: sx.Op(x, meta, extra, m0, ctx), d: SE.DecSSs(p, extra)) -> SE.DecSSs(1n+p, extra):
  (_, r) = o
  (dc, _) = r
  (dc, d)

def sx.kit.decs(n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  k: sx.Kit(n, x, meta, extra, m0, ctx)) -> SE.DecSSs(n, extra):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (o, k2) = k
      sx.kit.decs.cons(x, meta, extra, m0, ctx, p, o, sx.kit.decs(p, x, meta, extra, m0, ctx, k2))

def sx.nat.le_add_cancel_l(d: Nat, +a: Nat, +c: Nat, +h: {Nat.is_le(Nat.add(d, a), Nat.add(d, c)) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match d:
    case 0n:
      h
    case 1n++p:
      sx.nat.le_add_cancel_l(p, a, c, h)

# a + b <= c + d and d <= b give a <= c
def sx.nat.le_cancel(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
  +h1: {Nat.is_le(Nat.add(a, b), Nat.add(c, d)) == True{} : Bool},
  +h2: {Nat.is_le(d, b) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  +h4 : {Nat.is_le(Nat.add(a, d), Nat.add(c, d)) == True{} : Bool} =
    SE.se.nat_le_trans(Nat.add(a, d), Nat.add(a, b), Nat.add(c, d),
      SE.se.nat_le_add_both(a, a, d, b, SE.se.nat_le_refl(a), h2), h1)
  +h5 : {Nat.is_le(Nat.add(d, a), Nat.add(c, d)) == True{} : Bool} =
    %SE.se.nat_add_comm(a, d) : {Nat.is_le(_, Nat.add(c, d)) == True{} : Bool}
    h4
  +h6 : {Nat.is_le(Nat.add(d, a), Nat.add(d, c)) == True{} : Bool} =
    %SE.se.nat_add_comm(c, d) : {Nat.is_le(Nat.add(d, a), _) == True{} : Bool}
    h5
  sx.nat.le_add_cancel_l(d, a, c, h6)

def sx.len_app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, v => 1n+v,
        List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)),
        sx.len_app(A, rest, ys))

def sx.len_rts(+st: Cr.Cir.State, os: List<&2, SS.OwnItem>) ->
  {List.length(&2, Hp.Rt, SS.OwnItems.rts(st, os)) == List.length(&2, SS.OwnItem, os) : Nat}:
  match os:
    case Nil{}:
      {==}
    case Con{SS.OwnItem{_, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v,
        List.length(&2, Hp.Rt, SS.OwnItems.rts(st, rest)), List.length(&2, SS.OwnItem, rest), sx.len_rts(st, rest))

def sx.len_prts(+st: Cr.Cir.State, args: List<&2, El.Arg>, +i: Nat) ->
  {List.length(&2, Hp.Rt, SS.ParamRts.go(st, args, i)) == List.length(&2, El.Arg, args) : Nat}:
  match args:
    case Nil{}:
      {==}
    case Con{El.Arg{_, _}, rest}:
      Equal.cong(Nat, Nat, v => 1n+v,
        List.length(&2, Hp.Rt, SS.ParamRts.go(st, rest, 1n+i)), List.length(&2, El.Arg, rest), sx.len_prts(st, rest, 1n+i))

# the roots of a running expression are at most 64 (what R.inc.spec takes)
def sx.roots64(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {Nat.is_le(List.length(&2, Hp.Rt, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))), 64n) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +lo = List.length(&2, SS.OwnItem, os)
  +lp = List.length(&2, El.Arg, p_args)
  +lr = List.length(&2, Hp.Rt, rs_caller)
  +R1 = SS.OwnItems.rts(st, os)
  +R2 = SS.ParamRts.go(st, p_args, 0n)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)
  +hpar = K.nat.is_eq_ok(lp, ar,
    K.bool.and_l(Nat.is_eq(lp, ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
      sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)))
  +h1 : {Nat.is_le(Nat.add(Nat.add(lo, ar), lr), 64n) == True{} : Bool} =
    sx.nat.le_cancel(Nat.add(Nat.add(lo, ar), lr), nregs, 64n, nr,
      sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h),
      sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +h2 : {Nat.is_le(Nat.add(lo, Nat.add(ar, lr)), 64n) == True{} : Bool} =
    %SE.se.nat_add_assoc(lo, ar, lr) : {Nat.is_le(_, 64n) == True{} : Bool}
    h1
  +h3 : {Nat.is_le(Nat.add(lo, Nat.add(lp, lr)), 64n) == True{} : Bool} =
    %Equal.sym(Nat, lp, ar, hpar) : {Nat.is_le(Nat.add(lo, Nat.add(_, lr)), 64n) == True{} : Bool}
    h2
  +h4 : {Nat.is_le(Nat.add(List.length(&2, Hp.Rt, R1), Nat.add(lp, lr)), 64n) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Hp.Rt, R1), lo, sx.len_rts(st, os)) : {Nat.is_le(Nat.add(_, Nat.add(lp, lr)), 64n) == True{} : Bool}
    h3
  +h5 : {Nat.is_le(Nat.add(List.length(&2, Hp.Rt, R1), Nat.add(List.length(&2, Hp.Rt, R2), lr)), 64n) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Hp.Rt, R2), lp, sx.len_prts(st, p_args, 0n)) : {Nat.is_le(Nat.add(List.length(&2, Hp.Rt, R1), Nat.add(_, lr)), 64n) == True{} : Bool}
    h4
  +h6 : {Nat.is_le(Nat.add(List.length(&2, Hp.Rt, R1), List.length(&2, Hp.Rt, List.append(&2, Hp.Rt, R2, rs_caller))), 64n) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, Hp.Rt, List.append(&2, Hp.Rt, R2, rs_caller)), Nat.add(List.length(&2, Hp.Rt, R2), lr), sx.len_app(Hp.Rt, R2, rs_caller)) : {Nat.is_le(Nat.add(List.length(&2, Hp.Rt, R1), _), 64n) == True{} : Bool}
    h5
  %Equal.sym(Nat, List.length(&2, Hp.Rt, List.append(&2, Hp.Rt, R1, List.append(&2, Hp.Rt, R2, rs_caller))),
      Nat.add(List.length(&2, Hp.Rt, R1), List.length(&2, Hp.Rt, List.append(&2, Hp.Rt, R2, rs_caller))),
      sx.len_app(Hp.Rt, R1, List.append(&2, Hp.Rt, R2, rs_caller))) : {Nat.is_le(_, 64n) == True{} : Bool}
  h6

# DstFresh, part by part
def sx.df.ne(+ar: Nat, +nr: Nat, +dst: Nat, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +h: {SE.DstFresh(ar, nr, dst, es, os) == True{} : Bool}) -> {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool}:
  +A = Nat.is_le(Cg.Cg.r.first(ar), dst)
  +B = Nat.is_lt(dst, nr)
  +C = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
  +D = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
  K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, h)))

def sx.df.lt(+ar: Nat, +nr: Nat, +dst: Nat, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +h: {SE.DstFresh(ar, nr, dst, es, os) == True{} : Bool}) -> {Nat.is_lt(dst, nr) == True{} : Bool}:
  +A = Nat.is_le(Cg.Cg.r.first(ar), dst)
  +B = Nat.is_lt(dst, nr)
  +C = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
  +D = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
  K.bool.and_r(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, h)))

def sx.df.os(+ar: Nat, +nr: Nat, +dst: Nat, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +h: {SE.DstFresh(ar, nr, dst, es, os) == True{} : Bool}) -> {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool}:
  +A = Nat.is_le(Cg.Cg.r.first(ar), dst)
  +B = Nat.is_lt(dst, nr)
  +C = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
  +D = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
  K.bool.not_t(K.Has(SS.OwnItems.regs(os), dst), K.bool.and_r(A && B, C, K.bool.and_l(A && B && C, D, h)))

def sx.df.es(+ar: Nat, +nr: Nat, +dst: Nat, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +h: {SE.DstFresh(ar, nr, dst, es, os) == True{} : Bool}) -> {K.Has(SS.EnvItems.regs(es), dst) == False{} : Bool}:
  +A = Nat.is_le(Cg.Cg.r.first(ar), dst)
  +B = Nat.is_lt(dst, nr)
  +C = Bool.not(K.Has(SS.OwnItems.regs(os), dst))
  +D = Bool.not(K.Has(SS.EnvItems.regs(es), dst))
  K.bool.not_t(K.Has(SS.EnvItems.regs(es), dst), K.bool.and_r(A && B && C, D, h))

# a non-tail promise of a leaf's statement (one op given)
def sx.NtOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+os:List<&2, SS.OwnItem> ->
  @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> ->
  @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool} ->
  SS.TermBound(Hp.Cx.ds(x), sx.Tgt(es, e), bd) ->
  SS.ERoom(L, e, bd) ->
  sx.Op(x, meta, extra, m0, ctx) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in,
      st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, e), bd, st2))

def sx.leaf.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  op: sx.Op(x, meta, extra, m0, ctx),
  kk: sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), sx.Tgt(es, e), bd),
  her: SS.ERoom(L, e, bd),
  h: sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), owned, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, e), bd, st2)):
  (ko, kp) = kk
  +ar = Cg.Cg.ctx.arity(ctx)
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hnrle = sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpar = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
    sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  %ho : SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, ar, s, Cg.Cg.ret_val(ar, _, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, e), bd, st2))
  SE.se.finish_val(True{}, cf, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), nr, dst, s, ul,
    loop_in, st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, e), bd,
    SE.se.nat_lt_via(dst, nr, nregs, sx.df.lt(ar, nr, dst, es, os, hdf), hnrle),
    sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    hnrle, hpar,
    sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    sx.df.ne(ar, nr, dst, es, os, hdf), sx.df.os(ar, nr, dst, es, os, hdf),
    sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko),
    sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
    sx.vm.mp(x, meta, st, sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    sx.vm.rm(x, meta, st, sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    sx.vm.ic(x, meta, st, sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    h(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, op))

def sx.leaf.t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  k: sx.Kit(1n+Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), sx.Tgt(es, e), bd),
  her: SS.ERoom(L, e, bd),
  h: sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), owned, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, sx.Tgt(es, e), bd, st2)):
  (op, k2) = k
  sx.leaf.t2(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
    op, sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, k2), he, ho, hpre, tb, her, h)

# a leaf: a statement that keeps NtOk, then Cg.finish_val
def sx.leaf(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, tail: Bool,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx),
  h: sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt})):
  match tail:
    case False{}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        h(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, sx.kit.one(x, meta, extra, m0, ctx, kit(1n)))
    case True{}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        sx.leaf.t(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          kit(1n+Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), he, ho, hpre, tb, her, h)


# the facts of a looked-up variable (None: nothing)
def sx.LookR(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  m: Maybe<&2, Nat>, +t: Bk.Term) -> Type:
  match m:
    case None{}:
      Unit
    case Some{+r}:
      {SS.EnvRegValid(k, nr, r) &&
        (SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) &&
          El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool}

def sx.lvo.var_succ(es: List<&2, SS.EnvItem>, +i: Nat, +d: Nat) ->
  {SS.LiveVarsOk(es, Bk.Term.Var{1n+i}, 1n+d) == SS.LiveVarsOk(es, Bk.Term.Var{i}, d) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, rest}:
      Equal.cong(Bool, Bool, b => (live || Bool.not(Nat.is_eq(i, d))) && b,
        SS.LiveVarsOk(rest, Bk.Term.Var{1n+i}, 2n+d), SS.LiveVarsOk(rest, Bk.Term.Var{i}, 1n+d),
        sx.lvo.var_succ(rest, i, 1n+d))

def sx.var.hit(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, live: Bool, +t: Bk.Term, +rest: List<&2, SS.EnvItem>,
  +he: {SS.EnvOk(x, meta, k, nr, st, L, Con{SS.EnvItem{r, live, t}, rest}) == True{} : Bool},
  +hl: {Bool.or(live, Bool.not(Nat.is_eq(0n, 0n))) == True{} : Bool}
) -> sx.LookR(x, meta, k, nr, st, L, Some{r}, t):
  match live:
    case False{}:
      K.bool.ff(sx.LookR(x, meta, k, nr, st, L, Some{r}, t), hl)
    case True{}:
      +c = Lg.St.reg(st, r)
      +A = SS.EnvRegValid(k, nr, r)
      +B = Hp.V.in(x, st, L, c)
      +C = SS.V.held.at(x, meta, st, c, 0n, t)
      +D = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
      +E = El.Eval.vals(Hp.Cx.ds(x), t, False{})
      +F = SS.EnvOk(x, meta, k, nr, st, L, rest)
      +h5 = K.bool.and_l(A && B && C && D && E, F, he)
      +h4 = K.bool.and_l(A && B && C && D, E, h5)
      +h3 = K.bool.and_l(A && B && C, D, h4)
      +h2 = K.bool.and_l(A && B, C, h3)
      K.bool.and_i(A, C && B && D && E, K.bool.and_l(A, B, h2),
        K.bool.and_i(C && B && D, E,
          K.bool.and_i(C && B, D, K.bool.and_i(C, B, K.bool.and_r(A && B, C, h3), K.bool.and_r(A, B, h2)),
            K.bool.and_r(A && B && C, D, h4)),
          K.bool.and_r(A && B && C && D, E, h5)))

def sx.var.look(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  es: List<&2, SS.EnvItem>, i: Nat,
  +he: {SS.EnvOk(x, meta, k, nr, st, L, es) == True{} : Bool},
  +hl: {SS.LiveVarsOk(es, Bk.Term.Var{i}, 0n) == True{} : Bool}
) -> sx.LookR(x, meta, k, nr, st, L, Cg.Cg.env.get(SS.EnvItems.regs(es), i), El.Env.sub(SS.EnvItems.terms(es), i)):
  match es i:
    case Nil{} _:
      Unit{}
    case Con{SS.EnvItem{+r, +live, +t}, +rest} 0n:
      sx.var.hit(x, meta, k, nr, st, L, r, live, t, rest, he,
        K.bool.and_l(Bool.or(live, Bool.not(Nat.is_eq(0n, 0n))), SS.LiveVarsOk(rest, Bk.Term.Var{0n}, 1n), hl))
    case Con{SS.EnvItem{+r, +live, +t}, +rest} 1n++j:
      +c = Lg.St.reg(st, r)
      +hr : {SS.LiveVarsOk(rest, Bk.Term.Var{j}, 0n) == True{} : Bool} =
        %sx.lvo.var_succ(rest, j, 0n) : {_ == True{} : Bool}
        K.bool.and_r(Bool.or(live, Bool.not(Nat.is_eq(1n+j, 0n))), SS.LiveVarsOk(rest, Bk.Term.Var{1n+j}, 1n), hl)
      sx.var.look(x, meta, k, nr, st, L, rest, j,
        K.bool.and_r(SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) && SS.V.held.at(x, meta, st, c, 0n, t) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
          (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
          SS.EnvOk(x, meta, k, nr, st, L, rest), he),
        hr)

def sx.var.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +i: Nat, +dst: Nat, +r: Nat,
  +hm: {Cg.Cg.env.get(env, i) == Some{r} : Maybe<&2, Nat>}
) -> sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Var{i}, dst,
       Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => op =>
    +mr = Cg.Cg.nat_max(nr, 1n+dst)
    +ar = Cg.Cg.ctx.arity(ctx)
    +t = El.Env.sub(SS.EnvItems.terms(es), i)
    +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Var{i}, hpre)
    +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
    +hm2 : {Cg.Cg.env.get(SS.EnvItems.regs(es), i) == Some{r} : Maybe<&2, Nat>} =
      %Equal.sym(List<&2, Nat>, SS.EnvItems.regs(es), env, he) : {Cg.Cg.env.get(_, i) == Some{r} : Maybe<&2, Nat>}
      hm
    +hf : {SS.EnvRegValid(ar, nr, r) &&
        (SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) &&
          El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool} =
      %hm2 : sx.LookR(x, meta, ar, nr, st, L, _, t)
      sx.var.look(x, meta, ar, nr, st, L, es, i,
        sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
        sx.pe.lvo(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Var{i}, hpre))
    SE.se.op.var(x, meta, extra, nregs, ctx, nr, dst, r, t, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
      hep, sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Var{i}, hpre),
      K.bool.and_l(SS.EnvRegValid(ar, nr, r), SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) &&
          El.Eval.vals(Hp.Cx.ds(x), t, False{}), hf),
      K.bool.and_r(SS.EnvRegValid(ar, nr, r), SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) &&
          El.Eval.vals(Hp.Cx.ds(x), t, False{}), hf),
      tb,
      sx.roots64(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      sx.op.inc(x, meta, extra, m0, ctx, op),
      sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      sx.vm.mp(x, meta, st, sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
      sx.vm.rm(x, meta, st, sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
      sx.vm.ic(x, meta, st, sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)))

def sx.var.m(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +i: Nat, +dst: Nat,
  m: Maybe<&2, Nat>, +hm: {Cg.Cg.env.get(env, i) == m : Maybe<&2, Nat>},
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Var{i}, dst,
       Cg.Cg.expr.var(m, tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr)):
  match m:
    case None{}:
      Unit{}
    case Some{+r}:
      sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Var{i}, dst,
        Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
        kit, sx.var.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, i, dst, r, hm))

# =============================================================================
# Section 7: A child's statement, then more (Cg.seq_if)
# =============================================================================

# a failing child post (code 2/3/4) is a failing post of the parent (stuck lifts tc -> T)
def sx.fail.nt1(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +tc: Bk.Term, +T: Bk.Term, +bd: SS.Bound, +st1: Cr.Cir.State,
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
       st, os, p_args, rs_caller, sp, fs, tc, bd, st1)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
       st, os, p_args, rs_caller, sp, fs, T, bd, st1):
  match code_n h:
    case 0n _:
      K.bool.tf(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, T, bd, st1), hne0)
    case 1n he:
      Empty.absurd(SS.NonTailPost.of(1n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, T, bd, st1), he)
    case 2n h2:
      h2
    case 3n h3:
      (+L1, p1) = h3
      (+hb, hs) = p1
      (L1, (hb, lift(hs)))
    case 4n h4:
      h4
    case 5n+p he:
      Empty.absurd(SS.NonTailPost.of(5n+p, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, T, bd, st1), he)

def sx.fail.post(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nrc: Nat, +dstc: Nat, +nr: Nat, +dst: Nat, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +tc: Bk.Term, +T: Bk.Term, +bd: SS.Bound, +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hne0: {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h: SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
       st, os, p_args, rs_caller, sp, fs, tc, bd, st1)
) -> SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, True{}, ul, loop_in,
       st, os, p_args, rs_caller, sp, fs, T, bd, st1):
  match tail:
    case False{}:
      (hfa, sx.fail.nt1(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, nr, dst, loop_in,
        st, os, p_args, rs_caller, sp, fs, tc, T, bd, st1, hne0, lift, h))
    case True{}:
      (hfa, SE.se.nontail_fail_to_tail(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, qm, nr, dst,
        True{}, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1, hne0,
        sx.fail.nt1(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, nr, dst, loop_in,
          st, os, p_args, rs_caller, sp, fs, tc, T, bd, st1, hne0, lift, h)))

def sx.seq.f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  q1: SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2)
) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2):
  (+hfa, hnt) = q1
  k0(st1, hfa, SE.se.finish_val.no_fail_to_zero(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar,
    nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1, hnt))

def sx.seq.pick(
  b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hnt: SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
    st, os, p_args, rs_caller, sp, fs, tc, bd, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    Q2(st1)
) -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == b : Bool} ->
     Bool.pick(Type, b, SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  match b:
    case True{}:
      +hz => k0(st1, hfa,
        (%SE.se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz) :
          SS.NonTailPost.of(_, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1);
          hnt))
    case False{}:
      +hnz => fl(st1, hfa, SE.se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hnz), hnt)

def sx.seq.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pair: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} &
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bd, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    Q2(st1)
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  (+hn1, hntb) = pair
  +hr_st : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st1)) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(ar, Lg.St.nregs(st1), SE.se.nat_le_trans(1n+ar, nregs, Lg.St.nregs(st1),
      SE.se.nat_le_trans(1n+ar, Cg.Cg.r.first(ar), nregs, SE.se.nat_le_add_l(6n, 1n+ar), harn), hn1))
  (Lg.St.reg(st1, Cg.Cg.r.st(ar)),
    (Lg.reg.some(st1, Cg.Cg.r.st(ar), hr_st),
      sx.seq.pick(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in,
        st, os, p_args, rs_caller, sp, fs, tc, bd, s2, Q2, st1, hfa, hntb, k0, fl, {==})))

def sx.seq.t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound,
  +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  q1: SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    Q2(st1)
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  (+hfa, hnt) = q1
  sx.seq.t2(x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, s2, Q2, st1, harn, hfa,
    SE.se.nontail_with_nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bd, st1, hnt), k0, fl)

# generic: a child's NonTailPost, then s2 on success; fl turns a child failure into Q2
def sx.seq.g(
  cfc: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat,
  +nrc: Nat, +dstc: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  h1: SS.Exec(x, bd, R.Funcs(extra), s1, st,
    st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1)),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: Bool.pick(Type, cfc,
    @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    Q2(st1), Unit)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfc, ar, s1, s2), st, Q2):
  match cfc:
    case False{}:
      SE.se.exec.seq_if(False{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1),
        Q2, h1,
        +st1 => q1 => sx.seq.f(x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd,
          s2, Q2, st1, q1, k0))
    case True{}:
      SE.se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s1, s2, st,
        st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1),
        Q2, h1,
        +st1 => q1 => sx.seq.t(x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd,
          s2, Q2, st1, harn, q1, k0, fl))

# the failure function of sx.seq.g for a parent ExprPost (cfc -> cf)
def sx.seq.fl(
  cfc: Bool, tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nrc: Nat, +dstc: Nat, +nr: Nat, +dst: Nat, +cf: Bool, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +T: Bk.Term, +bd: SS.Bound,
  +hcf: {Bool.not(cfc) || cf == True{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T)
) -> Bool.pick(Type, cfc,
    @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1),
    Unit):
  match cfc:
    case False{}:
      Unit{}
    case True{}:
      +st1 => +hfa => +hne0 => h =>
        (%Equal.sym(Bool, cf, True{}, hcf) :
          SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, _, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1);
          sx.fail.post(tail, x, meta, nregs, self_k, ar, qm, nrc, dstc, nr, dst, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
            tc, T, bd, st1, hfa, hne0, lift, h))

# a child (nrc, dstc, cfc, target tc), then s2; the parent's post is an ExprPost with target T
def sx.seq(
  +cfc: Bool, +tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nrc: Nat, +dstc: Nat, +nr: Nat, +dst: Nat, +cf: Bool, +ul: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +T: Bk.Term, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt,
  +hcf: {Bool.not(cfc) || cf == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h1: SS.Exec(x, bd, R.Funcs(extra), s1, st,
    st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1)),
  k0: @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) ->
    SS.Exec(x, bd, R.Funcs(extra), s2, st1,
      st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfc, ar, s1, s2), st,
       st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  sx.seq.g(cfc, x, meta, extra, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, s1, s2,
    st2 => SE.ExprPost(tail, x, meta, nregs, self_k, ar, qm, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
    harn, h1, k0,
    sx.seq.fl(cfc, tail, x, meta, nregs, self_k, ar, qm, nrc, dstc, nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs,
      tc, T, bd, hcf, lift))

# =============================================================================
# Section 7b: Intermediate posts (a code-0 fact S0, or a failing parent post)
# =============================================================================

# NonTailPost.of with can_fail False and a nonzero code is impossible
def sx.ntp.f_absurd(code_n: Nat, -G: Type, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +st1: Cr.Cir.State,
  +hne: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)) -> G:
  match code_n h:
    case 0n _:
      K.bool.tf(G, hne)
    case 1n he:
      Empty.absurd(G, he)
    case 2n Tuple{+L1, hb}:
      K.bool.ff(G, hb)
    case 3n h3:
      (+L1, p1) = h3
      (+hb, _) = p1
      K.bool.ff(G, hb)
    case 4n Tuple{+L1, hb}:
      K.bool.ff(G, hb)
    case 5n+p he:
      Empty.absurd(G, he)

def sx.u32.zero_of_nat(+v: U32, +h: {Nat.is_eq(U32.to_nat(v), 0n) == True{} : Bool}) -> {U32.is_zero(v) == True{} : Bool}:
  %Equal.sym(U32, v, 0, SE.se.u32_to_nat_zero_eq(v, K.nat.is_eq_ok(U32.to_nat(v), 0n, h))) : {U32.is_zero(_) == True{} : Bool}
  {==}

def sx.MidP.of(code_n: Nat, +c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State) -> Type:
  match code_n:
    case 0n:
      S0(st1)
    case 1n+p:
      SS.NonTailPost.of(1n+p, x, meta, nregs, self_k, ar, nr, dst, c, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)

def sx.MidP(+c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State) -> Type:
  {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) && Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} &
  sx.MidP.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)

def sx.mid.z(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  hm: sx.MidP.of(code_n, False{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)) -> {Nat.is_eq(code_n, 0n) == True{} : Bool} & S0(st1):
  match code_n hm:
    case 0n h0:
      ({==}, h0)
    case 1n++p h1:
      sx.ntp.f_absurd(1n+p, {Nat.is_eq(1n+p, 0n) == True{} : Bool} & S0(st1), x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1, {==}, h1)

def sx.mid.f2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +st1: Cr.Cir.State, +h3: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) && Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool},
  pr: {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == True{} : Bool} & S0(st1),
  k0: @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} -> S0(st1) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2)) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2):
  (+hz0, s0) = pr
  k0(st1, K.bool.and_l(SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), Nat.is_le(nregs, Lg.St.nregs(st1)), h3),
    sx.u32.zero_of_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz0), s0)

def sx.mid.f(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +st1: Cr.Cir.State, q1: sx.MidP(False{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1),
  k0: @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} -> S0(st1) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2)) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2):
  (+h3, hm) = q1
  sx.mid.f2(extra, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, s2, Q2, st1, h3, sx.mid.z(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1, hm), k0)

def sx.mid.fail(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  hm: sx.MidP.of(code_n, True{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1):
  match code_n hm:
    case 0n _:
      K.bool.tf(SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1), hne0)
    case 1n+p h1:
      h1

def sx.mid.pick(b: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +st1: Cr.Cir.State, +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hm: sx.MidP.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), True{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1),
  k0: @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} -> S0(st1) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} -> SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1) -> Q2(st1)
) -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == b : Bool} -> Bool.pick(Type, b, SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  match b:
    case True{}:
      +hz => k0(st1, hfa, hz,
        (%SE.se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz) : sx.MidP.of(_, True{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1); hm))
    case False{}:
      +hnz =>
        +ne0 = SE.se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hnz)
        fl(st1, hfa, ne0, sx.mid.fail(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1, ne0, hm))

def sx.mid.t(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +st1: Cr.Cir.State, +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  q1: sx.MidP(True{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1),
  k0: @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} -> S0(st1) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} -> SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1) -> Q2(st1)
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(ar)) == Some{v} : Maybe<&2, U32>} &
       Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2), Q2(st1)):
  (+h3, hm) = q1
  +hn1 = K.bool.and_r(SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), Nat.is_le(nregs, Lg.St.nregs(st1)), h3)
  +hfa = K.bool.and_l(SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), Nat.is_le(nregs, Lg.St.nregs(st1)), h3)
  +hr_st : {Nat.is_lt(Cg.Cg.r.st(ar), Lg.St.nregs(st1)) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(ar, Lg.St.nregs(st1), SE.se.nat_le_trans(1n+ar, nregs, Lg.St.nregs(st1),
      SE.se.nat_le_trans(1n+ar, Cg.Cg.r.first(ar), nregs, SE.se.nat_le_add_l(6n, 1n+ar), harn), hn1))
  (Lg.St.reg(st1, Cg.Cg.r.st(ar)),
    (Lg.reg.some(st1, Cg.Cg.r.st(ar), hr_st),
      sx.mid.pick(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))), extra, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, s2, Q2, st1, hfa, hm, k0, fl, {==})))

# a statement whose post is MidP, then s2
def sx.mid.seq(c: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S0: Cr.Cir.State -> Type,
  +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, -Q2: Cr.Cir.State -> Type,
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  h1: SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)),
  k0: @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool} -> S0(st1) -> SS.Exec(x, bd, R.Funcs(extra), s2, st1, Q2),
  fl: Bool.pick(Type, c, @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} -> SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1) -> Q2(st1), Unit)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(c, ar, s1, s2), st, Q2):
  match c:
    case False{}:
      SE.se.exec.seq_if(False{}, x, bd, R.Funcs(extra), ar, s1, s2, st, st1 => sx.MidP(False{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1), Q2, h1,
        +st1 => q1 => sx.mid.f(extra, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, s2, Q2, st1, q1, k0))
    case True{}:
      SE.se.exec.seq_if(True{}, x, bd, R.Funcs(extra), ar, s1, s2, st, st1 => sx.MidP(True{}, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1), Q2, h1,
        +st1 => q1 => sx.mid.t(extra, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, s2, Q2, st1, harn, q1, k0, fl))

def sx.mid.cv4(cfc: Bool, +c: Bool, +code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +nrc: Nat, +dstc: Nat, +tc: Bk.Term, +st1: Cr.Cir.State,
  +hc: {Bool.not(cfc) || c == True{} : Bool},
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1)) -> SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, c, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1):
  match cfc:
    case False{}:
      sx.ntp.f_absurd(code_n, SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, c, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1), x, meta, nregs, self_k, ar, nrc, dstc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1, hne0, h)
    case True{}:
      %Equal.sym(Bool, c, True{}, hc) : SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, _, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)
      sx.fail.nt1(code_n, x, meta, nregs, self_k, ar, nrc, dstc, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, tc, T, bd, st1, hne0, lift, h)

def sx.mid.cv3(code_n: Nat, +cfc: Bool, +c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +nrc: Nat, +dstc: Nat, +tc: Bk.Term, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hc: {Bool.not(cfc) || c == True{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  succ1: SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) -> S0(st1),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1)) -> sx.MidP.of(code_n, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1):
  match code_n h:
    case 0n h0:
      succ1(h0)
    case 1n++p h1:
      sx.mid.cv4(cfc, c, 1n+p, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, nrc, dstc, tc, st1, hc, {==}, lift, h1)

def sx.mid.cv2(+cfc: Bool, +c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +nrc: Nat, +dstc: Nat, +tc: Bk.Term, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hc: {Bool.not(cfc) || c == True{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  succ1: SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) -> S0(st1),
  +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  pr: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} & SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1)) -> sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1):
  (+hn, h2) = pr
  (K.bool.and_i(SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), Nat.is_le(nregs, Lg.St.nregs(st1)), hfa, hn),
    sx.mid.cv3(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), cfc, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, nrc, dstc, tc, S0, st1, hc, lift, succ1, h2))

def sx.mid.cv(+cfc: Bool, +c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +nrc: Nat, +dstc: Nat, +tc: Bk.Term, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hc: {Bool.not(cfc) || c == True{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  succ1: SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) -> S0(st1),
  q: SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1)) -> sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1):
  (+hfa, hnt) = q
  sx.mid.cv2(cfc, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, nrc, dstc, tc, S0, st1, hc, lift, succ1, hfa,
    SE.se.nontail_with_nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1, hnt))

# a child's NonTailPost as a MidP of the parent
def sx.mid.of_nt(+cfc: Bool, +c: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +nrc: Nat, +dstc: Nat, +tc: Bk.Term, -S0: Cr.Cir.State -> Type, +s1: Cr.Cir.Stmt,
  +hc: {Bool.not(cfc) || c == True{} : Bool},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), tc) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  succ: @st1:Cr.Cir.State -> SS.NonTailPost.of(0n, x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1) -> S0(st1),
  h1: SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1))
) -> SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)):
  SE.se.exec.wk(x, bd, R.Funcs(extra), s1, st,
    st1 => SS.NonTailPost(x, meta, nregs, self_k, ar, nrc, dstc, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1),
    st1 => sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1),
    +st1 => q => sx.mid.cv(cfc, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, nrc, dstc, tc, S0, st1, hc, lift, succ(st1), q), h1)

def sx.mid.of_fail(code_n: Nat, +c2: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S1: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hc2: {c2 == True{} : Bool},
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  h: SS.NonTailPost.of(code_n, x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)) -> sx.MidP.of(code_n, c2, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S1, st1):
  match code_n h:
    case 0n _:
      K.bool.tf(sx.MidP.of(0n, c2, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S1, st1), hne0)
    case 1n+p h1:
      %Equal.sym(Bool, c2, True{}, hc2) : SS.NonTailPost.of(1n+p, x, meta, nregs, self_k, ar, nr, dst, _, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)
      h1

def sx.mid.flm2(+c2: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S1: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  +hc2: {c2 == True{} : Bool}, +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hne0: {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool},
  pr: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} & SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)) -> sx.MidP(c2, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S1, st1):
  (+hn, h2) = pr
  (K.bool.and_i(SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), Nat.is_le(nregs, Lg.St.nregs(st1)), hfa, hn),
    sx.mid.of_fail(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), c2, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S1, st1, hc2, hne0, h2))

# the failure function of sx.mid.seq when the next post is again a MidP
def sx.mid.flm(c: Bool, +c2: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, -S1: Cr.Cir.State -> Type,
  +hc2: {Bool.not(c) || c2 == True{} : Bool}) ->
  Bool.pick(Type, c, @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n) == False{} : Bool} -> SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1) -> sx.MidP(c2, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S1, st1), Unit):
  match c:
    case False{}:
      Unit{}
    case True{}:
      +st1 => +hfa => +hne0 => h =>
        sx.mid.flm2(c2, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S1, st1, hc2, hfa, hne0,
          SE.se.nontail_with_nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), x, meta, nregs, self_k, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1, h))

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
  sx.var.m(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, i, dst, Cg.Cg.env.get(env, i), {==}, kit)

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
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        +hpre2 : {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
          SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
          SE.ExprNamesOk(Hp.Cx.ks(x), a) && SS.LiveVarsOk(es, a, 0n) == True{} : Bool} =
          %sx.lvo.ann(es, a, T, 0n) : {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
            SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
            SE.ExprNamesOk(Hp.Cx.ks(x), a) && _ == True{} : Bool}
          hpre
        sx.ann.fin(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, T, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          sx.tb.dup4(Hp.Cx.ds(x), sx.Tgt(es, Bk.Term.Ann{a, T}), bd, tb),
          tbx => ih(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, hfr, he, ho, hpre2, tbx,
            XR.xr.eroom.sub(L, Bk.Term.Ann{a, T}, a, bd, her,
              N.le_succ(Pg.Term.size(a), Nat.add(Pg.Term.size(a), Pg.Term.size(T)), N.le_add_r(Pg.Term.size(a), Pg.Term.size(T)))),
            hroot))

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

# =============================================================================
# Section 8a: Small lemmas for the cases with children (Let first)
# =============================================================================

def sx.nat.ne2(a: Nat) -> {Nat.is_eq(2n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sx.nat.ne2(p)

def sx.nat.ne3(a: Nat) -> {Nat.is_eq(3n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sx.nat.ne3(p)

def sx.nat.ge_refl(+a: Nat) -> {Nat.is_ge(a, a) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_ge(a, a), Nat.is_le(a, a), True{}, SE.se.nat_ge_is_le(a, a), SE.se.nat_le_refl(a))

def sx.nat.lt_succ(+a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  SE.se.nat_lt_of_succ_le(a, 1n+a, SE.se.nat_le_refl(1n+a))

def sx.nat.lt_up(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  SE.se.nat_lt_of_succ_le(a, 1n+b, SE.se.nat_le_succ_r(1n+a, b, SE.se.nat_succ_le_of_lt(a, b, h)))

def sx.nat.ne1_at(+ar: Nat) -> {Nat.is_eq(Cg.Cg.r.ta(ar), Cg.Cg.r.loop(ar)) == False{} : Bool}:
  SE.se.nat_ne_succ_l(ar)

# the loop register is not a scratch register
def sx.scr.loop(+ar: Nat) -> {K.Has(SS.Scratch(ar), Cg.Cg.r.loop(ar)) == False{} : Bool}:
  K.bool.or_f(Nat.is_eq(Cg.Cg.r.ta(ar), Cg.Cg.r.loop(ar)), K.Has([Cg.Cg.r.tb(ar), Cg.Cg.r.tc(ar)], Cg.Cg.r.loop(ar)),
    sx.nat.ne1_at(ar),
    K.bool.or_f(Nat.is_eq(Cg.Cg.r.tb(ar), Cg.Cg.r.loop(ar)), K.Has([Cg.Cg.r.tc(ar)], Cg.Cg.r.loop(ar)),
      sx.nat.ne2(ar),
      K.bool.or_f(Nat.is_eq(Cg.Cg.r.tc(ar), Cg.Cg.r.loop(ar)), K.Has([], Cg.Cg.r.loop(ar)), sx.nat.ne3(ar), {==})))

def sx.bool.nor(c: Bool) -> {Bool.not(c) || c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def sx.bool.nor2(a: Bool, +b: Bool) -> {Bool.not(a) || (a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def sx.bool.lv(live: Bool, fv: Bool, +fb: Bool, +h: {live || Bool.not(fv || fb) == True{} : Bool}) ->
  {(live || Bool.not(fv)) && (live || Bool.not(fb)) == True{} : Bool}:
  match live fv:
    case True{} _:
      {==}
    case False{} True{}:
      K.bool.ff({(False{} || Bool.not(True{})) && (False{} || Bool.not(fb)) == True{} : Bool}, h)
    case False{} False{}:
      h

def sx.has.out(rs: List<&2, Nat>, +lo: Nat, +hi: Nat,
  +hin: {SS.RegsInRange(rs, lo, hi) == True{} : Bool}) -> {K.Has(rs, hi) == False{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, r) && Nat.is_lt(r, hi), SS.RegsInRange(rest, lo, hi), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo, r) && Nat.is_lt(r, hi), SS.RegsInRange(rest, lo, hi), hin)
      K.bool.or_f(Nat.is_eq(r, hi), K.Has(rest, hi),
        SE.se.nat_ne_of_lt(r, hi, K.bool.and_r(Nat.is_le(lo, r), Nat.is_lt(r, hi), h1)),
        sx.has.out(rest, lo, hi, h2))

def sx.sb.or3(a: Bool, +b: Bool, -c: Bool, +h: {a || c == True{} : Bool}) -> {a || (b || c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.or_r(b, c, h)

def sx.sb.mono(ws: List<&2, Nat>, +nr: Nat, +ws3: List<&2, Nat>, +y: Nat,
  +h: {SE.se.subset_below(ws, nr, ws3) == True{} : Bool}) -> {SE.se.subset_below(ws, nr, Con{y, ws3}) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = K.bool.and_l(Nat.is_ge(r, nr) || K.Has(ws3, r), SE.se.subset_below(rest, nr, ws3), h)
      +h2 = K.bool.and_r(Nat.is_ge(r, nr) || K.Has(ws3, r), SE.se.subset_below(rest, nr, ws3), h)
      K.bool.and_i(Nat.is_ge(r, nr) || (Nat.is_eq(y, r) || K.Has(ws3, r)), SE.se.subset_below(rest, nr, Con{y, ws3}),
        sx.sb.or3(Nat.is_ge(r, nr), Nat.is_eq(y, r), K.Has(ws3, r), h1),
        sx.sb.mono(rest, nr, ws3, y, h2))

def sx.sb.refl(ws: List<&2, Nat>, +nr: Nat) -> {SE.se.subset_below(ws, nr, ws) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      K.bool.and_i(Nat.is_ge(r, nr) || (Nat.is_eq(r, r) || K.Has(rest, r)), SE.se.subset_below(rest, nr, Con{r, rest}),
        K.bool.or_r(Nat.is_ge(r, nr), Nat.is_eq(r, r) || K.Has(rest, r), K.bool.or_l(Nat.is_eq(r, r), K.Has(rest, r), K.nat.is_eq_refl(r))),
        sx.sb.mono(rest, nr, rest, r, sx.sb.refl(rest, nr)))

# frames: drop the top register; compose with a frame that writes nothing below nr
def sx.fb.lo(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +h: {SS.FrameBelow(s1, s2, 1n+nr, Con{nr, ws}) == True{} : Bool}) -> {SS.FrameBelow(s1, s2, nr, Con{nr, ws}) == True{} : Bool}:
  SE.se.op.frame_below_trans(s1, s1, s2, nr, 1n+nr, Nil{}, Con{nr, ws}, Con{nr, ws},
    SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), sx.sb.refl(Con{nr, ws}, nr), SE.se.frame_below.refl(s1, nr, Nil{}), h)

def sx.fb.wk0(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +nr: Nat, +ws3: List<&2, Nat>,
  +h: {SS.FrameBelow(s1, s2, nr, Nil{}) == True{} : Bool}) -> {SS.FrameBelow(s1, s2, nr, ws3) == True{} : Bool}:
  SE.se.op.frame_below_trans(s1, s1, s2, nr, nr, Nil{}, Nil{}, ws3, SE.se.nat_le_refl(nr), {==}, SE.se.frame_below.refl(s1, nr, Nil{}), h)

def sx.fb.tr0(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +h12: {SS.FrameBelow(s1, s2, nr, ws) == True{} : Bool},
  +h23: {SS.FrameBelow(s2, s3, nr, Nil{}) == True{} : Bool}) -> {SS.FrameBelow(s1, s3, nr, ws) == True{} : Bool}:
  SE.se.op.frame_below_trans(s1, s2, s3, nr, nr, ws, Nil{}, ws, SE.se.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(ws, nr, ws), SE.se.subset_below(Nil{}, nr, ws), sx.sb.refl(ws, nr), {==}), h12, h23)

# the frame of a child into nr, then a child into dst at 1+nr
def sx.fb.body(+st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +nr: Nat, +ar: Nat, +dst: Nat,
  +h01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +h12: {SS.FrameBelow(st1, st2, 1n+nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool}) ->
  {SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool}:
  +Wd : List<&2, Nat> = Con{dst, SS.Scratch(ar)}
  SE.se.op.frame_below_trans(st, st1, st2, nr, 1n+nr, Con{nr, SS.Scratch(ar)}, Wd, Wd,
    SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)),
    K.bool.and_i(SE.se.subset_below(Con{nr, SS.Scratch(ar)}, nr, Wd), SE.se.subset_below(Wd, nr, Wd),
      K.bool.and_i(Nat.is_ge(nr, nr) || K.Has(Wd, nr), SE.se.subset_below(SS.Scratch(ar), nr, Wd),
        K.bool.or_l(Nat.is_ge(nr, nr), K.Has(Wd, nr), sx.nat.ge_refl(nr)),
        sx.sb.mono(SS.Scratch(ar), nr, SS.Scratch(ar), dst, sx.sb.refl(SS.Scratch(ar), nr))),
      sx.sb.refl(Wd, nr)),
    h01, h12)

def sx.disj.nil(rs: List<&2, Nat>) -> {SE.se.disj_list(rs, Nil{}) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      sx.disj.nil(rest)

# the roots below nr read the same after a frame that keeps them
def sx.roots.eq(+st: Cr.Cir.State, +st1: Cr.Cir.State, +ar: Nat, +nr: Nat, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +hf: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}) ->
  {sx.Roots(st1, os, p_args, rs_caller) == sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>}:
  +W : List<&2, Nat> = Con{nr, SS.Scratch(ar)}
  +e1 = SE.se.own_rts.frame(os, st, st1, ar, nr, W, hf, hin,
    SE.se.disj_list_of_dst(SS.OwnItems.regs(os), ar, nr, nr, hin, sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, hin)))
  +el = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpl)
  +hlen_ar : {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, el) : {Nat.is_le(_, ar) == True{} : Bool}
    SE.se.nat_le_refl(ar)
  +hlen_nr = SE.se.nat_le_trans(List.length(&2, El.Arg, p_args), ar, nr, hlen_ar,
    SE.se.nat_le_trans(ar, Cg.Cg.r.first(ar), nr, SE.se.nat_le_add_l(7n, ar), har))
  +e2 = SE.se.param_rts.frame.go(p_args, 0n, st, st1, nr, W, hf, hlen_nr,
    SE.se.disj_range_of_dst(ar, nr, List.length(&2, El.Arg, p_args), 0n, hlen_ar, har))
  Equal.trans(List<&2, Hp.Rt>, sx.Roots(st1, os, p_args, rs_caller),
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller)),
    sx.Roots(st, os, p_args, rs_caller),
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, z, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller)),
      SS.OwnItems.rts(st1, os), SS.OwnItems.rts(st, os), e1),
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, z, rs_caller)),
      SS.ParamRts(st1, p_args), SS.ParamRts(st, p_args), e2))

# an environment entry's register is valid; the rest is ok
def sx.env.vr(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +r: Nat, live: Bool, +t: Bk.Term, +rest: List<&2, SS.EnvItem>,
  +he: {SS.EnvOk(x, meta, k, nr, st, L, Con{SS.EnvItem{r, live, t}, rest}) == True{} : Bool}
) -> {SS.EnvRegValid(k, nr, r) && SS.EnvOk(x, meta, k, nr, st, L, rest) == True{} : Bool}:
  +c = Lg.St.reg(st, r)
  +A = SS.EnvRegValid(k, nr, r)
  +B = Hp.V.in(x, st, L, c)
  +C = SS.V.held.at(x, meta, st, c, 0n, t)
  +D = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
  +E = Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +F = SS.EnvOk(x, meta, k, nr, st, L, rest)
  K.bool.and_i(A, F,
    K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, K.bool.and_l(A && B && C && D, E,
      K.bool.and_l(A && B && C && D && E, F, he))))),
    K.bool.and_r(A && B && C && D && E, F, he))

def sx.env.dj(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}) ->
  {SE.se.disj_list(SS.EnvItems.regs(es), Con{nr, SS.Scratch(ar)}) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, live, +t}, +rest}:
      +p = sx.env.vr(x, meta, ar, nr, st, L, r, live, t, rest, he)
      +hv = K.bool.and_l(SS.EnvRegValid(ar, nr, r), SS.EnvOk(x, meta, ar, nr, st, L, rest), p)
      +hr = K.bool.and_r(SS.EnvRegValid(ar, nr, r), SS.EnvOk(x, meta, ar, nr, st, L, rest), p)
      +hsc : {Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r) == True{} : Bool} =
        SE.se.dc.or_elim(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr),
          {Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r) == True{} : Bool}, hv,
          +h1 => K.bool.or_l(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r), h1),
          +h2 => K.bool.or_r(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r),
            K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), h2)))
      K.bool.and_i(Bool.not(Nat.is_eq(nr, r) || K.Has(SS.Scratch(ar), r)),
        SE.se.disj_list(SS.EnvItems.regs(rest), Con{nr, SS.Scratch(ar)}),
        K.bool.not_f(Nat.is_eq(nr, r) || K.Has(SS.Scratch(ar), r),
          K.bool.or_f(Nat.is_eq(nr, r), K.Has(SS.Scratch(ar), r),
            SE.se.nat_ne_gt(nr, r, SE.se.env_reg_lt(ar, nr, r, hv, har)),
            SE.se.has_scratch_false(ar, r, hsc))),
        sx.env.dj(rest, x, meta, ar, nr, st, L, hr, har))

def sx.env.nh(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}) ->
  {K.Has(SS.EnvItems.regs(es), nr) == False{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, live, +t}, +rest}:
      +p = sx.env.vr(x, meta, ar, nr, st, L, r, live, t, rest, he)
      +hv = K.bool.and_l(SS.EnvRegValid(ar, nr, r), SS.EnvOk(x, meta, ar, nr, st, L, rest), p)
      +hr = K.bool.and_r(SS.EnvRegValid(ar, nr, r), SS.EnvOk(x, meta, ar, nr, st, L, rest), p)
      K.bool.or_f(Nat.is_eq(r, nr), K.Has(SS.EnvItems.regs(rest), nr),
        SE.se.nat_ne_of_lt(r, nr, SE.se.env_reg_lt(ar, nr, r, hv, har)),
        sx.env.nh(rest, x, meta, ar, nr, st, L, hr, har))

def sx.lvo.let1(es: List<&2, SS.EnvItem>, +v: Bk.Term, +b: Bk.Term, +d: Nat,
  +h: {SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, b}, d) == True{} : Bool}) ->
  {SS.LiveVarsOk(es, v, d) && SS.LiveVarsOk(es, b, 1n+d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, +rest}:
      +fv = Cg.Cg.free_in(v, d)
      +fb = Cg.Cg.free_in(b, 1n+d)
      +h1 = K.bool.and_l(live || Bool.not(fv || fb), SS.LiveVarsOk(rest, Bk.Term.Let{Bk.Quan.Q1{}, v, b}, 1n+d), h)
      +h2 = K.bool.and_r(live || Bool.not(fv || fb), SS.LiveVarsOk(rest, Bk.Term.Let{Bk.Quan.Q1{}, v, b}, 1n+d), h)
      +ih = sx.lvo.let1(rest, v, b, 1n+d, h2)
      +p = sx.bool.lv(live, fv, fb, h1)
      +A = live || Bool.not(fv)
      +B = SS.LiveVarsOk(rest, v, 1n+d)
      +C = live || Bool.not(fb)
      +D = SS.LiveVarsOk(rest, b, 1n+(1n+d))
      K.bool.and_i(A && B, C && D,
        K.bool.and_i(A, B, K.bool.and_l(A, C, p), K.bool.and_l(B, D, ih)),
        K.bool.and_i(C, D, K.bool.and_r(A, C, p), K.bool.and_r(B, D, ih)))

def sx.lvo.let2(es: List<&2, SS.EnvItem>, +v: Bk.Term, +b: Bk.Term, +d: Nat,
  +h: {SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, b}, d) == True{} : Bool}) ->
  {SS.LiveVarsOk(es, v, d) && SS.LiveVarsOk(es, b, 1n+d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, +rest}:
      +fv = Cg.Cg.free_in(v, d)
      +fb = Cg.Cg.free_in(b, 1n+d)
      +h1 = K.bool.and_l(live || Bool.not(fv || fb), SS.LiveVarsOk(rest, Bk.Term.Let{Bk.Quan.Q2{}, v, b}, 1n+d), h)
      +h2 = K.bool.and_r(live || Bool.not(fv || fb), SS.LiveVarsOk(rest, Bk.Term.Let{Bk.Quan.Q2{}, v, b}, 1n+d), h)
      +ih = sx.lvo.let2(rest, v, b, 1n+d, h2)
      +p = sx.bool.lv(live, fv, fb, h1)
      +A = live || Bool.not(fv)
      +B = SS.LiveVarsOk(rest, v, 1n+d)
      +C = live || Bool.not(fb)
      +D = SS.LiveVarsOk(rest, b, 1n+(1n+d))
      K.bool.and_i(A && B, C && D,
        K.bool.and_i(A, B, K.bool.and_l(A, C, p), K.bool.and_l(B, D, ih)),
        K.bool.and_i(C, D, K.bool.and_r(A, C, p), K.bool.and_r(B, D, ih)))

def sx.env.up(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +he: {SS.EnvOk(x, meta, k, nr, st, L, es) == True{} : Bool}) -> {SS.EnvOk(x, meta, k, 1n+nr, st, L, es) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, live, +t}, +rest}:
      +c = Lg.St.reg(st, r)
      +A = SS.EnvRegValid(k, nr, r)
      +A2 = SS.EnvRegValid(k, 1n+nr, r)
      +B = Hp.V.in(x, st, L, c)
      +C = SS.V.held.at(x, meta, st, c, 0n, t)
      +D = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
      +E = Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
      +F = SS.EnvOk(x, meta, k, nr, st, L, rest)
      +F2 = SS.EnvOk(x, meta, k, 1n+nr, st, L, rest)
      +hA = K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, K.bool.and_l(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, he)))))
      +hB = K.bool.and_r(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, K.bool.and_l(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, he)))))
      +hC = K.bool.and_r(A && B, C, K.bool.and_l(A && B && C, D, K.bool.and_l(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, he))))
      +hD = K.bool.and_r(A && B && C, D, K.bool.and_l(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, he)))
      +hE = K.bool.and_r(A && B && C && D, E, K.bool.and_l(A && B && C && D && E, F, he))
      +hF = K.bool.and_r(A && B && C && D && E, F, he)
      +hA2 : {A2 == True{} : Bool} = SE.se.dc.or_elim(Nat.is_lt(r, k), Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, nr), {A2 == True{} : Bool}, hA,
        +h1 => K.bool.or_l(Nat.is_lt(r, k), Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, 1n+nr), h1),
        +h2 => K.bool.or_r(Nat.is_lt(r, k), Nat.is_le(Cg.Cg.r.first(k), r) && Nat.is_lt(r, 1n+nr),
          K.bool.and_i(Nat.is_le(Cg.Cg.r.first(k), r), Nat.is_lt(r, 1n+nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(k), r), Nat.is_lt(r, nr), h2),
            sx.nat.lt_up(r, nr, K.bool.and_r(Nat.is_le(Cg.Cg.r.first(k), r), Nat.is_lt(r, nr), h2)))))
      K.bool.and_i(A2 && B && C && D && E, F2,
        K.bool.and_i(A2 && B && C && D, E, K.bool.and_i(A2 && B && C, D, K.bool.and_i(A2 && B, C, K.bool.and_i(A2, B, hA2, hB), hC), hD), hE),
        sx.env.up(rest, x, meta, k, nr, st, L, hF))

# the expression precondition at the same state, one register up
def sx.ep.up(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +h1: {Nat.is_le(1n+nr, nregs) == True{} : Bool}
) -> {SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr) && Nat.is_le(1n+nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, 1n+nr, os) && SS.EnvOk(x, meta, ar, 1n+nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr) && Nat.is_le(1n+nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, 1n+nr, os), SS.EnvOk(x, meta, ar, 1n+nr, st, L, es), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr) && Nat.is_le(1n+nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, 1n+nr, os), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr) && Nat.is_le(1n+nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr) && Nat.is_le(1n+nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr) && Nat.is_le(1n+nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr) && Nat.is_le(1n+nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), 1n+nr), Nat.is_le(1n+nr, nregs), SE.se.nat_le_succ_r(Cg.Cg.r.first(ar), nr, K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_le(nr, nregs), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))))))), h1), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h)))))))), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))))), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h)))))), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))), SE.se.owned_ok.weaken(ar, nr, 1n+nr, os, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))))), sx.env.up(es, x, meta, ar, nr, st, L, K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h)))), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), h))

# a child's value in register nr, with the parent's roots read at the new state (q: the Let's fit)
def sx.CV(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +q: Bk.Quan, +tc: Bk.Term,
  +bd: SS.Bound, +st1: Cr.Cir.State) -> Type:
  &L1:List<&2, U32> -> &v1:Bk.Term ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) &&
      SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) &&
      SS.MemOk(x, st, st1, L1, bd) && El.Quan.fits(q, v1) == True{} : Bool} &
    (SS.Steps0B(Hp.Cx.ds(x), tc, v1, bd) & {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool})

def sx.cv.of(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +cfc: Bool,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +tc: Bk.Term, +bd: SS.Bound,
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +st1: Cr.Cir.State,
  h: SS.NonTailPost.of(0n, x, meta, nregs, sk, ar, 1n+nr, nr, cfc, loop_in, st, os, p_args, rs_caller, sp, fs, tc, bd, st1)
) -> sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, tc, bd, st1):
  (+L1, p1) = h
  (+v1, p2) = p1
  (+hb, hs) = p2
  +R0 = sx.Roots(st, os, p_args, rs_caller)
  +R1 = sx.Roots(st1, os, p_args, rs_caller)
  +rt : Hp.Rt = Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}
  +A = SS.CgH(x, meta, nregs, st1, L1, Con{rt, R0}, sp, fs, [])
  +B = SS.FrameBelow(st, st1, 1n+nr, Con{nr, SS.Scratch(ar)})
  +C = El.Eval.vals(Hp.Cx.ds(x), v1, False{})
  +D = SS.MemOk(x, st, st1, L1, bd)
  +F = sx.fb.lo(st, st1, nr, SS.Scratch(ar), K.bool.and_r(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, hb))))
  +E = sx.roots.eq(st, st1, ar, nr, os, p_args, rs_caller, F, hin, hpl, har)
  +hA1 = SE.se.cgh.roots_eq(x, meta, nregs, st1, L1, Con{rt, R0}, Con{rt, R1}, sp, fs, K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, hb))),
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{rt, z}, R0, R1, Equal.sym(List<&2, Hp.Rt>, R1, R0, E)))
  +A1 = SS.CgH(x, meta, nregs, st1, L1, Con{rt, R1}, sp, fs, [])
  +F1 = SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)})
  (L1, (v1, (K.bool.and_i(A1 && F1 && C && D, El.Quan.fits(Bk.Quan.Q1{}, v1), K.bool.and_i(A1 && F1 && C, D, K.bool.and_i(A1 && F1, C, K.bool.and_i(A1, F1, hA1, F), K.bool.and_r(A && B, C, K.bool.and_l(A && B && C, D, hb))), K.bool.and_r(A && B && C, D, hb)), {==}), hs)))

def sx.let.lift(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +V: Bk.Term, +v1: Bk.Term, +B1: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, h: Pr.Steps0(ds, V, v1)) -> Pr.Steps0(ds, Bk.Term.Let{q, V, B1}, Bk.Term.Let{q, v1, B1}):
  (+k, hk) = h
  (k, SE.se.steps.let_v(k, ds, q, V, v1, B1, hl, hk))

def sx.let.steps.go(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +V: Bk.Term, +v1: Bk.Term, +B1: Bk.Term, +bd: SS.Bound,
  +hl: {El.Quan.live(q) == True{} : Bool}, +hv: {El.Eval.vals(ds, v1, False{}) == True{} : Bool},
  +hf: {El.Quan.fits(q, v1) == True{} : Bool},
  h: Pr.Steps0(ds, V, v1), tb: SS.TermBound(ds, Bk.Term.Let{q, V, B1}, bd)) ->
  SS.Steps0B(ds, Bk.Term.Let{q, V, B1}, El.Term.inst(B1, v1), bd):
  (+k, hk) = h
  SE.se.steps0.of_steps(ds, Bk.Term.Let{q, V, B1}, El.Term.inst(B1, v1), bd,
    (Nat.add(k, 1n), SE.se.eval_steps.add(k, 1n, ds, Bk.Term.Let{q, V, B1}, Bk.Term.Let{q, v1, B1}, El.Term.inst(B1, v1),
      SE.se.steps.let_v(k, ds, q, V, v1, B1, hl, hk), SE.se.step.let_beta(ds, q, v1, B1, hl, hv, hf))), tb)

# the Let steps to its body with the value put in
def sx.let.steps(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +V: Bk.Term, +v1: Bk.Term, +B1: Bk.Term, +bd: SS.Bound,
  +hl: {El.Quan.live(q) == True{} : Bool}, +hv: {El.Eval.vals(ds, v1, False{}) == True{} : Bool},
  +hf: {El.Quan.fits(q, v1) == True{} : Bool},
  hs: SS.Steps0B(ds, V, v1, bd), tb: SS.TermBound(ds, Bk.Term.Let{q, V, B1}, bd)) ->
  SS.Steps0B(ds, Bk.Term.Let{q, V, B1}, El.Term.inst(B1, v1), bd):
  sx.let.steps.go(ds, q, V, v1, B1, bd, hl, hv, hf, SE.se.steps0.to_steps(ds, V, v1, bd, hs), tb)

def sx.let.chk1(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cfv: Bool, +V: Bk.Term, +B1: Bk.Term,
  +st1: Cr.Cir.State, +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool},
  cv: sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, V, bd, st1)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.nop(), st1, st2 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, V, bd, s), st2)):
  (+L1, p1) = cv
  (+v1, p2) = p1
  (+hb, hs) = p2
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, bd), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, bd), El.Quan.fits(Bk.Quan.Q1{}, v1), hb)))))
  SE.se.exec.nop(x, bd, R.Funcs(extra), st1, st2 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, V, bd, s), st2),
    (K.bool.and_i(SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), Nat.is_le(nregs, Lg.St.nregs(st1)), hfa, hn),
      %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), 0n, SE.se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar)), hz)) :
        sx.MidP.of(_, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, V, bd, s), st1);
      (L1, (v1, (hb, hs)))))

def sx.let.q2s(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cfv: Bool, +V: Bk.Term, +B1: Bk.Term,
  +st1: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hF: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), V, v1, bd), +L0: List<&2, U32>,
  +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +st2: Cr.Cir.State,
  +hfa12: {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hx: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []) && SS.MemOk(x, st1, st2, L1, bd) && SS.Kept(st1, st2, sx.Roots(st1, os, p_args, rs_caller)) == True{} : Bool}
) -> sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2):
  +h = K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []) && SS.MemOk(x, st1, st2, L1, bd), SS.Kept(st1, st2, sx.Roots(st1, os, p_args, rs_caller)), hx)
  +hk12 = K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []) && SS.MemOk(x, st1, st2, L1, bd), SS.Kept(st1, st2, sx.Roots(st1, os, p_args, rs_caller)), hx)
  +E01 = sx.roots.eq(st, st1, ar, nr, os, p_args, rs_caller, hF, hin, hpl, harn)
  +hk12r : {SS.Kept(st1, st2, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} =
    %E01 : {SS.Kept(st1, st2, _) == True{} : Bool}
    hk12
  +hk02 = SE.se.kept.trans(x, meta, nregs, st, st1, st2, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, hh0, hk01, hk12r)
  +R1 = sx.Roots(st1, os, p_args, rs_caller)
  +R2 = sx.Roots(st2, os, p_args, rs_caller)
  +rt : Hp.Rt = Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}
  +F12 = sx.fb.wk0(st1, st2, nr, Con{nr, SS.Scratch(ar)}, K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []), SS.MemOk(x, st1, st2, L1, bd), h)))
  +E = sx.roots.eq(st1, st2, ar, nr, os, p_args, rs_caller, F12, hin, hpl, harn)
  +hA = SE.se.cgh.roots_eq(x, meta, nregs, st2, L1, Con{rt, R1}, Con{rt, R2}, sp, fs, K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1), SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []), SS.MemOk(x, st1, st2, L1, bd), h))),
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{rt, z}, R1, R2, Equal.sym(List<&2, Hp.Rt>, R2, R1, E)))
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st2, L1, Con{rt, R2}, sp, fs, hA)
  (K.bool.and_i(SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), Nat.is_le(nregs, Lg.St.nregs(st2)), K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
    SE.se.same_fixed.trans(st, st1, st2, K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
      K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12)),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
      K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
      K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12))), hn),
    %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), 0n, SE.se.u32_to_nat_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar)), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), El.Term.is_data(v1), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1), SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []), SS.MemOk(x, st1, st2, L1, bd), h)))))) :
      sx.MidP.of(_, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2);
    (L1, (v1, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st2, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st2, L1, bd), El.Term.is_data(v1), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st2, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st2, L1, bd), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st2, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{nr, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st2, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st2, nr, Con{nr, SS.Scratch(ar)}), hA, sx.fb.tr0(st, st1, st2, nr, Con{nr, SS.Scratch(ar)}, hF, K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []), SS.MemOk(x, st1, st2, L1, bd), h)))), hC), SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L1, bd, hD, K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []), SS.MemOk(x, st1, st2, L1, bd), h))), K.bool.and_r(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))), El.Term.is_data(v1), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1), SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, []), K.bool.and_l(U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []), SS.MemOk(x, st1, st2, L1, bd), h))))), sx.sk(Hp.Cx.ds(x), V, v1, bd, st, st2, sx.Roots(st, os, p_args, rs_caller), hs, hk02)))))

def sx.let.q2f(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cfv: Bool, +V: Bk.Term, +B1: Bk.Term,
  +st1: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hF: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), V, v1, bd), +L0: List<&2, U32>,
  +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +st2: Cr.Cir.State,
  +hfa12: {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +L2: List<&2, U32>,
  +h: {U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) && SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool}
) -> sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2):
  +e3 = SE.se.u32_eq_ok(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3, K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), Bool.not(El.Term.is_data(v1)), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), h)))))
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st2, L2, rs_caller, sp, fs, K.bool.and_r(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), h)))
  +T : Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, V, B1}
  (K.bool.and_i(SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), Nat.is_le(nregs, Lg.St.nregs(st2)), K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
    SE.se.same_fixed.trans(st, st1, st2, K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
      K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12)),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
      K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
      K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12))), hn),
    %Equal.sym(U32, Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3, e3) : sx.MidP.of(U32.to_nat(_), (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2);
    (L2, (K.bool.and_i(((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2))) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), K.bool.and_i(((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2))) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), K.bool.and_i(((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2))), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), K.bool.or_r(cfv, True{}, {==}), K.bool.and_r(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), Bool.not(El.Term.is_data(v1)), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), h))))), K.bool.and_r(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), h))), SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, K.bool.and_r(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), h))),
      SE.se.eval_stuck.of_steps0(Hp.Cx.ds(x), T, Bk.Term.Let{Bk.Quan.Q2{}, v1, B1},
        sx.let.lift(Hp.Cx.ds(x), Bk.Quan.Q2{}, V, v1, B1, {==}, SE.se.steps0.to_steps(Hp.Cx.ds(x), V, v1, bd, hs)),
        SE.se.stuck.let_nofit(Hp.Cx.ds(x), Bk.Quan.Q2{}, v1, B1, {==}, hC, K.bool.not_t(El.Term.is_data(v1), K.bool.and_r(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), Bool.not(El.Term.is_data(v1)), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), K.bool.and_l(U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), h)))))))))

# the failure of the Q2 check
def sx.Q2F(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +st1: Cr.Cir.State, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +v1: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> {U32.is_eq(Lg.St.reg(st2, Cg.Cg.r.st(ar)), 3) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && Bool.not(El.Term.is_data(v1)) && SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []) && SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool}


def sx.let.q2or(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cfv: Bool, +V: Bk.Term, +B1: Bk.Term,
  +st1: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hF: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), V, v1, bd), +L0: List<&2, U32>,
  +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +st2: Cr.Cir.State,
  +hfa12: {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  hor: Or({U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []) && SS.MemOk(x, st1, st2, L1, bd) && SS.Kept(st1, st2, sx.Roots(st1, os, p_args, rs_caller)) == True{} : Bool}, sx.Q2F(x, meta, nregs, ar, nr, st1, rs_caller, sp, fs, v1, bd, st2))
) -> sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2):
  match hor:
    case Inl{+hsu}:
      sx.let.q2s(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, V, B1, st1, L1, v1, hfa01, hF, hC, hD, hin, hpl, harn, hs, L0, hh0, hk01, st2, hfa12, hsu)
    case Inr{hp}:
      (L2, hf) = hp
      sx.let.q2f(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, V, B1, st1, L1, v1, hfa01, hF, hC, hD, hin, hpl, harn, hs, L0, hh0, hk01, st2, hfa12, L2, hf)

def sx.let.q2post(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cfv: Bool, +V: Bk.Term, +B1: Bk.Term,
  +st1: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hF: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), V, v1, bd), +L0: List<&2, U32>,
  +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +st2: Cr.Cir.State,
  p: {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool} &
      Or({U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []) && SS.MemOk(x, st1, st2, L1, bd) && SS.Kept(st1, st2, sx.Roots(st1, os, p_args, rs_caller)) == True{} : Bool}, sx.Q2F(x, meta, nregs, ar, nr, st1, rs_caller, sp, fs, v1, bd, st2))
) -> sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2):
  (+hfa12, hor) = p
  sx.let.q2or(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, V, B1, st1, L1, v1, hfa01, hF, hC, hD, hin, hpl, harn, hs, L0, hh0, hk01, st2, hfa12, hor)

def sx.let.chk2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +cfv: Bool, +V: Bk.Term, +B1: Bk.Term,
  +hrv: {Nat.is_lt(nr, nregs) == True{} : Bool},
  +harg: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  +hvm: {sx.VmF(x, meta, st) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  hdo: SE.DecSSs(1n+List.length(&2, SS.OwnItem, os), extra), hdp: SE.DecSSs(ar, extra),
  +st1: Cr.Cir.State, +hfa: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(ar))) == True{} : Bool},
  cv: sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, V, bd, st1)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(ar, Con{nr, SS.OwnItems.regs(os)})), st1, st2 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2)):
  (+L1, p1) = cv
  (+v1, p2) = p1
  (+hb, hsk) = p2
  (hs, hk01) = hsk
  +vm1 = sx.vm.frame(x, meta, st, st1, hfa, hvm)
  SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(ar, Con{nr, SS.OwnItems.regs(os)})), st1,
    st2 => {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool} &
      Or({U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) && El.Term.is_data(v1) && SS.CgH(x, meta, nregs, st2, L1, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, []) && SS.MemOk(x, st1, st2, L1, bd) && SS.Kept(st1, st2, sx.Roots(st1, os, p_args, rs_caller)) == True{} : Bool}, sx.Q2F(x, meta, nregs, ar, nr, st1, rs_caller, sp, fs, v1, bd, st2)),
    st2 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, V, B1}, bd, s => sx.CV(x, meta, nregs, ar, nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, V, bd, s), st2),
    +st2 => p => sx.let.q2post(x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, V, B1, st1, L1, v1, hfa, K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, bd), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, bd), El.Quan.fits(Bk.Quan.Q1{}, v1), hb)))), K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, bd), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, bd), El.Quan.fits(Bk.Quan.Q1{}, v1), hb))), K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, bd), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, bd), El.Quan.fits(Bk.Quan.Q1{}, v1), hb)), hin, hpl, harn, hs, L0, hh0, hk01, st2, p),
    SE.se.op.check_q2(x, meta, extra, nregs, ar, nr, nr, v1, st1, L1, os, p_args, rs_caller, sp, fs, bd, hrv, hz, K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, bd), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, bd), El.Quan.fits(Bk.Quan.Q1{}, v1), hb)))),
      SE.se.mem_ok_self(x, st, st1, L1, bd, K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, bd), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, bd), El.Quan.fits(Bk.Quan.Q1{}, v1), hb))), harg, hpl, hos, hdo, hdp,
      sx.vm.mp(x, meta, st1, vm1), sx.vm.rm(x, meta, st1, vm1), sx.vm.ic(x, meta, st1, vm1)))

# EnvOk across a child run (se.op.env_ok_frame)
def sx.env.frame(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr1: Nat, +nr2: Nat, +ws: List<&2, Nat>,
  +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L1: List<&2, U32>, +L2: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +rs2: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool},
  +he1: {SS.EnvOk(x, meta, ar, nr1, st1, L1, es) == True{} : Bool},
  +hfb: {SS.FrameBelow(st1, st2, nr1, ws) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hh2: {SS.CgH(x, meta, nregs, st2, L2, rs2, sp, fs, []) == True{} : Bool},
  +hdisj: {SE.se.disj_list(SS.EnvItems.regs(es), ws) == True{} : Bool},
  hroot: SE.se.EnvRooted(es, st2, rs2, x, meta)) -> {SS.EnvOk(x, meta, ar, nr2, st2, L2, es) == True{} : Bool}:
  SE.se.op.env_ok_frame(x, meta, nregs, ar, nr1, nr2, ws, st1, st2, L1, L2, es, rs2, sp, fs, hnr, he1, hfb, hag, hh2, hdisj, hroot)

def sx.rtin.dup3(+c0: U32, +d0: Nat, +t0: Bk.Term, rest: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32,
  p: SE.se.RtIn(rest, st, c) & SE.se.RtIn(rest, st, c)
) -> SE.se.RtIn(Con{Hp.Rt{c0, d0, t0}, rest}, st, c) & SE.se.RtIn(Con{Hp.Rt{c0, d0, t0}, rest}, st, c):
  (a, b) = p
  (Inr{a}, Inr{b})

def sx.rtin.dup(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, h: SE.se.RtIn(rs, st, c)) ->
  SE.se.RtIn(rs, st, c) & SE.se.RtIn(rs, st, c):
  match rs h:
    case Nil{} h0:
      Empty.absurd(SE.se.RtIn(Nil{}, st, c) & SE.se.RtIn(Nil{}, st, c), h0)
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest} Inl{+e}:
      (Inl{e}, Inl{e})
    case Con{Hp.Rt{+c0, +d0, +t0}, +rest} Inr{h2}:
      sx.rtin.dup3(c0, d0, t0, rest, st, c, sx.rtin.dup(rest, st, c, h2))

def sx.rtor.dup.l(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  p: SE.se.RtIn(rs, st, c) & SE.se.RtIn(rs, st, c)) -> SE.se.RtOr(rs, st, c, t) & SE.se.RtOr(rs, st, c, t):
  (a, b) = p
  (Inl{a}, Inl{b})

def sx.rtor.dup.b(rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  p: SE.se.RtIn(SBR.sbr.Rts(), st, c) & SE.se.RtIn(SBR.sbr.Rts(), st, c)) -> SE.se.RtOr(rs, st, c, t) & SE.se.RtOr(rs, st, c, t):
  (a, b) = p
  (Inr{Inr{a}}, Inr{Inr{b}})

def sx.rtor.dup(+rs: List<&2, Hp.Rt>, +st: Cr.Cir.State, +c: U32, +t: Bk.Term, h: SE.se.RtOr(rs, st, c, t)) ->
  SE.se.RtOr(rs, st, c, t) & SE.se.RtOr(rs, st, c, t):
  match h:
    case Inl{a}:
      sx.rtor.dup.l(rs, st, c, t, sx.rtin.dup(rs, st, c, a))
    case Inr{bu}:
      match bu:
        case Inl{b}:
          (+ec, et) = b
          %Equal.sym(Bk.Term, t, Bk.Term.Lab{Pg.Program.name.unit()}, et) : SE.se.RtOr(rs, st, c, _) & SE.se.RtOr(rs, st, c, _);
          q1 : SE.se.RtU(c, Bk.Term.Lab{Pg.Program.name.unit()}) = (ec, {==})
          q2 : SE.se.RtU(c, Bk.Term.Lab{Pg.Program.name.unit()}) = (ec, {==})
          (Inr{Inl{q1}}, Inr{Inl{q2}})
        case Inr{bb}:
          sx.rtor.dup.b(rs, st, c, t, sx.rtin.dup(SBR.sbr.Rts(), st, c, bb))

def sx.er.dup3(+r: Nat, +live: Bool, +t: Bk.Term, rest: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +x: Hp.Cx, +meta: Mc.Img.Trie,
  p1: SE.se.RtOr(rs, st, Lg.St.reg(st, r), t) & SE.se.RtOr(rs, st, Lg.St.reg(st, r), t),
  +hh: {SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) == True{} : Bool},
  p2: SE.se.EnvRooted(rest, st, rs, x, meta) & SE.se.EnvRooted(rest, st, rs, x, meta)
) -> SE.se.EnvRooted(Con{SS.EnvItem{r, live, t}, rest}, st, rs, x, meta) & SE.se.EnvRooted(Con{SS.EnvItem{r, live, t}, rest}, st, rs, x, meta):
  (a1, b1) = p1
  (a2, b2) = p2
  ((a1, (hh, a2)), (b1, (hh, b2)))

def sx.er.dup(es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie,
  h: SE.se.EnvRooted(es, st, rs, x, meta)) ->
  SE.se.EnvRooted(es, st, rs, x, meta) & SE.se.EnvRooted(es, st, rs, x, meta):
  match es h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{SS.EnvItem{+r, +live, +t}, +rest} h1:
      (hin, hp) = h1
      (+hh, hr) = hp
      sx.er.dup3(r, live, t, rest, st, rs, x, meta, sx.rtor.dup(rs, st, Lg.St.reg(st, r), t, hin), hh, sx.er.dup(rest, st, rs, x, meta, hr))

def sx.prts.eq(+st: Cr.Cir.State, +st1: Cr.Cir.State, +ar: Nat, +nr: Nat, +p_args: List<&2, El.Arg>,
  +hf: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}) ->
  {SS.ParamRts(st1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>}:
  +W : List<&2, Nat> = Con{nr, SS.Scratch(ar)}
  +el = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpl)
  +hlen_ar : {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool} =
    %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, el) : {Nat.is_le(_, ar) == True{} : Bool}
    SE.se.nat_le_refl(ar)
  +hlen_nr = SE.se.nat_le_trans(List.length(&2, El.Arg, p_args), ar, nr, hlen_ar,
    SE.se.nat_le_trans(ar, Cg.Cg.r.first(ar), nr, SE.se.nat_le_add_l(7n, ar), har))
  SE.se.param_rts.frame.go(p_args, 0n, st, st1, nr, W, hf, hlen_nr,
    SE.se.disj_range_of_dst(ar, nr, List.length(&2, El.Arg, p_args), 0n, hlen_ar, har))

# the Let's body has run: the value in nr and the body's value in dst, over the parent's roots
def sx.SBc(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +dst: Nat, +st: Cr.Cir.State,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L2: List<&2, U32>, +v1: Bk.Term, +vb: Bk.Term) -> Bool:
  SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) &&
    SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) && SS.MemOk(x, st, st2, L2, bd)

def sx.SB(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat, +dst: Nat, +st: Cr.Cir.State,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +T: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> &v1:Bk.Term -> &vb:Bk.Term ->
    {sx.SBc(x, meta, nregs, ar, nr, dst, st, os, p_args, rs_caller, sp, fs, bd, st2, L2, v1, vb) == True{} : Bool} &
    (SS.Steps0B(Hp.Cx.ds(x), T, vb, bd) & {SS.Kept(st, st2, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool})

# the post of dec_one, after its fixed part
def sx.DecP(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +nr: Nat, +st2: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound, +st3: Cr.Cir.State) -> Type:
  &L3:List<&2, U32> ->
    {SS.CgH(x, meta, nregs, st3, L3, rs, sp, fs, []) && SS.FrameBelow(st2, st3, nr, []) && SS.MemOk(x, st2, st3, L3, bd) && SS.Kept(st2, st3, rs) == True{} : Bool}

# after the dec of the Let's value: the parent's code-0 post
def sx.let.dec.fin(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf: Bool, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound,
  +st2: Cr.Cir.State, +L2: List<&2, U32>, +vb: Bk.Term,
  +hfa02: {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +hz2: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hlt_st: {Nat.is_lt(Cg.Cg.r.st(ar), nr) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hF02: {SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool},
  +hM02: {SS.MemOk(x, st, st2, L2, bd) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), T, vb, bd) & {SS.Kept(st, st2, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +st3: Cr.Cir.State,
  +hfa23: {SS.SameFixed(st2, st3) && I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(st3)) == True{} : Bool},
  +L3: List<&2, U32>,
  +h3x: {SS.CgH(x, meta, nregs, st3, L3, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) &&
    SS.FrameBelow(st2, st3, nr, []) && SS.MemOk(x, st2, st3, L3, bd) && SS.Kept(st2, st3, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, sx.Roots(st, os, p_args, rs_caller)}) == True{} : Bool}
) -> SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st3):
  (hs0, hk02) = hs
  +R = sx.Roots(st, os, p_args, rs_caller)
  +A3 = SS.CgH(x, meta, nregs, st3, L3, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, R}, sp, fs, [])
  +B3 = SS.FrameBelow(st2, st3, nr, [])
  +C3 = SS.MemOk(x, st2, st3, L3, bd)
  +K3 = SS.Kept(st2, st3, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, R})
  +h3 = K.bool.and_l(A3 && B3 && C3, K3, h3x)
  +hk23 = K.bool.and_r(A3 && B3 && C3, K3, h3x)
  +hk23t = SE.se.kept.tail(st2, st3, Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, R, hk23)
  +hk03 = SE.se.kept.trans(x, meta, nregs, st, st2, st3, L0, R, sp, fs, hh0, hk02, hk23t)
  +hA3 = K.bool.and_l(A3, B3, K.bool.and_l(A3 && B3, C3, h3))
  +hB3 = K.bool.and_r(A3, B3, K.bool.and_l(A3 && B3, C3, h3))
  +hC3 = K.bool.and_r(A3 && B3, C3, h3)
  +edst = SE.se.frame_below.reg(st2, st3, nr, Nil{}, dst, hB3, hdst, {==})
  +est = SE.se.frame_below.reg(st2, st3, nr, Nil{}, Cg.Cg.r.st(ar), hB3, hlt_st, {==})
  +hz3 : {U32.is_zero(Lg.St.reg(st3, Cg.Cg.r.st(ar))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st3, Cg.Cg.r.st(ar)), Lg.St.reg(st2, Cg.Cg.r.st(ar)), est) : {U32.is_zero(_) == True{} : Bool}
    hz2
  +A4 = SS.CgH(x, meta, nregs, st3, L3, Con{Hp.Rt{Lg.St.reg(st3, dst), 0n, vb}, R}, sp, fs, [])
  +hA4 : {A4 == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st3, dst), Lg.St.reg(st2, dst), edst) : {SS.CgH(x, meta, nregs, st3, L3, Con{Hp.Rt{_, 0n, vb}, R}, sp, fs, []) == True{} : Bool}
    hA3
  +hfa03 = K.bool.and_i(SS.SameFixed(st, st3), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st3)),
    SE.se.same_fixed.trans(st, st2, st3,
      K.bool.and_l(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hfa02),
      K.bool.and_l(SS.SameFixed(st2, st3), I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(st3)), hfa23)),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st2), Lg.St.cells(st3),
      K.bool.and_r(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hfa02),
      K.bool.and_r(SS.SameFixed(st2, st3), I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(st3)), hfa23)))
  +F4 = SS.FrameBelow(st, st3, nr, Con{dst, SS.Scratch(ar)})
  +hF4 = sx.fb.tr0(st, st2, st3, nr, Con{dst, SS.Scratch(ar)}, hF02, hB3)
  +hM4 = SE.se.op.mem_ok_trans(x, st, st2, st3, L2, L3, bd, hM02, hC3)
  +C4 = El.Eval.vals(Hp.Cx.ds(x), vb, False{})
  +M4 = SS.MemOk(x, st, st3, L3, bd)
  (hfa03,
    %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st3, Cg.Cg.r.st(ar))), 0n, SE.se.u32_to_nat_zero(Lg.St.reg(st3, Cg.Cg.r.st(ar)), hz3)) :
      SS.NonTailPost.of(_, x, meta, nregs, sk, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st3);
    (L3, (vb, (K.bool.and_i(A4 && F4 && C4, M4, K.bool.and_i(A4 && F4, C4, K.bool.and_i(A4, F4, hA4, hF4), hvb), hM4), sx.sk(Hp.Cx.ds(x), T, vb, bd, st, st3, R, hs0, hk03)))))

def sx.let.dec.sp(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf: Bool, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound,
  +st2: Cr.Cir.State, +L2: List<&2, U32>, +vb: Bk.Term,
  +hfa02: {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +hz2: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hlt_st: {Nat.is_lt(Cg.Cg.r.st(ar), nr) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hF02: {SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool},
  +hM02: {SS.MemOk(x, st, st2, L2, bd) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), T, vb, bd) & {SS.Kept(st, st2, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +st3: Cr.Cir.State,
  p: {SS.SameFixed(st2, st3) && I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(st3)) == True{} : Bool} &
    sx.DecP(x, meta, nregs, nr, st2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, sx.Roots(st, os, p_args, rs_caller)}, sp, fs, bd, st3)
) -> SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st3):
  (+hfa23, p2) = p
  (L3, h3) = p2
  sx.let.dec.fin(x, meta, nregs, sk, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2, L2, vb, hfa02, hz2, hlt_st, hdst, hF02, hvb, hM02, L0, hh0, hs, st3, hfa23, L3, h3)

# the dec of the Let's value (non-tail)
def sx.let.dec(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat,
  +nr: Nat, +dst: Nat, +cf: Bool, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound,
  +hrv: {Nat.is_lt(nr, nregs) == True{} : Bool},
  +hlt_st: {Nat.is_lt(Cg.Cg.r.st(ar), nr) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hvm: {sx.VmF(x, meta, st) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  hdec: SE.DecSS(extra),
  +st2: Cr.Cir.State,
  +hfa02: {SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +hz2: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.st(ar))) == True{} : Bool},
  sb: sx.SB(x, meta, nregs, ar, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, st2)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.dec(nr), st2,
       st3 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st3)):
  (+L2, p1) = sb
  (+v1, p2) = p1
  (+vb, p3) = p2
  (+hc, hs) = p3
  +R = sx.Roots(st, os, p_args, rs_caller)
  +RB : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}, R}
  +A = SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}, RB}, sp, fs, [])
  +B = SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)})
  +C = El.Eval.vals(Hp.Cx.ds(x), vb, False{})
  +D = SS.MemOk(x, st, st2, L2, bd)
  +hA = K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, hc)))
  +hB = K.bool.and_r(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, hc)))
  +hC = K.bool.and_r(A && B, C, K.bool.and_l(A && B && C, D, hc))
  +hD = K.bool.and_r(A && B && C, D, hc)
  +vm2 = sx.vm.frame(x, meta, st, st2, hfa02, hvm)
  SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.dec(nr), st2,
    st3 => {SS.SameFixed(st2, st3) && I.ImgOK.agree(x, Lg.St.cells(st2), Lg.St.cells(st3)) == True{} : Bool} &
      sx.DecP(x, meta, nregs, nr, st2, RB, sp, fs, bd, st3),
    st3 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st3),
    +st3 => p => sx.let.dec.sp(x, meta, nregs, sk, ar, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd,
      st2, L2, vb, hfa02, hz2, hlt_st, hdst, hB, hC, hD, L0, hh0, hs, st3, p),
    SE.se.op.dec_one(x, meta, extra, nregs, nr, nr, v1, st2, L2, RB, sp, fs, bd, hrv, hA,
      SE.se.mem_ok_self(x, st, st2, L2, bd, hD), hdec,
      sx.vm.mp(x, meta, st2, vm2), sx.vm.rm(x, meta, st2, vm2), sx.vm.ic(x, meta, st2, vm2)))

# two shapes of a failure post: change the first and the last facts
def sx.c4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +a2: Bool, +d2: Bool,
  +h: {a && b && c && d == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> {a2 == True{} : Bool},
  fd: @+hd: {d == True{} : Bool} -> {d2 == True{} : Bool}) -> {a2 && b && c && d2 == True{} : Bool}:
  +h3 = K.bool.and_l(a && b && c, d, h)
  +hd = K.bool.and_r(a && b && c, d, h)
  +h2 = K.bool.and_l(a && b, c, h3)
  +hc = K.bool.and_r(a && b, c, h3)
  K.bool.and_i(a2 && b && c, d2, K.bool.and_i(a2 && b, c, K.bool.and_i(a2, b, fa(K.bool.and_l(a, b, h2)), K.bool.and_r(a, b, h2)), hc), fd(hd))

def sx.c5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +a2: Bool, +d2: Bool, +e2: Bool,
  +h: {a && b && c && d && e == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> {a2 == True{} : Bool},
  fd: @+hd: {d == True{} : Bool} -> {d2 == True{} : Bool},
  fe: @+he: {e == True{} : Bool} -> {e2 == True{} : Bool}) -> {a2 && b && c && d2 && e2 == True{} : Bool}:
  +h4 = K.bool.and_l(a && b && c && d, e, h)
  +he = K.bool.and_r(a && b && c && d, e, h)
  +h3 = K.bool.and_l(a && b && c, d, h4)
  +hd = K.bool.and_r(a && b && c, d, h4)
  +h2 = K.bool.and_l(a && b, c, h3)
  +hc = K.bool.and_r(a && b, c, h3)
  K.bool.and_i(a2 && b && c && d2, e2, K.bool.and_i(a2 && b && c, d2, K.bool.and_i(a2 && b, c, K.bool.and_i(a2, b, fa(K.bool.and_l(a, b, h2)), K.bool.and_r(a, b, h2)), hc), fd(hd)), fe(he))

def sx.let.bc2.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +L2: List<&2, U32>, +hb: {cfb && loop_in && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(sk, p_args)}, rs_caller}, sp, fs, []) && SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool}) -> SS.NonTailPost.of(2n, x, meta, nregs, sk, ar, nr, dst, cf1 || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  (L2, sx.c5(cfb, loop_in, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(sk, p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), cf1 || cfb, SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, SS.CallTerm(sk, p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb,
    +ha => K.bool.or_r(cf1, cfb, ha), +hd => hd, +he => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, he)))

def sx.let.bc2(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  h2: SS.NonTailPost.of(2n, x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2)) -> SS.NonTailPost.of(2n, x, meta, nregs, sk, ar, nr, dst, cf1 || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  (L2, hb) = h2
  sx.let.bc2.go(x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, L2, hb)

def sx.let.bc3(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  hT: SS.Steps0B(Hp.Cx.ds(x), T, Tb, bd),
  h3: SS.NonTailPost.of(3n, x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2)) -> SS.NonTailPost.of(3n, x, meta, nregs, sk, ar, nr, dst, cf1 || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  (+L2, p1) = h3
  (+hb, hstk) = p1
  (L2, (sx.c4(cfb, U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st2, L2, rs_caller, sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), cf1 || cfb, SS.MemOk(x, st, st2, L2, bd), hb, +ha => K.bool.or_r(cf1, cfb, ha), +he => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, he)),
    SE.se.eval_stuck.of_steps0(Hp.Cx.ds(x), T, Tb, SE.se.steps0.to_steps(Hp.Cx.ds(x), T, Tb, bd, hT), hstk)))

def sx.let.bc4.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +L2: List<&2, U32>, +hb: {cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) && SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []) && SS.MemOk(x, st1, st2, L2, bd) == True{} : Bool}) -> SS.NonTailPost.of(4n, x, meta, nregs, sk, ar, nr, dst, cf1 || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  +ep = sx.prts.eq(st, st1, ar, nr, p_args, hF01, hpl, har)
  (L2, sx.c5(cfb, Bool.not(loop_in), U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))), SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), sp, fs, []), SS.MemOk(x, st1, st2, L2, bd), cf1 || cfb, SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []), SS.MemOk(x, st, st2, L2, bd), hb,
    +ha => K.bool.or_r(cf1, cfb, ha),
    +hd => SE.se.cgh.roots_eq(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, hd,
      Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => List.append(&2, Hp.Rt, z, rs_caller), SS.ParamRts(st1, p_args), SS.ParamRts(st, p_args), ep)),
    +he => SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, he)))

def sx.let.bc4(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  h4: SS.NonTailPost.of(4n, x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2)) -> SS.NonTailPost.of(4n, x, meta, nregs, sk, ar, nr, dst, cf1 || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  (L2, hb) = h4
  sx.let.bc4.go(x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, L2, hb)

def sx.let.bc0(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  hT: SS.Steps0B(Hp.Cx.ds(x), T, Tb, bd), tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  h0: SS.NonTailPost.of(0n, x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2)) -> sx.SB(x, meta, nregs, ar, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  (+L2, p1) = h0
  (+vb, p2) = p1
  (+hb, hsk) = p2
  (hs, hk12) = hsk
  +rtd : Hp.Rt = Hp.Rt{Lg.St.reg(st2, dst), 0n, vb}
  +rt1 : Hp.Rt = Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}
  +rt2 : Hp.Rt = Hp.Rt{Lg.St.reg(st2, nr), 0n, v1}
  +R1 = sx.Roots(st1, os, p_args, rs_caller)
  +R0 = sx.Roots(st, os, p_args, rs_caller)
  +A = SS.CgH(x, meta, nregs, st2, L2, Con{rtd, Con{rt1, R1}}, sp, fs, [])
  +B = SS.FrameBelow(st1, st2, 1n+nr, Con{dst, SS.Scratch(ar)})
  +C = El.Eval.vals(Hp.Cx.ds(x), vb, False{})
  +D = SS.MemOk(x, st1, st2, L2, bd)
  +hA = K.bool.and_l(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, hb)))
  +hB = K.bool.and_r(A, B, K.bool.and_l(A && B, C, K.bool.and_l(A && B && C, D, hb)))
  +hC = K.bool.and_r(A && B, C, K.bool.and_l(A && B && C, D, hb))
  +hDD = K.bool.and_r(A && B && C, D, hb)
  +hsw = SE.se.cgh_rts_swap(x, meta, nregs, st2, L2, Nil{}, rtd, rt1, R1, sp, fs, [], hA)
  +hnh : {K.Has(Con{dst, SS.Scratch(ar)}, nr) == False{} : Bool} =
    K.bool.or_f(Nat.is_eq(dst, nr), K.Has(SS.Scratch(ar), nr), SE.se.nat_ne_of_lt(dst, nr, hdlt),
      SE.se.has_scratch_false(ar, nr, K.bool.or_r(Nat.is_lt(nr, ar), Nat.is_le(Cg.Cg.r.first(ar), nr), har)))
  +enr = SE.se.frame_below.reg(st1, st2, 1n+nr, Con{dst, SS.Scratch(ar)}, nr, hB, sx.nat.lt_succ(nr), hnh)
  +ero = sx.roots.eq(st, st1, ar, nr, os, p_args, rs_caller, hF01, hin, hpl, har)
  +X1 : List<&2, Hp.Rt> = Con{rt1, Con{rtd, R1}}
  +X2 : List<&2, Hp.Rt> = Con{rt2, Con{rtd, R1}}
  +X3 : List<&2, Hp.Rt> = Con{rt2, Con{rtd, R0}}
  +eq : {X1 == X3 : List<&2, Hp.Rt>} = Equal.trans(List<&2, Hp.Rt>, X1, X2, X3,
    Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, v1}, Con{rtd, R1}}, Lg.St.reg(st1, nr), Lg.St.reg(st2, nr),
      Equal.sym(U32, Lg.St.reg(st2, nr), Lg.St.reg(st1, nr), enr)),
    Equal.cong(List<&2, Hp.Rt>, List<&2, Hp.Rt>, z => Con{rt2, Con{rtd, z}}, R1, R0, ero))
  +A2 = SS.CgH(x, meta, nregs, st2, L2, X3, sp, fs, [])
  +hA2 = SE.se.cgh.roots_eq(x, meta, nregs, st2, L2, X1, X3, sp, fs, hsw, eq)
  +F2 = SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(ar)})
  +hF2 = sx.fb.body(st, st1, st2, nr, ar, dst, hF01, hB)
  +M2 = SS.MemOk(x, st, st2, L2, bd)
  +hM2 = SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hD, hDD)
  +kt = SE.se.kept.tail(st1, st2, rt1, R1, hk12)
  +hk12r : {SS.Kept(st1, st2, R0) == True{} : Bool} =
    %ero : {SS.Kept(st1, st2, _) == True{} : Bool}
    kt
  +hk02 = SE.se.kept.trans(x, meta, nregs, st, st1, st2, L0, R0, sp, fs, hh0, hk01, hk12r)
  (L2, (v1, (vb, (K.bool.and_i(A2 && F2 && C, M2, K.bool.and_i(A2 && F2, C, K.bool.and_i(A2, F2, hA2, hF2), hC), hM2),
    sx.sk(Hp.Cx.ds(x), T, vb, bd, st, st2, R0, SE.se.steps0.trans(Hp.Cx.ds(x), T, Tb, vb, bd, hT, hs, tb), hk02)))))

# the body's post, read as an intermediate post of the Let
def sx.let.bc(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  hT: SS.Steps0B(Hp.Cx.ds(x), T, Tb, bd), tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2)) -> sx.MidP.of(code_n, cf1 || cfb, x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, s => sx.SB(x, meta, nregs, ar, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, s), st2):
  match code_n h:
    case 0n h0:
      sx.let.bc0(x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, hT, tb, h0)
    case 1n he:
      he
    case 2n h2:
      sx.let.bc2(x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, h2)
    case 3n h3:
      sx.let.bc3(x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, hT, h3)
    case 4n h4:
      sx.let.bc4(x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, h4)
    case 5n+_ he:
      he

def sx.let.bconv2(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hfa12: {SS.SameFixed(st1, st2) && I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  hT: SS.Steps0B(Hp.Cx.ds(x), T, Tb, bd), tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  pr: {Nat.is_le(nregs, Lg.St.nregs(st2)) == True{} : Bool} & SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2)
) -> sx.MidP(cf1 || cfb, x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, s => sx.SB(x, meta, nregs, ar, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, s), st2):
  (+hn, h2) = pr
  +hfa02 = K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
    SE.se.same_fixed.trans(st, st1, st2,
      K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
      K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12)),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
      K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01),
      K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa12)))
  (K.bool.and_i(SS.SameFixed(st, st2) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), Nat.is_le(nregs, Lg.St.nregs(st2)), hfa02, hn),
    sx.let.bc(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, hT, tb, h2))

def sx.let.bconv(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat,
  +cf1: Bool, +cfb: Bool, +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +Tb: Bk.Term,
  +bd: SS.Bound, +st2: Cr.Cir.State, +L1: List<&2, U32>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hdlt: {Nat.is_lt(dst, nr) == True{} : Bool},
  +L0: List<&2, U32>, +hh0: {SS.CgH(x, meta, nregs, st, L0, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool}, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  hT: SS.Steps0B(Hp.Cx.ds(x), T, Tb, bd), tb: SS.TermBound(Hp.Cx.ds(x), T, bd),
  p: SS.NonTailPost(x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2)
) -> sx.MidP(cf1 || cfb, x, meta, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, s => sx.SB(x, meta, nregs, ar, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, s), st2):
  (+hfa12, hnt) = p
  sx.let.bconv2(x, meta, nregs, sk, ar, nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, T, Tb, bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L0, hh0, hk01, hfa01, hfa12, hT, tb,
    SE.se.nontail_with_nregs(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, Tb, bd, st2, hnt))

def sx.ep.mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +h1: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +h2: {Nat.is_le(nr, nregs) == True{} : Bool},
  +h3: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +h4: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool},
  +h5: {SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +h6: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +h7: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +h8: {SS.EnvOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, es) == True{} : Bool},
  +h9: {SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool}
) -> {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_le(nr, nregs), h1, h2), h3), h4), h5), h6), h7), h8), h9)

def sx.x3.lt_first(+ar: Nat, +w: Nat, +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool}) ->
  {Nat.is_lt(ar, w) == True{} : Bool}:
  SE.se.nat_lt_of_succ_le(ar, w, SE.se.nat_le_trans(1n+ar, 7n+ar, w, SE.se.nat_le_add_l(6n, 1n+ar), hfw))

def sx.x3.erv(+ar: Nat, +nr: Nat, +r: Nat, +w: Nat,
  +hw: {Nat.is_le(nr, w) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool}
) -> {Nat.is_lt(r, w) && (Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r)) == True{} : Bool}:
  K.bool.case(Nat.is_lt(r, ar), {Nat.is_lt(r, w) && (Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r)) == True{} : Bool},
    +ht =>
      K.bool.and_i(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r),
        SE.se.nat_lt_of_succ_le(r, w, SE.se.nat_le_trans(1n+r, ar, w, SE.se.nat_succ_le_of_lt(r, ar, ht),
          SE.se.nat_le_of_lt(ar, w, sx.x3.lt_first(ar, w, hfw)))),
        K.bool.or_l(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r), ht)),
    +hf =>
      +hx : {Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr) == True{} : Bool} =
        (%hf : {Bool.or(_, Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr)) == True{} : Bool}; hv)
      +hlt = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), hx)
      K.bool.and_i(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r),
        SE.se.nat_lt_of_succ_le(r, w, SE.se.nat_le_trans(1n+r, nr, w, SE.se.nat_succ_le_of_lt(r, nr, hlt), hw)),
        K.bool.or_r(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r),
          K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), hx))))

def sx.x3.env_disj(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +w: Nat,
  +hw: {Nat.is_le(nr, w) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool},
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool}
) -> {SE.se.disj_list(SS.EnvItems.regs(es), Con{w, SS.Scratch(ar)}) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      +hv = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, st, L, Lg.St.reg(st, r)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)), SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)))))
      +hr = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)
      +he2 = sx.x3.erv(ar, nr, r, w, hw, hfw, hv)
      +hlt = K.bool.and_l(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), he2)
      +hsc = K.bool.and_r(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), he2)
      K.bool.and_i(Bool.not(K.Has(Con{w, SS.Scratch(ar)}, r)), SE.se.disj_list(SS.EnvItems.regs(rest), Con{w, SS.Scratch(ar)}),
        K.bool.not_f(K.Has(Con{w, SS.Scratch(ar)}, r),
          K.bool.or_f(Nat.is_eq(w, r), K.Has(SS.Scratch(ar), r), SE.se.nat_ne_gt(w, r, hlt), SE.se.has_scratch_false(ar, r, hsc))),
        sx.x3.env_disj(rest, x, meta, ar, nr, st, L, w, hw, hfw, hr))

def sx.x3.env_lt(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hf: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool}
) -> {SE.se.regs_lt(SS.EnvItems.regs(es), nr) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      +hv = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, st, L, Lg.St.reg(st, r)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)), SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)))))
      +hr = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)
      +hlt = K.bool.and_l(Nat.is_lt(r, nr), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), sx.x3.erv(ar, nr, r, nr, SE.se.nat_le_refl(nr), hf, hv))
      K.bool.and_i(Nat.is_lt(r, nr), SE.se.regs_lt(SS.EnvItems.regs(rest), nr), hlt, sx.x3.env_lt(rest, x, meta, ar, nr, st, L, hf, hr))

# the Let's body: its env roots, from the parent's over the value child (se.env_rooted.kept)
def sx.er.child(+es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr: Nat,
  +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +v1: Bk.Term,
  +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(ar)}) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hpl: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +henv: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool},
  +mp: VM.MetaPrimOk(x, meta), +rm1: VM.RefMetaOk(x, meta, Lg.St.cells(st1)),
  +hh0: {SS.CgH(x, meta, nregs, st, L, sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  h: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta)) ->
  sx.ER(Con{SS.EnvItem{nr, True{}, v1}, es}, st1, sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta):
  +R0 = sx.Roots(st, os, p_args, rs_caller)
  +R1 = sx.Roots(st1, os, p_args, rs_caller)
  +c1 = Lg.St.reg(st1, nr)
  +rt1 : Hp.Rt = Hp.Rt{c1, 0n, v1}
  +ero = sx.roots.eq(st, st1, ar, nr, os, p_args, rs_caller, hF01, hin, hpl, hfn)
  +hr = SE.se.cgh.rts(x, meta, nregs, st1, L1, Con{rt1, R1}, sp, fs, [], hA)
  +A = Hp.V.own(x, st1, c1) || Hp.V.img(x, Lg.St.cells(st1), c1)
  +B = Cr.Cir.is_cell(c1, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1))
  +C = SS.V.held.at(x, meta, st1, c1, 0n, v1)
  +D = SS.Rts(R1, x, meta, st1)
  +hheld = K.bool.and_r(A && B, C, K.bool.and_l(A && B && C, D, hr))
  +UI = Hp.V.img(x, Lg.St.cells(st1), Mc.I.lab(Mc.N.unit()))
  +UH = SS.V.held.at(x, meta, st1, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()})
  +UA = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Mc.I.lab(Mc.N.unit())), x, st1, L1)
  +hU = K.bool.and_r(UI, UH, K.bool.and_l(UI && UH, UA, UR.ur.unit(x, meta, nregs, st1, L1, Con{rt1, R1}, sp, fs, hA)))
  (Inl{Inl{SE.se.sub.refl(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c1))}},
    (hheld, SE.se.env_rooted.cons(es, st1, rt1, R1, x, meta,
      (%Equal.sym(List<&2, Hp.Rt>, R1, R0, ero) : SE.se.EnvRooted(es, st1, _, x, meta);
        SE.se.env_rooted.kept(es, x, meta, nregs, st, st1, L, nr, Con{nr, SS.Scratch(ar)}, R0, sp, fs, mp, rm1, hh0, hF01,
          sx.env.dj(es, x, meta, ar, nr, st, L, henv, hfn),
          sx.x3.env_lt(es, x, meta, ar, nr, st, L, hfn, henv), hk01, hU, hag, h)))))

def sx.er.use2(es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, -Rt: Type,
  p: SE.se.EnvRooted(es, st, rs, x, meta) & SE.se.EnvRooted(es, st, rs, x, meta),
  k: SE.se.EnvRooted(es, st, rs, x, meta) -> SE.se.EnvRooted(es, st, rs, x, meta) -> Rt) -> Rt:
  (a, b) = p
  k(a, b)

# the Let's body: its precondition at the state after the value
def sx.let.bpre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +v1: Bk.Term,
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlv: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool}, +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool}, +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool}, +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  hroot2: sx.ER(Con{SS.EnvItem{nr, True{}, v1}, es}, st1, sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta)
) -> {sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, dst, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}) && SE.ExprNamesOk(Hp.Cx.ks(x), body) && SS.LiveVarsOk(Con{SS.EnvItem{nr, True{}, v1}, es}, body, 0n) == True{} : Bool}:
  (_, hrt2) = hroot2
  (_, hbase) = hrt2
  +e : Bk.Term = Bk.Term.Let{q, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hnm = sx.pe.names(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hlt_loop : {Nat.is_lt(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool} =
    SE.se.nat_lt_of_succ_le(Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_trans(1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr,
      SE.se.nat_le_add_l(3n, 1n+Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), har))
  +hlnh : {K.Has(Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) == False{} : Bool} =
    K.bool.or_f(Nat.is_eq(nr, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), K.Has(SS.Scratch(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))),
      SE.se.nat_ne_gt(nr, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hlt_loop), sx.scr.loop(Cg.Cg.ctx.arity(ctx)))
  +eloop = SE.se.frame_below.reg(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx)), hF01, hlt_loop, hlnh)
  +h4 : {SS.LoopOk(loop_in, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st1, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), eloop) :
      {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}
    sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnd = K.bool.and_l(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +hle1 = SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr))
  +h7 : {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), 1n+nr, Con{SS.OwnItem{nr, v1}, os}) == True{} : Bool} =
    K.bool.and_i(SS.RegsNodup(Con{nr, SS.OwnItems.regs(os)}), SS.RegsInRange(Con{nr, SS.OwnItems.regs(os)}, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr),
      K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)), SS.RegsNodup(SS.OwnItems.regs(os)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, hin)), hnd),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr),
        K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, sx.nat.lt_succ(nr)),
        SE.se.regs_in_range_weaken(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, 1n+nr, hle1, hin)))
  +he0 = sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +R1 = sx.Roots(st1, os, p_args, rs_caller)
  +RS2 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, R1}
  +hag01 = K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01)
  +he1 = sx.env.frame(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, st, st1, L, L1, es, RS2, sp, fs, hle1, he0, hF01, hag01, hA,
    sx.env.dj(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, he0, har), hbase)
  +hr : {SS.EnvRegValid(Cg.Cg.ctx.arity(ctx), 1n+nr, nr) == True{} : Bool} =
    K.bool.or_r(Nat.is_lt(nr, Cg.Cg.ctx.arity(ctx)), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, sx.nat.lt_succ(nr)))
  +h8 = SE.se.op.env_ok_cons(x, meta, nregs, Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, v1, st1, L1, es, R1, sp, fs, hr, hC, he1, hA)
  +hEP = sx.ep.mk(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs,
    SE.se.nat_le_succ_r(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, har), h1n, hz1, h4, sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), h7, h8, hA)
  +hPre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, st1, st1, L1, bd), sx.VmF(x, meta, st1), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, st1, st1, L1, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st1)) && U32.is_le(307, Hp.Cx.im(x)), sx.Room(Con{SS.OwnItem{nr, v1}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st1)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st1)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs), Nat.is_le(mrb, nregs), hEP, hmrb), SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), Lg.St.cells(st1), sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), hag01)), sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SE.se.mem_ok_self(x, st, st1, L1, bd, hD)), sx.vm.frame(x, meta, st, st1, hfa01, sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)))
  +hdB = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hDF = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, 1n+nr) && Bool.not(K.Has(SS.OwnItems.regs(Con{SS.OwnItem{nr, v1}, os}), dst)), Bool.not(K.Has(SS.EnvItems.regs(Con{SS.EnvItem{nr, True{}, v1}, es}), dst)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, 1n+nr), Bool.not(K.Has(SS.OwnItems.regs(Con{SS.OwnItem{nr, v1}, os}), dst)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, 1n+nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf))), sx.nat.lt_up(dst, nr, hdB)), K.bool.not_f(Nat.is_eq(nr, dst) || K.Has(SS.OwnItems.regs(os), dst), K.bool.or_f(Nat.is_eq(nr, dst), K.Has(SS.OwnItems.regs(os), dst), SE.se.nat_ne_gt(nr, dst, hdB), K.bool.not_t(K.Has(SS.OwnItems.regs(os), dst), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))))), K.bool.not_f(Nat.is_eq(nr, dst) || K.Has(SS.EnvItems.regs(es), dst), K.bool.or_f(Nat.is_eq(nr, dst), K.Has(SS.EnvItems.regs(es), dst), SE.se.nat_ne_gt(nr, dst, hdB), K.bool.not_t(K.Has(SS.EnvItems.regs(es), dst), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))))
  K.bool.and_i(sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, dst, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}) && SE.ExprNamesOk(Hp.Cx.ks(x), body), SS.LiveVarsOk(Con{SS.EnvItem{nr, True{}, v1}, es}, body, 0n), K.bool.and_i(sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, dst, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}), SE.ExprNamesOk(Hp.Cx.ks(x), body), K.bool.and_i(sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrb, loop_in, st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, dst, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}), hPre, hDF), K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), v), SE.ExprNamesOk(Hp.Cx.ks(x), body), hnm)), hlv)

# the Let's value: its precondition (register nr, at the same state)
def sx.let.vpre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +mrv: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term,
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlv: {SS.LiveVarsOk(es, v, 0n) == True{} : Bool},
  +hmrv: {Nat.is_le(mrv, nregs) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool}
) -> {sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v) && SS.LiveVarsOk(es, v, 0n) == True{} : Bool}:
  +e : Bk.Term = Bk.Term.Let{q, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hnm = sx.pe.names(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho)
  +he0 = sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hroom : {sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) == True{} : Bool} =
    SE.se.nat_le_succ_r(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, nr), sx.pp.room(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  +hPre = K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, st, st, L, bd), sx.VmF(x, meta, st), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, st, st, L, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mrv, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mrv, nregs), sx.ep.up(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep, h1n), hmrv), sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), hroom), sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
  +hDF = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr) && Bool.not(K.Has(SS.OwnItems.regs(os), nr)), Bool.not(K.Has(SS.EnvItems.regs(es), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr), Bool.not(K.Has(SS.OwnItems.regs(os), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), har, sx.nat.lt_succ(nr)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), sx.has.out(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, hin))), K.bool.not_f(K.Has(SS.EnvItems.regs(es), nr), sx.env.nh(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, he0, har)))
  K.bool.and_i(sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v), SS.LiveVarsOk(es, v, 0n), K.bool.and_i(sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), v), K.bool.and_i(sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), hPre, hDF), K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), v), SE.ExprNamesOk(Hp.Cx.ks(x), body), hnm)), hlv)

# the Let's ERoom: twice for the value (under BdShrink(bd, 4 size body)), once for the Let
def sx.let.er3(+L: List<&2, U32>, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +bd: SS.Bound,
  c: SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), b: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)) ->
  SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)):
  XR.xr.eroom.dup(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), c, SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)),
    a1 => a2 => (a1, (a2, b)))

def sx.let.er2(+L: List<&2, U32>, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +bd: SS.Bound,
  her: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)) ->
  SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)):
  XR.xr.eroom.dup(L, Bk.Term.Let{q, v, body}, bd, her, SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{q, v, body}, bd)),
    a => b => sx.let.er3(L, q, v, body, bd,
      PM.pm.eroom.child(L, Bk.Term.Let{q, v, body}, v, bd, Nat.mul(4n, Pg.Term.size(body)), a, XR.xr.sz.two(0n, Pg.Term.size(v), Pg.Term.size(body), N.le_zero(4n))), b))

# the body's ERoom, after the value ran under BdShrink(bd, 4 size body)
def sx.let.erb(+x: Hp.Cx, +st: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +L1: List<&2, U32>,
  +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +bd: SS.Bound,
  her: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd),
  +hDs: {SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) == True{} : Bool}) -> SS.ERoom(L1, body, bd):
  PM.pm.eroom.wk(L1, body, bd, 0n,
    PM.pm.eroom.next(x, st, st1, L, L1, Bk.Term.Let{q, v, body}, body, bd, Nat.mul(4n, Pg.Term.size(body)), 0n, her,
      XR.xr.q.mono(Pg.Term.size(body), Pg.Term.size(Bk.Term.Let{q, v, body}),
        N.le_succ(Pg.Term.size(body), Nat.add(Pg.Term.size(v), Pg.Term.size(body)), N.le_add_l(Pg.Term.size(v), Pg.Term.size(body)))),
      hDs, N.le_refl(Nat.mul(4n, Pg.Term.size(body)))))

# a Pre with three more facts, under a smaller Bound
def sx.pre4.shrink(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +k: Nat, +c: Bk.Term,
  +D: Bool, +N1: Bool, +V: Bool,
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && D && N1 && V == True{} : Bool},
  her: SS.ERoom(L, c, SS.BdShrink(bd, k))
) -> {sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, k)) && D && N1 && V == True{} : Bool}:
  +P = sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd)
  +P2 = sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, k))
  +h3 = K.bool.and_l(P && D && N1, V, hpre)
  +h2 = K.bool.and_l(P && D, N1, h3)
  +hp = K.bool.and_l(P, D, h2)
  K.bool.and_i(P2 && D && N1, V,
    K.bool.and_i(P2 && D, N1,
      K.bool.and_i(P2, D, sx.pre.shrink(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, k, c, hp, her),
        K.bool.and_r(P, D, h2)),
      K.bool.and_r(P && D, N1, h3)),
    K.bool.and_r(P && D && N1, V, hpre))

# a MidP under BdShrink(bd, k) is one under bd (the success part S0 is kept)
def sx.midp.wk.of(code_n: Nat, +c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +k: Nat, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  h: sx.MidP.of(code_n, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, SS.BdShrink(bd, k), S0, st1)
) -> sx.MidP.of(code_n, c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1):
  match code_n:
    case 0n:
      h
    case 1n+p:
      PM.pm.ntp.of(1n+p, x, meta, nregs, self_k, ar, nr, dst, c, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, k, st1, h)

def sx.midp.wk(+c: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +k: Nat, -S0: Cr.Cir.State -> Type, +st1: Cr.Cir.State,
  h: sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, SS.BdShrink(bd, k), S0, st1)
) -> sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1):
  (+hf, ho) = h
  (hf, sx.midp.wk.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(ar))), c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, k, S0, st1, ho))

# a statement run under BdShrink(bd, k), with a MidP post, runs under bd
def sx.let.vwk(+c: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +self_k: List<&2, Word(8n)>, +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +T: Bk.Term, +bd: SS.Bound, +k: Nat, -S0: Cr.Cir.State -> Type, +s1: Cr.Cir.Stmt,
  h: SS.Exec(x, SS.BdShrink(bd, k), R.Funcs(extra), s1, st, st1 => sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, SS.BdShrink(bd, k), S0, st1))
) -> SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1)):
  MRM.mr.exec.shrink(x, bd, k, R.Funcs(extra), s1, st,
    st1 => sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, SS.BdShrink(bd, k), S0, st1),
    st1 => sx.MidP(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, S0, st1),
    +st1 => q => sx.midp.wk(c, x, meta, nregs, self_k, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, k, S0, st1, q), h)

def sx.let.k0n2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +mrv: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +cf1: Bool, +sb: Cr.Cir.Stmt, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlvb: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  tbB: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbC: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hroot: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  +st1: Cr.Cir.State, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool}, +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool}, +L1: List<&2, U32>, +v1: Bk.Term,
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool}, +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool}, +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool}, +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  herB: SS.ERoom(L1, body, bd),
  pr: SS.Steps0B(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd) & SS.Steps0B(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => sx.MidP(cf1 || cfb, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.SB(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, dst, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s), st2)):
  (hTa, hTb) = pr
  +e : Bk.Term = Bk.Term.Let{q, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hdlt = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +heq1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.EnvItems.regs(es), env, he)
  +hvm = sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hoq1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.OwnItems.regs(os), owned, ho)
  SE.se.exec.wk(x, bd, R.Funcs(extra), sb, st1,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, dst, cfb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, st2),
    st2 => sx.MidP(cf1 || cfb, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.SB(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, dst, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s), st2),
    +st2 => p => sx.let.bconv(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf1, cfb, loop_in, st, st1, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, st2, L1, v1, hF01, hD, hin, hpl, har, hdlt, L, sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hk01, hfa01, hTa, tbC, p),
    sx.er.use2(Con{SS.EnvItem{nr, True{}, v1}, es}, st1, sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta, SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), 1n+nr, dst, cfb, ulb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, st2)),
      sx.er.dup(Con{SS.EnvItem{nr, True{}, v1}, es}, st1, sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta,
        sx.er.child(es, x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v1, hF01, har, hin, hpl,
          sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), sx.vm.mp(x, meta, st, hvm), sx.vm.rm(x, meta, st1, sx.vm.frame(x, meta, st, st1, hfa01, hvm)),
          sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hk01, hA, K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01), hroot)),
      ra => rb => ih2(st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd, loop_in, Unit{}, heq1, hoq1,
        sx.let.bpre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), mrb, loop_in, st, st1, L, L1, es, os, p_args, rs_caller, sp, fs, bd, dst, q, v, body, v1,
          hpre, hlvb, hmrb, h1n, hfa01, hz1, hA, hF01, hC, hD, ra),
        SE.se.termbound.step0(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, tbB, hTb), herB, rb)))

def sx.let.k0n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +mrv: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +cf1: Bool, +sb: Cr.Cir.Stmt, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlvb: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  tbA: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbB: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbC: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbD: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hroot: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  herL: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd),
  +st1: Cr.Cir.State, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool}, +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  cv: sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), st1)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => sx.MidP(cf1 || cfb, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.SB(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, dst, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s), st2)):
  (+L1, p1) = cv
  (+v1, p2) = p1
  (+hb, hsk) = p2
  (hs, hk01) = hsk
  +hA = K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb))))
  +hF01 = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb))))
  +hC = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb)))
  +hDs = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb))
  +hD = MRM.mr.mem.wk(x, st, st1, L1, bd, Nat.mul(4n, Pg.Term.size(body)), hDs)
  +hf = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb)
  sx.let.k0n2(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, q, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, s1, cf1, sb, dpb, cfb, ueb, ulb, hntb, ih2, he, ho, hpre, hlvb, hl, h1n, hmrb, tbB, tbC, hroot, st1, hfa01, hz1, L1, v1, hA, hF01, hC, hD, hk01, sx.let.erb(x, st, st1, L, L1, q, v, body, bd, herL, hDs),
    sx.s0.dup(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd,
      (%SE.se.subst.inst(body, SS.EnvItems.terms(es), v1) : SS.Steps0B(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, _, bd);
        sx.let.steps(Hp.Cx.ds(x), q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), v1, El.Term.subst(body, SS.EnvItems.terms(es), 1n), bd, hl, hC, hf, MRM.mr.s0.wk(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), v1, bd, Nat.mul(4n, Pg.Term.size(body)), hs), tbD))))

def sx.let.k0t2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +mrv: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +cf1: Bool, +sb: Cr.Cir.Stmt, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlvb: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  tbB: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbC: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hroot: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  +st1: Cr.Cir.State, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool}, +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool}, +L1: List<&2, U32>, +v1: Bk.Term,
  +hA: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool}, +hF01: {SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool}, +hC: {El.Eval.vals(Hp.Cx.ds(x), v1, False{}) == True{} : Bool}, +hD: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hk01: {SS.Kept(st, st1, sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  herB: SS.ERoom(L1, body, bd),
  pr: SS.Steps0B(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd) & SS.Steps0B(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2)):
  (hTa, hTb) = pr
  +e : Bk.Term = Bk.Term.Let{q, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hdlt = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +heq1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.EnvItems.regs(es), env, he)
  +hvm = sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hoq1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{nr, z}, SS.OwnItems.regs(os), owned, ho)
  SE.se.exec.wk(x, bd, R.Funcs(extra), sb, st1,
    st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), 1n+nr, dst, cfb, ulb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, st2),
    st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2),
    +st2 => p => sx.post.retarget(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, st2, hTa, tbC,
      SE.se.finish_val.tail_compose(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ulb, loop_in, st, st1, L1, p_args, rs_caller, sp, fs, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, hfa01, hD,
        sx.prts.eq(st, st1, Cg.Cg.ctx.arity(ctx), nr, p_args, hF01, hpl, har), st2, p)),
    sx.er.use2(Con{SS.EnvItem{nr, True{}, v1}, es}, st1, sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta, SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), 1n+nr, dst, cfb, ulb, loop_in, st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, st2)),
      sx.er.dup(Con{SS.EnvItem{nr, True{}, v1}, es}, st1, sx.Roots(st1, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller), x, meta,
        sx.er.child(es, x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, st1, L, L1, os, p_args, rs_caller, sp, fs, v1, hF01, har, hin, hpl,
          sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), sx.vm.mp(x, meta, st, hvm), sx.vm.rm(x, meta, st1, sx.vm.frame(x, meta, st, st1, hfa01, hvm)),
          sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hk01, hA, K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa01), hroot)),
      ra => rb => ih2(st1, L1, Con{SS.EnvItem{nr, True{}, v1}, es}, Con{SS.OwnItem{nr, v1}, os}, p_args, rs_caller, sp, fs, bd, loop_in, hfr, heq1, hoq1,
        sx.let.bpre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), mrb, loop_in, st, st1, L, L1, es, os, p_args, rs_caller, sp, fs, bd, dst, q, v, body, v1,
          hpre, hlvb, hmrb, h1n, hfa01, hz1, hA, hF01, hC, hD, ra),
        SE.se.termbound.step0(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd, tbB, hTb), herB, rb)))

def sx.let.k0t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +mrv: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +cf1: Bool, +sb: Cr.Cir.Stmt, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlvb: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  tbA: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbB: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbC: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbD: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hroot: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  herL: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd),
  +st1: Cr.Cir.State, +hfa01: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool}, +hz1: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  cv: sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), st1)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, st1, st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2)):
  (+L1, p1) = cv
  (+v1, p2) = p1
  (+hb, hsk) = p2
  (hs, hk01) = hsk
  +hA = K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb))))
  +hF01 = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb))))
  +hC = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v1, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb)))
  +hDs = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}), SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb))
  +hD = MRM.mr.mem.wk(x, st, st1, L1, bd, Nat.mul(4n, Pg.Term.size(body)), hDs)
  +hf = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, v1}, sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v1, False{}) && SS.MemOk(x, st, st1, L1, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))), El.Quan.fits(q, v1), hb)
  sx.let.k0t2(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, q, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, s1, cf1, sb, dpb, cfb, ueb, ulb, hntb, ih2, hfr, he, ho, hpre, hlvb, hl, h1n, hmrb, tbB, tbC, hroot, st1, hfa01, hz1, L1, v1, hA, hF01, hC, hD, hk01, sx.let.erb(x, st, st1, L, L1, q, v, body, bd, herL, hDs),
    sx.s0.dup(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, El.Term.subst(body, Con{v1, SS.EnvItems.terms(es)}, 0n), bd,
      (%SE.se.subst.inst(body, SS.EnvItems.terms(es), v1) : SS.Steps0B(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, _, bd);
        sx.let.steps(Hp.Cx.ds(x), q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), v1, El.Term.subst(body, SS.EnvItems.terms(es), 1n), bd, hl, hC, hf, MRM.mr.s0.wk(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), v1, bd, Nat.mul(4n, Pg.Term.size(body)), hs), tbD))))

# the Let, not in tail position: value, check, body, then dec of the value
def sx.let.core.n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +mrv: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +cf1: Bool, +sb: Cr.Cir.Stmt, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlvb: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  tbA: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbB: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbC: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbD: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hroot: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  herL: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd),
  hdec: SE.DecSS(extra), hs1: SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => sx.MidP(cf1, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), st1))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1 || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, sb), Mc.M.dec(nr)), st, st3 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st3)):
  +e : Bk.Term = Bk.Term.Let{q, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harn = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hrv = SE.se.nat_lt_of_succ_le(nr, nregs, h1n)
  +hlt_st = SE.se.nat_lt_of_succ_le(Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_trans(1n+Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, SE.se.nat_le_add_l(6n, 1n+Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), har))
  +hdlt = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hvm = sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  sx.mid.seq(cf1 || cfb, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.SB(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, dst, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s),
    Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, sb), Mc.M.dec(nr), st3 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st3), harn,
    sx.mid.seq(cf1, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s),
      s1, sb, st2 => sx.MidP(cf1 || cfb, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.SB(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, dst, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s), st2), harn, hs1,
      +st1 => +hfa => +hz => cv => sx.let.k0n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, q, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, s1, cf1, sb, dpb, cfb, ueb, ulb, hntb, ih2, he, ho, hpre, hlvb, hl, h1n, hmrb, tbA, tbB, tbC, tbD, hroot, herL, st1, hfa, hz, cv),
      sx.mid.flm(cf1, cf1 || cfb, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.SB(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, dst, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s), sx.bool.nor2(cf1, cfb))),
    +st2 => +hfa => +hz => sbv => sx.let.dec(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf1 || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd,
      hrv, hlt_st, hdlt, hvm, L, sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hdec, st2, hfa, hz, sbv),
    sx.seq.fl(cf1 || cfb, False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs,
      Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, sx.bool.nor(cf1 || cfb), s => s))

# the Let in tail position: value, check, then the body in tail position
def sx.let.core.t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +mrv: Nat, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +s1: Cr.Cir.Stmt, +cf1: Bool, +sb: Cr.Cir.Stmt, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{q, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{q, v, body}, 0n) == True{} : Bool},
  +hlvb: {SS.LiveVarsOk(es, body, 1n) == True{} : Bool},
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  tbA: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbB: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbC: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd), tbD: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hroot: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  herL: SS.ERoom(L, Bk.Term.Let{q, v, body}, bd),
  hs1: SS.Exec(x, bd, R.Funcs(extra), s1, st, st1 => sx.MidP(cf1, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), st1))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf1, Cg.Cg.ctx.arity(ctx), s1, sb), st, st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2)):
  +e : Bk.Term = Bk.Term.Let{q, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harn = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  sx.mid.seq(cf1, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s),
    s1, sb, st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2), harn, hs1,
    +st1 => +hfa => +hz => cv => sx.let.k0t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, q, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, s1, cf1, sb, dpb, cfb, ueb, ulb, hntb, ih2, hfr, he, ho, hpre, hlvb, hl, h1n, hmrb, tbA, tbB, tbC, tbD, hroot, herL, st1, hfa, hz, cv),
    sx.seq.fl(cf1, True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, nr, dst, cf1 || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs,
      Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, Bk.Term.Let{q, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, sx.bool.nor2(cf1, cfb), s => s))

def sx.let.kd1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  k: sx.Kit(1n, x, meta, extra, m0, ctx)) -> SE.DecSS(extra):
  (op, _) = k
  (_, r) = op
  (d, _) = r
  d

def sx.let.kd2.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +a: Nat, +b: Nat,
  p: sx.Kit(a, x, meta, extra, m0, ctx) & sx.Kit(b, x, meta, extra, m0, ctx)) -> SE.DecSSs(a, extra) & SE.DecSSs(b, extra):
  (ka, kb) = p
  (sx.kit.decs(a, x, meta, extra, m0, ctx, ka), sx.kit.decs(b, x, meta, extra, m0, ctx, kb))

def sx.let.kd2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +a: Nat, +b: Nat,
  k: sx.Kit(Nat.add(a, b), x, meta, extra, m0, ctx)) -> SE.DecSSs(a, extra) & SE.DecSSs(b, extra):
  sx.let.kd2.go(x, meta, extra, m0, ctx, a, b, sx.kit.split(a, b, x, meta, extra, m0, ctx, k))

def sx.let.kd3(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +a: Nat, +b: Nat,
  k: sx.Kit(1n+Nat.add(a, b), x, meta, extra, m0, ctx)) -> SE.DecSS(extra) & (SE.DecSSs(a, extra) & SE.DecSSs(b, extra)):
  (op, kr) = k
  (_, r) = op
  (d, _) = r
  (d, sx.let.kd2(x, meta, extra, m0, ctx, a, b, kr))

def sx.tb.five.go(+ds: List<&2, Bk.Def>, +t: Bk.Term, +bd: SS.Bound, p: sx.TB4(ds, t, bd)) ->
  SS.TermBound(ds, t, bd) & sx.TB4(ds, t, bd):
  (a, r) = p
  (b, _) = r
  (a, sx.tb.dup4(ds, t, bd, b))

def sx.tb.five(+ds: List<&2, Bk.Def>, +t: Bk.Term, +bd: SS.Bound, tb: SS.TermBound(ds, t, bd)) ->
  SS.TermBound(ds, t, bd) & sx.TB4(ds, t, bd):
  sx.tb.five.go(ds, t, bd, sx.tb.dup4(ds, t, bd, tb))

# the Let's value part (q = Bk.Quan.Q1{}): the value, then its check
def sx.let.val1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q1{}, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, 0n) == True{} : Bool},
  +hvpre: {sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v) && SS.LiveVarsOk(es, v, 0n) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  tbV: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd),
  herV: SS.ERoom(L, v, bd),
  hrootV: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), st, st1 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1)):
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q1{}, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  sx.mid.seq(cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
    sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop()), st1 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1), harg,
    sx.mid.of_nt(cfv, cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, 1n+nr, nr, El.Term.subst(v, SS.EnvItems.terms(es), 0n), s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), sv,
      sx.bool.nor(cfv),
      hst => SE.se.stuck.let_v(Hp.Cx.ds(x), Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), {==}, hst),
      +st1 => h => sx.cv.of(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, cfv, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, hin, hpl, har, st1, h),
      ih1(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, Unit{}, he, ho, hvpre, tbV, herV, hrootV)),
    +st1 => +hfa => +hz => cv => sx.let.chk1(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), st1, hfa, hz, cv),
    sx.mid.flm(cfv, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
      sx.bool.nor2(cfv, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2))))

# the Let's value part (q = Bk.Quan.Q2{}): the value, then its check
def sx.let.val2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool, +mrb: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q2{}, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, 0n) == True{} : Bool},
  +hvpre: {sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), v) && SS.LiveVarsOk(es, v, 0n) == True{} : Bool},
  +h1n: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  tbV: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd),
  herV: SS.ERoom(L, v, bd),
  hrootV: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  hdo: SE.DecSSs(1n+List.length(&2, SS.OwnItem, os), extra), hdp: SE.DecSSs(Cg.Cg.ctx.arity(ctx), extra)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), st, st1 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1)):
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hrv = SE.se.nat_lt_of_succ_le(nr, nregs, h1n)
  +hos = SE.se.owned_ok.weaken(Cg.Cg.ctx.arity(ctx), nr, nregs, os, hnrle, ho0)
  +hvm = sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  sx.mid.seq(cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
    sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop()), st1 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st1), harg,
    sx.mid.of_nt(cfv, cfv, extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, 1n+nr, nr, El.Term.subst(v, SS.EnvItems.terms(es), 0n), s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), sv,
      sx.bool.nor(cfv),
      hst => SE.se.stuck.let_v(Hp.Cx.ds(x), Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), {==}, hst),
      +st1 => h => sx.cv.of(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, cfv, loop_in, st, os, p_args, rs_caller, sp, fs, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, hin, hpl, har, st1, h),
      ih1(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, Unit{}, he, ho, hvpre, tbV, herV, hrootV)),
    +st1 => +hfa => +hz => cv =>
      %ho : SS.Exec(x, bd, R.Funcs(extra), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, _})), st1, st2 => sx.MidP((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s), st2));
      sx.let.chk2(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, bd, cfv, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n),
        hrv, harg, har, hin, hpl, hos, hvm, L, sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hdo, hdp, st1, hfa, hz, cv),
    sx.mid.flm(cfv, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, s),
      sx.bool.nor2(cfv, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2))))

def sx.let.go1n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q1{}, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, 0n) == True{} : Bool},
  tb5: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd) & sx.TB4(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hr2: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta) & sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  her2: SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, bd)),
  kd: sx.Kit(1n, x, meta, extra, m0, ctx)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)) || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb), Mc.M.dec(nr)), st,
       st2 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)) || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2)):
  (tbV0, t4) = tb5
  (tbA, t3) = t4
  (tbB, t2) = t3
  (tbC, tbD) = t2
  (hrV, hrB) = hr2
  (herP, herQ) = her2
  (herV, herL) = herQ
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q1{}, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hmr = sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hmrv = SE.se.nat_le_trans(mrv, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_l(mrv, mrv, mrb, SE.se.nat_le_refl(mrv)), hmr)
  +hmrb = SE.se.nat_le_trans(mrb, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_r(mrb, mrv, mrb, SE.se.nat_le_refl(mrb)), hmr)
  +h1n = SE.se.nat_le_trans(1n+nr, mrv, nregs, hm1, hmrv)
  +hlvs = sx.lvo.let1(es, v, body, 0n, K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q1{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, 0n), hpre))
  +hlvv = K.bool.and_l(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hlvb = K.bool.and_r(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hpreS = sx.pre4.shrink(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nat.mul(4n, Pg.Term.size(body)), v, SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q1{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, 0n), hpre, herP)
  +hvpre = sx.let.vpre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), dst, Bk.Quan.Q1{}, v, body, hpreS, hlvv, hmrv, h1n)
  sx.let.core.n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, Bk.Quan.Q1{}, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), sb, dpb, cfb, ueb, ulb, hntb, ih2, he, ho, hpre, hlvb, {==}, h1n, hmrb, tbA, tbB, tbC, tbD, hrB, herL, sx.let.kd1(x, meta, extra, m0, ctx, kd),
    sx.let.vwk((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, Nat.mul(4n, Pg.Term.size(body)), s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())),
    sx.let.val1(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))),
      ih1, he, ho, hpreS, hvpre, h1n, MRM.mr.tb.shrink(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, Nat.mul(4n, Pg.Term.size(body)), SE.se.tb.let_v(Hp.Cx.ds(x), Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), bd, {==}, tbV0)), herV, hrV)))


def sx.let.go1t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q1{}, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, 0n) == True{} : Bool},
  tb5: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd) & sx.TB4(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hr2: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta) & sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  her2: SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, bd))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)) || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2)):
  (tbV0, t4) = tb5
  (tbA, t3) = t4
  (tbB, t2) = t3
  (tbC, tbD) = t2
  (hrV, hrB) = hr2
  (herP, herQ) = her2
  (herV, herL) = herQ
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q1{}, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hmr = sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hmrv = SE.se.nat_le_trans(mrv, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_l(mrv, mrv, mrb, SE.se.nat_le_refl(mrv)), hmr)
  +hmrb = SE.se.nat_le_trans(mrb, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_r(mrb, mrv, mrb, SE.se.nat_le_refl(mrb)), hmr)
  +h1n = SE.se.nat_le_trans(1n+nr, mrv, nregs, hm1, hmrv)
  +hlvs = sx.lvo.let1(es, v, body, 0n, K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q1{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, 0n), hpre))
  +hlvv = K.bool.and_l(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hlvb = K.bool.and_r(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hpreS = sx.pre4.shrink(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nat.mul(4n, Pg.Term.size(body)), v, SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q1{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, 0n), hpre, herP)
  +hvpre = sx.let.vpre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), dst, Bk.Quan.Q1{}, v, body, hpreS, hlvv, hmrv, h1n)
  sx.let.core.t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, Bk.Quan.Q1{}, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), sb, dpb, cfb, ueb, ulb, hntb, ih2, hfr, he, ho, hpre, hlvb, {==}, h1n, hmrb, tbA, tbB, tbC, tbD, hrB, herL,
    sx.let.vwk((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2)), extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, Nat.mul(4n, Pg.Term.size(body)), s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q1{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())),
    sx.let.val1(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))),
      ih1, he, ho, hpreS, hvpre, h1n, MRM.mr.tb.shrink(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, Nat.mul(4n, Pg.Term.size(body)), SE.se.tb.let_v(Hp.Cx.ds(x), Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), bd, {==}, tbV0)), herV, hrV)))


def sx.let.go2n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q2{}, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, 0n) == True{} : Bool},
  tb5: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd) & sx.TB4(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hr2: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta) & sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  her2: SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, bd)),
  kd: SE.DecSS(extra) & (SE.DecSSs(1n+List.length(&2, SS.OwnItem, os), extra) & SE.DecSSs(Cg.Cg.ctx.arity(ctx), extra))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)) || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb), Mc.M.dec(nr)), st,
       st2 => SE.ExprPost(False{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)) || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2)):
  (tbV0, t4) = tb5
  (tbA, t3) = t4
  (tbB, t2) = t3
  (tbC, tbD) = t2
  (hrV, hrB) = hr2
  (herP, herQ) = her2
  (herV, herL) = herQ
  (hdec, kr) = kd
  (hdo, hdp) = kr
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hmr = sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hmrv = SE.se.nat_le_trans(mrv, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_l(mrv, mrv, mrb, SE.se.nat_le_refl(mrv)), hmr)
  +hmrb = SE.se.nat_le_trans(mrb, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_r(mrb, mrv, mrb, SE.se.nat_le_refl(mrb)), hmr)
  +h1n = SE.se.nat_le_trans(1n+nr, mrv, nregs, hm1, hmrv)
  +hlvs = sx.lvo.let2(es, v, body, 0n, K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q2{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, 0n), hpre))
  +hlvv = K.bool.and_l(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hlvb = K.bool.and_r(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hpreS = sx.pre4.shrink(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nat.mul(4n, Pg.Term.size(body)), v, SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q2{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, 0n), hpre, herP)
  +hvpre = sx.let.vpre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), dst, Bk.Quan.Q2{}, v, body, hpreS, hlvv, hmrv, h1n)
  sx.let.core.n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, Bk.Quan.Q2{}, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), sb, dpb, cfb, ueb, ulb, hntb, ih2, he, ho, hpre, hlvb, {==}, h1n, hmrb, tbA, tbB, tbC, tbD, hrB, herL, hdec,
    sx.let.vwk((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, Nat.mul(4n, Pg.Term.size(body)), s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())),
    sx.let.val2(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))),
      ih1, he, ho, hpreS, hvpre, h1n, MRM.mr.tb.shrink(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, Nat.mul(4n, Pg.Term.size(body)), SE.se.tb.let_v(Hp.Cx.ds(x), Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), bd, {==}, tbV0)), herV, hrV, hdo, hdp)))


def sx.let.go2t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>}, +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q2{}, v, body}) && SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, 0n) == True{} : Bool},
  tb5: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd) & sx.TB4(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd),
  hr2: sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta) & sx.ER(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta),
  her2: SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & (SS.ERoom(L, v, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body)))) & SS.ERoom(L, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, bd)),
  kd: SE.DecSSs(1n+List.length(&2, SS.OwnItem, os), extra) & SE.DecSSs(Cg.Cg.ctx.arity(ctx), extra)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), sb), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), nr, dst, (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)) || cfb, ulb, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, st2)):
  (tbV0, t4) = tb5
  (tbA, t3) = t4
  (tbB, t2) = t3
  (tbC, tbD) = t2
  (hrV, hrB) = hr2
  (herP, herQ) = her2
  (herV, herL) = herQ
  (hdo, hdp) = kd
  +e : Bk.Term = Bk.Term.Let{Bk.Quan.Q2{}, v, body}
  +hpe = sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hdf = sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +har = sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +harg = SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, har, hnrle)
  +ho0 = sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), ho0)
  +hpo = sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpl = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  +hmr = sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hmrv = SE.se.nat_le_trans(mrv, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_l(mrv, mrv, mrb, SE.se.nat_le_refl(mrv)), hmr)
  +hmrb = SE.se.nat_le_trans(mrb, Cg.Cg.nat_max(mrv, mrb), nregs, MR.sxm.max_r(mrb, mrv, mrb, SE.se.nat_le_refl(mrb)), hmr)
  +h1n = SE.se.nat_le_trans(1n+nr, mrv, nregs, hm1, hmrv)
  +hlvs = sx.lvo.let2(es, v, body, 0n, K.bool.and_r(sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q2{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, 0n), hpre))
  +hlvv = K.bool.and_l(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hlvb = K.bool.and_r(SS.LiveVarsOk(es, v, 0n), SS.LiveVarsOk(es, body, 1n), hlvs)
  +hpreS = sx.pre4.shrink(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nat.mul(4n, Pg.Term.size(body)), v, SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Let{Bk.Quan.Q2{}, v, body}), SS.LiveVarsOk(es, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, 0n), hpre, herP)
  +hvpre = sx.let.vpre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrv, mrb), mrv, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), dst, Bk.Quan.Q2{}, v, body, hpreS, hlvv, hmrv, h1n)
  sx.let.core.t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, Bk.Quan.Q2{}, v, body, mrv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())), (cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), sb, dpb, cfb, ueb, ulb, hntb, ih2, hfr, he, ho, hpre, hlvb, {==}, h1n, hmrb, tbA, tbB, tbC, tbD, hrB, herL,
    sx.let.vwk((cfv || U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2)), extra, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, Nat.mul(4n, Pg.Term.size(body)), s => sx.CV(x, meta, nregs, Cg.Cg.ctx.arity(ctx), nr, st, os, p_args, rs_caller, sp, fs, Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))), s), Cg.Cg.seq_if(cfv, Cg.Cg.ctx.arity(ctx), sv, Bool.pick(Cr.Cir.Stmt, U32.is_eq(Mc.Img.quan(Bk.Quan.Q2{}), 2), Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(nr), Mc.F.data())), Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), Con{nr, owned})), Mc.M.nop())),
    sx.let.val2(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, mrb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, Nat.mul(4n, Pg.Term.size(body))),
      ih1, he, ho, hpreS, hvpre, h1n, MRM.mr.tb.shrink(Hp.Cx.ds(x), El.Term.subst(v, SS.EnvItems.terms(es), 0n), bd, Nat.mul(4n, Pg.Term.size(body)), SE.se.tb.let_v(Hp.Cx.ds(x), Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n), bd, {==}, tbV0)), herV, hrV, hdo, hdp)))


def sx.let.top31n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst,
       Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
    sx.let.go1n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, ih1, ih2, hm1, he, ho, hpre,
      sx.tb.five(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, tb), sx.er.dup(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta, hroot), sx.let.er2(L, Bk.Quan.Q1{}, v, body, bd, her), kit(1n))

def sx.let.top2c1n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hntv: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst, Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  match hntv:
    case True{}:
      Unit{}
    case False{}:
      sx.let.top31n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, ih1, ih2, hm1, kit)

def sx.let.top2b1n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  ov: Cg.Cg.Out, ob: Cg.Cg.Out,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, ov),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, ob),
  hm1: MR.sxm.MrE(1n+nr, Some{ov}),
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst, Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, ov, ob)):
  match ov ob:
    case Cg.Cg.Out{+sv, +mrv, +dpv, +cfv, +uev, +ulv, hntv} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}:
      sx.let.top2c1n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, hntv, ih1, ih2, hm1, kit)

def sx.let.top21n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>,
  ih1: sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, m1),
  ih2: sx.MOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, m2),
  hm1: MR.sxm.MrE(1n+nr, m1),
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst,
       Cg.Cg.bind_out(m1, ov => Cg.Cg.bind_out(m2, ob => Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, ov, ob)))):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{ov} None{}:
      Unit{}
    case Some{ov} Some{ob}:
      sx.let.top2b1n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, ov, ob, ih1, ih2, hm1, kit)

def sx.let.top31t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool}
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst,
       Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
    sx.let.go1t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, ih1, ih2, hfr, hm1, he, ho, hpre,
      sx.tb.five(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q1{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, tb), sx.er.dup(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta, hroot), sx.let.er2(L, Bk.Quan.Q1{}, v, body, bd, her))

def sx.let.top2c1t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hntv: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool}
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst, Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  match hntv:
    case True{}:
      Unit{}
    case False{}:
      sx.let.top31t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, ih1, ih2, hm1)

def sx.let.top2b1t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  ov: Cg.Cg.Out, ob: Cg.Cg.Out,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, ov),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, ob),
  hm1: MR.sxm.MrE(1n+nr, Some{ov})
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst, Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, ov, ob)):
  match ov ob:
    case Cg.Cg.Out{+sv, +mrv, +dpv, +cfv, +uev, +ulv, hntv} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}:
      sx.let.top2c1t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, hntv, ih1, ih2, hm1)

def sx.let.top21t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>,
  ih1: sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, m1),
  ih2: sx.MOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, m2),
  hm1: MR.sxm.MrE(1n+nr, m1)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q1{}, v, body}, dst,
       Cg.Cg.bind_out(m1, ov => Cg.Cg.bind_out(m2, ob => Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q1{}, nr, owned, ov, ob)))):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{ov} None{}:
      Unit{}
    case Some{ov} Some{ob}:
      sx.let.top2b1t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, ov, ob, ih1, ih2, hm1)

def sx.let.top32n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst,
       Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
    sx.let.go2n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, ih1, ih2, hm1, he, ho, hpre,
      sx.tb.five(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, tb), sx.er.dup(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta, hroot), sx.let.er2(L, Bk.Quan.Q2{}, v, body, bd, her), sx.let.kd3(x, meta, extra, m0, ctx, 1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), kit(1n+Nat.add(1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)))))

def sx.let.top2c2n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hntv: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst, Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  match hntv:
    case True{}:
      Unit{}
    case False{}:
      sx.let.top32n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, ih1, ih2, hm1, kit)

def sx.let.top2b2n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  ov: Cg.Cg.Out, ob: Cg.Cg.Out,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, ov),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, ob),
  hm1: MR.sxm.MrE(1n+nr, Some{ov}),
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst, Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, ov, ob)):
  match ov ob:
    case Cg.Cg.Out{+sv, +mrv, +dpv, +cfv, +uev, +ulv, hntv} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}:
      sx.let.top2c2n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, hntv, ih1, ih2, hm1, kit)

def sx.let.top22n(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>,
  ih1: sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, m1),
  ih2: sx.MOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, False{}, body, dst, m2),
  hm1: MR.sxm.MrE(1n+nr, m1),
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, False{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst,
       Cg.Cg.bind_out(m1, ov => Cg.Cg.bind_out(m2, ob => Cg.Cg.out.join_let(False{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, ov, ob)))):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{ov} None{}:
      Unit{}
    case Some{ov} Some{ob}:
      sx.let.top2b2n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, ov, ob, ih1, ih2, hm1, kit)

def sx.let.top32t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst,
       Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, False{}}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
    sx.let.go2t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, ih1, ih2, hfr, hm1, he, ho, hpre,
      sx.tb.five(Hp.Cx.ds(x), Bk.Term.Let{Bk.Quan.Q2{}, El.Term.subst(v, SS.EnvItems.terms(es), 0n), El.Term.subst(body, SS.EnvItems.terms(es), 1n)}, bd, tb), sx.er.dup(es, st, sx.Roots(st, os, p_args, rs_caller), x, meta, hroot), sx.let.er2(L, Bk.Quan.Q2{}, v, body, bd, her), sx.let.kd2(x, meta, extra, m0, ctx, 1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), kit(Nat.add(1n+List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)))))

def sx.let.top2c2t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  +sv: Cr.Cir.Stmt, +mrv: Nat, +dpv: U32, +cfv: Bool, +uev: Bool, +ulv: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hntv: Bool,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  +hm1: {Nat.is_le(1n+nr, mrv) == True{} : Bool},
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst, Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, Cg.Cg.Out{sv, mrv, dpv, cfv, uev, ulv, hntv}, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  match hntv:
    case True{}:
      Unit{}
    case False{}:
      sx.let.top32t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, ih1, ih2, hm1, kit)

def sx.let.top2b2t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  ov: Cg.Cg.Out, ob: Cg.Cg.Out,
  ih1: sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, ov),
  ih2: sx.ExprOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, ob),
  hm1: MR.sxm.MrE(1n+nr, Some{ov}),
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst, Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, ov, ob)):
  match ov ob:
    case Cg.Cg.Out{+sv, +mrv, +dpv, +cfv, +uev, +ulv, hntv} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}:
      sx.let.top2c2t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, sv, mrv, dpv, cfv, uev, ulv, sb, mrb, dpb, cfb, ueb, ulb, hntb, hntv, ih1, ih2, hm1, kit)

def sx.let.top22t(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat, +v: Bk.Term, +body: Bk.Term,
  m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>,
  ih1: sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, v, nr, m1),
  ih2: sx.MOk(x, meta, extra, nregs, m0, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, True{}, body, dst, m2),
  hm1: MR.sxm.MrE(1n+nr, m1),
  kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Let{Bk.Quan.Q2{}, v, body}, dst,
       Cg.Cg.bind_out(m1, ov => Cg.Cg.bind_out(m2, ob => Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), Bk.Quan.Q2{}, nr, owned, ov, ob)))):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{ov} None{}:
      Unit{}
    case Some{ov} Some{ob}:
      sx.let.top2b2t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body, ov, ob, ih1, ih2, hm1, kit)

def sx.case.let(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +q: Bk.Quan, +v: Bk.Term, +body: Bk.Term, +dst: Nat, +f: Nat, rec1: sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> sx.Kit(n, x, meta, extra, m0, ctx)
) -> sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Let{q, v, body}, dst,
       Cg.Cg.ebr.live(El.Quan.live(q), _ =>
         Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), ov =>
           Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})), ob =>
             Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob))))):
  match tail q:
    case _ Bk.Quan.Q0{}:
      Unit{}
    case False{} Bk.Quan.Q1{}:
      sx.let.top21n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body,
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{False{}, body, dst})),
        rec1(env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}),
        rec2(Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{False{}, body, dst}),
        MR.sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}), kit)
    case True{} Bk.Quan.Q1{}:
      sx.let.top21t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body,
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{True{}, body, dst})),
        rec1(env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}),
        rec2(Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{True{}, body, dst}),
        MR.sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}))
    case False{} Bk.Quan.Q2{}:
      sx.let.top22n(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body,
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{False{}, body, dst})),
        rec1(env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}),
        rec2(Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{False{}, body, dst}),
        MR.sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}), kit)
    case True{} Bk.Quan.Q2{}:
      sx.let.top22t(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst, v, body,
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
        Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{True{}, body, dst})),
        rec1(env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}),
        rec2(Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{True{}, body, dst}),
        MR.sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}), kit)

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
