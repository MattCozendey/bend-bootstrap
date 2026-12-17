# compiler: the tree theorem — Cg.tree's output follows ST.TreePost
# =================================================================
#
# stm.go proves stm.TaskOk for every node of Cg.tree's recursion, by induction on
# fuel. Each Cg.tree branch is one case def (stm.case.*); the IH for the children
# comes in a Data box (STM.IH). stm.top turns the root into ST.BodyOk.
#
# The semantic invariant of a node (stm.SOk): the node's term t, under the
# environment's terms, walked on the scrutinees' args then the params not yet
# consumed, walks as the def body on all the params.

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

# =============================================================================
# 1. Scrutinee items, names, the node precondition
# =============================================================================

# a scrutinee with the quantity and term of the arg it stands for
type STM.Sc is Data:
  STM.Sc{s: Cg.Cg.Scrut, q: Bk.Quan, v: Bk.Term}

def stm.scs(ss: List<&2, STM.Sc>) -> List<&2, Cg.Cg.Scrut>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{STM.Sc{s, _, _}, rest}:
      Con{s, stm.scs(rest)}

def stm.args(ss: List<&2, STM.Sc>) -> List<&2, El.Arg>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{STM.Sc{_, q, v}, rest}:
      Con{El.Arg{q, v}, stm.args(rest)}

# a cell scrutinee may stand for a dead param (then its term need not be a value);
# every other scrutinee is live and its term is a value
def stm.ScOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  s: Cg.Cg.Scrut, +q: Bk.Quan, +v: Bk.Term) -> Bool:
  match s:
    case Cg.Cg.Scrut.cell{+r}:
      +c = Lg.St.reg(st, r)
      SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, c) &&
        SS.V.held.at(x, meta, st, c, 0n, v) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
        (Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), v, False{}))
    case other:
      SS.ScrutValOk(x, meta, k, nr, st, L, other, v) && El.Quan.live(q)

def stm.ScsOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  ss: List<&2, STM.Sc>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{STM.Sc{s, +q, +v}, rest}:
      stm.ScOk(x, meta, k, nr, st, L, s, q, v) && stm.ScsOk(x, meta, k, nr, st, L, rest)

# the names of a case tree (ExprNamesOk at the leaves, and the labels of the Mat keys)
def stm.NamesOk(+ks: List<&2, List<&2, Word(8n)>>, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, f}:
      stm.NamesOk(ks, f)
    case Bk.Term.Prj{h}:
      stm.NamesOk(ks, h)
    case Bk.Term.Mat{k, h, m}:
      SE.LabOk(ks, k) && stm.NamesOk(ks, h) && stm.NamesOk(ks, m)
    case Bk.Term.Ann{a, _}:
      stm.NamesOk(ks, a)
    case Bk.Term.Let{_, v, b}:
      SE.ExprNamesOk(ks, v) && stm.NamesOk(ks, b)
    case Bk.Term.App{_, f, a}:
      stm.NamesOk(ks, f) && SE.ExprNamesOk(ks, a)
    case other:
      SE.ExprNamesOk(ks, other)

# the Bool facts of a node: the expression precondition (with m0 = the node's own cells),
# the scrutinees, the params consumed so far
def stm.Pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term
) -> Bool:
  SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) &&
    Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) &&
    SS.LiveVarsOk(es, t, 0n) && stm.NamesOk(Hp.Cx.ks(x), t)

# the walk of a node is the walk of the def body
def stm.W(+t: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>, +sbody: Bk.Term) -> Data:
  {El.Eval.walk(t, SS.EnvItems.terms(es), List.append(&2, El.Arg, stm.args(ss), SS.ArgsDrop(next_p, p_args))) ==
   El.Eval.walk(sbody, Nil{}, p_args) : Maybe<Maybe<Bk.Term>>}

# =============================================================================
# 2. What a node promises
# =============================================================================

def stm.SOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} ->
  stm.W(t, es, ss, next_p, p_args, sbody) ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  SS.ERoom(L, t, bd) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2))

def stm.MOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, m: Maybe<&2, Cg.Cg.Out>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, s, mr, ul)

# nat arms: each arm's statement for its term, under the arms' joint mr and ul
def stm.AOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  arms: List<&2, Bk.Term>, stmts: List<&2, Cr.Cir.Stmt>, +mr: Nat, +ul: Bool
) -> Type:
  match arms stmts:
    case Con{+a, ra} Con{+s, rs}:
      stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a, s, mr, ul) &
        stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, ra, rs, mr, ul)
    case _ _:
      Unit

def stm.AMOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +arms: List<&2, Bk.Term>, m: Maybe<&2, Cg.Cg.ArmsOut>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.ArmsOut{+ss, +mr, _, _, _, +ul, _}}:
      stm.AOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arms, ss, mr, ul)

# a match chain on a label cell rlab (id in rlid) and its payload cell rpay: for any
# term t whose Mat chain collects to (arms, miss), the node of t on the label and payload
def stm.ChainOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool
) -> Type:
  @+t:Bk.Term -> {Cg.Cg.collect_mats(t, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats} ->
  @+j:List<&2, Word(8n)> -> @+q1:Bk.Quan -> @+q2:Bk.Quan -> @+pay:Bk.Term ->
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {Lg.St.reg(st, rlid) == Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), j) : U32} ->
  {stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es,
     Con{STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}},
     os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} ->
  stm.W(t, es, Con{STM.Sc{Cg.Cg.Scrut.cell{rlab}, q1, Bk.Term.Lab{j}}, Con{STM.Sc{Cg.Cg.Scrut.cell{rpay}, q2, pay}, ss}},
    next_p, p_args, sbody) ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  SS.ERoom(L, t, bd) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2))

def stm.CMOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat, +rpay: Nat, +rlid: Nat, +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term, m: Maybe<&2, Cg.Cg.Out>
) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, arms, miss, s, mr, ul)

# a task: tree is its term; bind and prj are the Lam / Prj node with the scrutinee pushed back
def stm.TaskOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  task: Cg.Cg.TTask, r: Cg.Cg.TRes
) -> Type:
  match task:
    case Cg.Cg.TTask.tree{+t}:
      stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, Cg.Cg.tres.out(r))
    case Cg.Cg.TTask.nat_arms{+arms}:
      stm.AMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, arms, Cg.Cg.tres.arms(r))
    case Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, _, +arms, +miss}:
      stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, rlab, rpay, rlid, arms, miss, Cg.Cg.tres.out(r))
    case Cg.Cg.TTask.bind{+q, +s, +body}:
      stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{s, scruts}, owned, next_p, nr, Bk.Term.Lam{q, body}, Cg.Cg.tres.out(r))
    case Cg.Cg.TTask.prj{+s, +body}:
      stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{s, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, Cg.Cg.tres.out(r))

# =============================================================================
# 3. Fixed data of a body, and the induction hypothesis
# =============================================================================

# the per-state resources of the expression theorem, for any CgH state of the body
type STM.Kit<+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx> is Data:
  STM.Kit{fn: @+st0:Cr.Cir.State -> @+nregs:Nat -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+sp:U32 ->
    @+fs:List<&2, A.AF> -> @+hh:{SS.CgH(x, meta, nregs, st0, L, rs, sp, fs, []) == True{} : Bool} ->
    SX.sx.Op(x, meta, extra, Lg.St.cells(st0), ctx)}

# the def being compiled, and the kit
type STM.Fx<+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term> is Data:
  STM.Fx{n: List<&2, Word(8n)>, T: Bk.Term, o: Bool,
    hdef: {El.Book.get(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx)) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
    kb: STM.Kit<x, meta, extra, ctx>}

type STM.IH<+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +sbody: Bk.Term, +f: Nat> is Data:
  STM.IH{fn: @+env:List<&2, Nat> -> @+scruts:List<&2, Cg.Cg.Scrut> -> @+owned:List<&2, Nat> -> @+next_p:Nat ->
    @+nr:Nat -> @+task:Cg.Cg.TTask ->
    stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, task,
      Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, task))}

def stm.is_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def stm.is_leaf(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{_, _}:
      False{}
    case Bk.Term.Prj{_}:
      False{}
    case Bk.Term.Mat{_, _, _}:
      False{}
    case Bk.Term.Efq{}:
      False{}
    case Bk.Term.Ann{_, _}:
      False{}
    case Bk.Term.Let{_, _, _}:
      False{}
    case Bk.Term.App{_, _, _}:
      False{}
    case _:
      True{}

# =============================================================================
# 4. The cases (one per Cg.tree branch). All share these parameters:
#    +x +meta +extra +nregs +ctx +sbody +fx +f +env +scruts +owned +next_p +nr, the task's
#    fields, +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
# =============================================================================
def stm.case.nat_arms_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +arm: Bk.Term,
  +rest: List<&2, Bk.Term>,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}})):
  ?TODO

def stm.case.mat_chain_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat,
  +rpay: Nat,
  +rlid: Nat,
  +sm: U32,
  +miss: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss})):
  ?TODO

def stm.case.mat_chain_cons(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rlab: Nat,
  +rpay: Nat,
  +rlid: Nat,
  +sm: U32,
  +aid: U32,
  +body: Bk.Term,
  +rest: List<&2, Cg.Cg.MatArm>,
  +miss: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss})):
  ?TODO

def stm.case.bind_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body})):
  ?TODO

def stm.case.bind_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  ?TODO

def stm.case.bind_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body})):
  ?TODO

def stm.case.bind_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body})):
  ?TODO

def stm.case.bind_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body})):
  ?TODO

# bail
def stm.case.bind_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body})):
  ?TODO

# bail
def stm.case.bind_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  ?TODO

def stm.case.prj_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  ?TODO

def stm.case.prj_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body})):
  ?TODO

def stm.case.prj_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body})):
  ?TODO

# nat switch (peel_nat), Mat chains (con / word / tuple), plain projection
def stm.case.prj_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body})):
  ?TODO

# bail
def stm.case.prj_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  ?TODO

# bail
def stm.case.prj_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body})):
  ?TODO

# bail
def stm.case.prj_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body})):
  ?TODO

def stm.case.lam(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}})):
  ?TODO

def stm.case.prj(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}})):
  ?TODO

def stm.case.mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +mk: List<&2, Word(8n)>,
  +h: Bk.Term,
  +m: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})):
  ?TODO

def stm.case.efq(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}})):
  ?TODO

def stm.case.ann(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +a: Bk.Term,
  +aT: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}})):
  ?TODO

def stm.case.let(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +v: Bk.Term,
  +body: Bk.Term,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}})):
  ?TODO

def stm.case.app_var(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan,
  +fn: Bk.Term,
  +vi: Nat,
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}})):
  ?TODO

# App whose arg is not a Var. Cg.tree's branch for it:
#   one{tbr.bool(scruts empty && next_p == ar,
#     _ => tbr.bool(live aq && takes_term fn, _ => [expr arg into nr; tree fn on scrut cell{nr}, owned nr::owned, 1+nr; seq_bounded],
#                   _ => [tail expr of App{aq, fn, arg}]),
#     _ => None)}
def stm.case.app(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan,
  +fn: Bk.Term,
  +arg: Bk.Term,
  +hnv: {stm.is_var(arg) == False{} : Bool},
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, arg}})):
  ?TODO

# a leaf term (every Term but Lam, Prj, Mat, Efq, Ann, Let, App). Cg.tree's branch:
#   one{tbr.bool(scruts empty && next_p == ar, _ => eres.out(expr(128n, ctx, env, owned, 1+nr, ETask.expr{True, t, nr})), _ => None)}
def stm.case.leaf(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term,
  +hlf: {stm.is_leaf(t) == True{} : Bool},
  +ih: STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t})):
  ?TODO

# =============================================================================
# 5. The induction
# =============================================================================

def stm.go(
  +fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +task: Cg.Cg.TTask
) -> stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, task,
    Cg.Cg.tree(fuel, ctx, env, scruts, owned, next_p, nr, task)):
  match fuel task:
    case 0n Cg.Cg.TTask.tree{_}:
      Unit{}
    case 0n Cg.Cg.TTask.nat_arms{_}:
      Unit{}
    case 0n Cg.Cg.TTask.mat_chain{_, _, _, _, _, _}:
      Unit{}
    case 0n Cg.Cg.TTask.bind{_, _, _}:
      Unit{}
    case 0n Cg.Cg.TTask.prj{_, _}:
      Unit{}
    case 1n+f Cg.Cg.TTask.nat_arms{Nil{}}:
      Unit{}
    case 1n+f Cg.Cg.TTask.nat_arms{Con{+arm, +rest}}:
      stm.case.nat_arms_cons(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, arm, rest, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Nil{}, +miss}:
      stm.case.mat_chain_nil(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rlab, rpay, rlid, sm, miss, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Con{Cg.Cg.MatArm{+aid, +body}, +rest}, +miss}:
      stm.case.mat_chain_cons(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rlab, rpay, rlid, sm, aid, body, rest, miss, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.cell{+r}, +body}:
      stm.case.bind_cell(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      stm.case.bind_nat_rem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sub, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.unit{}, +body}:
      stm.case.bind_unit(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.con_tail{+rt}, +body}:
      stm.case.bind_con_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.word_val{+r, +sh}, +body}:
      stm.case.bind_word_val(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.word_tail{+r, +sh}, +body}:
      stm.case.bind_word_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      stm.case.bind_con_pair(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, rh, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      stm.case.prj_con_pair(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rh, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{+rt}, +body}:
      stm.case.prj_con_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rt, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{+r, +sh}, +body}:
      stm.case.prj_word_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{+r}, +body}:
      stm.case.prj_cell(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      stm.case.prj_nat_rem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sub, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, +body}:
      stm.case.prj_unit(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{+r, +sh}, +body}:
      stm.case.prj_word_val(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sh, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Lam{+q, +body}}:
      stm.case.lam(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Prj{+body}}:
      stm.case.prj(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Mat{+mk, +h, +m}}:
      stm.case.mat(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, mk, h, m, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Efq{}}:
      stm.case.efq(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Ann{+a, +aT}}:
      stm.case.ann(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, a, aT, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Let{+q, +v, +body}}:
      stm.case.let(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, v, body, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Var{+vi}}}:
      stm.case.app_var(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, vi, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ref{+zk}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ann{+za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Let{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Typ{+za}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Min{+za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.All{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lam{+zq, +za}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{zq, za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.App{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Sig{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Tup{+zq, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Prj{+za}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Enu{+zks}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{zks}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lab{+zk}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Mat{+zk, +za, +zb}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{zk, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Efq{}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Eql{+za, +zb, +zc}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rfl{}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rwt{+za, +zb, +zc}}}:
      stm.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Var{+zi}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Var{zi}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Ref{+zk}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Ref{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Typ{+za}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Typ{za}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Min{+za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Min{za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.All{+zq, +za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.All{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Sig{+zq, +za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Sig{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Tup{+zq, +za, +zb}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Tup{zq, za, zb}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Enu{+zks}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Enu{zks}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Lab{+zk}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Lab{zk}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Eql{+za, +zb, +zc}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Eql{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Rfl{}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Rfl{}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Rwt{+za, +zb, +zc}}:
      stm.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Rwt{za, zb, zc}, {==}, STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => stm.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2)})

# =============================================================================
# 6. The root: ST.BodyOk
# =============================================================================

# the root's node facts from BodyOk's premises (open: see INTERFACES "tree" for the gaps)
def stm.top.pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>, +mr: Nat, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hh: {SS.CgH(x, meta, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), st, L,
     List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  +hst: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hloop: {Bool.not(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 0)) || ul == True{} : Bool}
) -> {stm.Pre(x, meta, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), ctx, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), mr, 0n,
       U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 0), st, L, Nil{}, Nil{}, Nil{}, p_args, rs_caller, sp, fs, bd,
       sbody) == True{} : Bool}:
  ?TODO

def stm.top(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.Fx<x, meta, extra, ctx, sbody>,
  +body: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Cg.Cg.TTask.tree{sbody})) ==
    Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>}
) -> ST.BodyOk(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), SE.se.ctx.self_k(ctx),
      Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, body):
  ?TODO
