# compiler: the tree theorem, case prj_cell, Mat branch (tg3.mat): Mat chains on a cell
# =====================================================================================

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
import ./sem_tree_g2.bend as G2
import ./sem_tree_g3.bend as G3
import ./sem_tree_g5s.bend as SG
import ./sem_prims.bend as SP
import ../Machine/routines/copy.bend as CPY

# =============================================================================
# 1. A node statement that runs only when a condition has a given value
# =============================================================================

# SOk (hb = False), and the condition c evaluates to v with is_zero(v) == b
def tg3m.CSOk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +c: Cr.Cir.Expr, +b: Bool, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} ->
  {Bool.pick(Bool, False{}, STM.stm.BindOk(t, ss), STM.stm.HeadOk(t, ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool} ->
  STM.stm.W2(Hp.Cx.ds(x), t, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) ->
  SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  SS.ERoom(L, t, bd) ->
  @+v:U32 -> {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>} -> {U32.is_zero(v) == b : Bool} ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2))

# the condition c evaluates at every state of the node
def tg3m.Ev(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +scruts: List<&2, Cg.Cg.Scrut>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +c: Cr.Cir.Expr
) -> Type:
  @+mr:Nat -> @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+ss:List<&2, STM.STM.Sc> ->
  @+os:List<&2, SS.OwnItem> -> @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 ->
  @+fs:List<&2, A.AF> -> @+bd:SS.Bound -> @+loop_in:Bool ->
  {STM.stm.scs(ss) == scruts : List<&2, Cg.Cg.Scrut>} ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} ->
  &v:U32 -> {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>}

def tg3m.cs_of_sok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +c: Cr.Cir.Expr, +b: Bool, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  h: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, s, mr, ul, False{})
) -> tg3m.CSOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, c, b, s, mr, ul):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her => +v => +hv => +hz =>
    h(st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp, hhd, hw, hrt, htb, hfr, her)

# pick the branch of an if by the value of its condition; the linear facts go to the branch taken
def tg3m.if_pick(z: Bool, +x: Hp.Cx, bd: SS.Bound, +funcs: List<&2, Cr.Cir.Func>, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt,
  +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, -T1: Type, -T2: Type, -T3: Type, -T4: Type, -T5: Type,
  a1: T1, a2: T2, a3: T3, a4: T4, a5: T5,
  h1: T1 -> T2 -> T3 -> T4 -> T5 -> {z == False{} : Bool} -> SS.Exec(x, bd, funcs, s1, st, Q),
  h2: T1 -> T2 -> T3 -> T4 -> T5 -> {z == True{} : Bool} -> SS.Exec(x, bd, funcs, s2, st, Q)) ->
  SS.Exec(x, bd, funcs, Bool.pick(Cr.Cir.Stmt, z, s2, s1), st, Q):
  match z:
    case True{}:
      h2(a1, a2, a3, a4, a5, {==})
    case False{}:
      h1(a1, a2, a3, a4, a5, {==})

# an if node: each branch under its condition value; mr is the max, ul the or
def tg3m.if_sok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +t: Bk.Term, +c: Cr.Cir.Expr, +s1: Cr.Cir.Stmt, +mr1: Nat, +ul1: Bool, +s2: Cr.Cir.Stmt, +mr2: Nat, +ul2: Bool,
  hev: tg3m.Ev(x, meta, nregs, ctx, scruts, next_p, nr, t, c),
  h1: tg3m.CSOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, c, False{}, s1, mr1, ul1),
  h2: tg3m.CSOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, c, True{}, s2, mr2, ul2)
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, Cr.Cir.Stmt.if{c, s1, s2},
    Cg.Cg.nat_max(mr1, mr2), ul1 || ul2, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her =>
    +ar = Cg.Cg.ctx.arity(ctx)
    +A0 = SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs)
    +r1 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st))
    +r2 = U32.is_le(307, Hp.Cx.im(x))
    +r3 = SX.sx.Room(os, ar, rs_caller, nregs, nr)
    +r4 = SS.MemOk(x, st, st, L, bd)
    +r5 = SX.sx.VmF(x, meta, st)
    +r6 = STM.stm.ScsOk(x, meta, ar, nr, st, L, ss)
    +r7 = Nat.is_le(next_p, ar)
    +r8 = SS.LiveVarsOk(es, t, 0n)
    +r9 = STM.stm.NamesOk(Hp.Cx.ks(x), t)
    +r10 = SG.tg5.Sg(t, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(ar, next_p)
    +r11 = STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller))
    +M = Cg.Cg.nat_max(mr1, mr2)
    +hp1 = G2.tg2.sw_pre(A0, Nat.is_le(M, nregs), Nat.is_le(mr1, nregs), r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, hp,
      G2.tg2.imp_max_l(mr1, mr2, nregs))
    +hp2 = G2.tg2.sw_pre(A0, Nat.is_le(M, nregs), Nat.is_le(mr2, nregs), r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, hp,
      G2.tg2.imp_max_r(mr1, mr2, nregs))
    +sk = SE.se.ctx.self_k(ctx)
    +qm = SE.se.ctx.qmask(ctx)
    +U = ul1 || ul2
    ST.st.sig_elim(U32, v => {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
      SS.Exec(x, bd, R.Funcs(extra), Cr.Cir.Stmt.if{c, s1, s2}, st,
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2)),
      hev(M, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e2, hp), +v => +hv =>
      SE.se.exec.if(x, bd, R.Funcs(extra), c, s1, s2, st, v,
        st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2), hv,
        tg3m.if_pick(U32.is_zero(v), x, bd, R.Funcs(extra), s1, s2, st,
          st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
          STM.stm.W2(Hp.Cx.ds(x), t, es, ss, next_p, p_args, sbody, sk),
          SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
          SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd), SS.FRoom(x, rs_caller, fs, bd), SS.ERoom(L, t, bd),
          hw, hrt, htb, hfr, her,
          hw => hrt => htb => hfr => her => +hz => ST.st.exec.wk(x, bd, R.Funcs(extra), s1, st,
            st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul1, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
            st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
            st2 => q => G2.tg2.post_ul(x, meta, nregs, sk, ar, qm, ul1, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2,
              G2.tg2.imp_or_l(ul1, ul2), q),
            h1(st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp1, hhd, hw, hrt, htb, hfr, her, v, hv, hz)),
          hw => hrt => htb => hfr => her => +hz => ST.st.exec.wk(x, bd, R.Funcs(extra), s2, st,
            st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul2, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
            st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2),
            st2 => q => G2.tg2.post_ul(x, meta, nregs, sk, ar, qm, ul2, U, loop_in, st, p_args, rs_caller, sp, fs, bd, st2,
              G2.tg2.imp_or_r(ul1, ul2), q),
            h2(st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, e1, e2, e3, hp2, hhd, hw, hrt, htb, hfr, her, v, hv, hz)))))

# =============================================================================
# 2. The runtime pieces of the Mat branch
# =============================================================================

def tg3m.node(+mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term) -> Bk.Term:
  Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}

# the tuple-and-label test and the chain (Cg.out.tup_mat's statement)
def tg3m.tup_s(+ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, +stup: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  +b = Cg.Cg.bail(ctx, owned)
  Mc.M.if(Mc.M.pair(r),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())),
      Mc.M.do([
        Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))),
        Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))),
        Mc.M.set(2n+nr, Mc.M.f(2n, Mc.M.g(nr))),
        stup]),
      b),
    b)

def tg3m.tag_c(+r: Nat, +tg: U32) -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg))

# the con arm's statement (Cg.out.con_wrap's)
def tg3m.con_s(+r: Nat, +nr: Nat, +sc: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))), sc])

# the word arms' statement (Cg.out.word_wrap's)
def tg3m.word_s(+r: Nat, +nr: Nat, +sn: Cr.Cir.Stmt, +sc: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(0)), sn,
    Mc.M.do([
      Mc.M.set(nr, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
      sc]))

# the head of a scrutinee list, when it is a cell
def tg3m.hd_isc(l: List<&2, Cg.Cg.Scrut>) -> Bool:
  match l:
    case Con{Cg.Cg.Scrut.cell{_}, _}:
      True{}
    case _:
      False{}

def tg3m.hd_r(l: List<&2, Cg.Cg.Scrut>) -> Nat:
  match l:
    case Con{Cg.Cg.Scrut.cell{r}, _}:
      r
    case _:
      0n

def tg3m.hd_no(-G: Type, +a: List<&2, Cg.Cg.Scrut>, +b: List<&2, Cg.Cg.Scrut>,
  +e: {a == b : List<&2, Cg.Cg.Scrut>}, +ha: {tg3m.hd_isc(a) == False{} : Bool}, +hb: {tg3m.hd_isc(b) == True{} : Bool}) -> G:
  K.bool.ff(G, Equal.trans(Bool, False{}, tg3m.hd_isc(b), True{},
    Equal.trans(Bool, False{}, tg3m.hd_isc(a), tg3m.hd_isc(b), Equal.sym(Bool, tg3m.hd_isc(a), False{}, ha),
      Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg3m.hd_isc(z), a, b, e)), hb))

# the head cell scrutinee: a valid register that holds a cell of the heap
def tg3m.hd(+x: Hp.Cx, +meta: Mc.Img.Trie, +k: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  ss: List<&2, STM.STM.Sc>, +r: Nat, +scruts: List<&2, Cg.Cg.Scrut>,
  +hs: {STM.stm.ScsOk(x, meta, k, nr, st, L, ss) == True{} : Bool},
  +e2: {STM.stm.scs(ss) == Con{Cg.Cg.Scrut.cell{r}, scruts} : List<&2, Cg.Cg.Scrut>}) ->
  {SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}:
  match ss:
    case Nil{}:
      tg3m.hd_no({SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}, Nil{}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2, {==}, {==})
    case Con{STM.STM.Sc{Cg.Cg.Scrut.cell{+r0}, +q, +v}, +rest}:
      +er : {r0 == r : Nat} = Equal.cong(List<&2, Cg.Cg.Scrut>, Nat, z => tg3m.hd_r(z),
        Con{Cg.Cg.Scrut.cell{r0}, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2)
      +c = Lg.St.reg(st, r0)
      +a1 = SS.EnvRegValid(k, nr, r0)
      +a2 = Hp.V.in(x, st, L, c)
      +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
      +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
      +a5 = Bool.not(El.Quan.live(q)) || El.Eval.vals(Hp.Cx.ds(x), v, False{})
      +g0 = K.bool.and_l(a1 && a2 && a3 && a4 && a5, STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hs)
      +g1 = K.bool.and_l(a1 && a2 && a3 && a4, a5, g0)
      +g2 = K.bool.and_l(a1 && a2 && a3, a4, g1)
      +g3 = K.bool.and_l(a1 && a2, a3, g2)
      (%er : {SS.EnvRegValid(k, nr, _) && Hp.V.in(x, st, L, Lg.St.reg(st, _)) == True{} : Bool}; g3)
    case Con{STM.STM.Sc{Cg.Cg.Scrut.nat_rem{+a, +b}, +q, +v}, +rest}:
      tg3m.hd_no({SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}, Con{Cg.Cg.Scrut.nat_rem{a, b}, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2, {==}, {==})
    case Con{STM.STM.Sc{Cg.Cg.Scrut.unit{}, +q, +v}, +rest}:
      tg3m.hd_no({SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}, Con{Cg.Cg.Scrut.unit{}, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2, {==}, {==})
    case Con{STM.STM.Sc{Cg.Cg.Scrut.con_tail{+a}, +q, +v}, +rest}:
      tg3m.hd_no({SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}, Con{Cg.Cg.Scrut.con_tail{a}, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2, {==}, {==})
    case Con{STM.STM.Sc{Cg.Cg.Scrut.con_pair{+a, +b}, +q, +v}, +rest}:
      tg3m.hd_no({SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}, Con{Cg.Cg.Scrut.con_pair{a, b}, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2, {==}, {==})
    case Con{STM.STM.Sc{Cg.Cg.Scrut.word_tail{+a, +b}, +q, +v}, +rest}:
      tg3m.hd_no({SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}, Con{Cg.Cg.Scrut.word_tail{a, b}, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2, {==}, {==})
    case Con{STM.STM.Sc{Cg.Cg.Scrut.word_val{+a, +b}, +q, +v}, +rest}:
      tg3m.hd_no({SS.EnvRegValid(k, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) == True{} : Bool}, Con{Cg.Cg.Scrut.word_val{a, b}, STM.stm.scs(rest)}, Con{Cg.Cg.Scrut.cell{r}, scruts}, e2, {==}, {==})

def tg3m.fix_fi(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) -> {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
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
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, h)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  SE.se.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(f1 && f2, f3, g3))

def tg3m.cgh_part(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.Part(x, st, L) == True{} : Bool}:
  +c1 = SS.Room(x, meta, nregs, st, L)
  +c2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +c3 = Hp.Clo(x, st, L)
  +c4 = SS.Rts(rs, x, meta, st)
  +c5 = SS.Frs(fs, x, meta, st, sp)
  +c6 = SS.Chs([], x, meta, st)
  +c7 = SS.Cov(x, st, L, rs, sp, fs, [])
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, hh)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  +g1 = K.bool.and_l(c1, c2, g2)
  K.bool.and_l(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), g1)

# a cell of the heap view is a cell of the state
def tg3m.in_is_cell(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}, +hf: {SS.Fix(x, meta, nregs, st) == True{} : Bool},
  +hi: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +a = Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st))
  +b = U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st))
  +efi = tg3m.fix_fi(x, meta, nregs, st, hf)
  +eim = SE.se.fix_im(x, meta, nregs, st, hf)
  SE.se.dc.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hi,
    +hm =>
      +ho = CPY.cp.part_mem_own(Hp.V.free(st), x, st, L, c, hp, hm)
      K.bool.or_r(a, b, (%efi : {U32.is_le(_, c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}; ho)),
    +hg =>
      +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hg)
      K.bool.or_l(a, b, (%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; h1)))

def tg3m.ev_tag.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term, +r: Nat, +scruts: List<&2, Cg.Cg.Scrut>, +tg: U32,
  +e2: {STM.stm.scs(ss) == Con{Cg.Cg.Scrut.cell{r}, scruts} : List<&2, Cg.Cg.Scrut>},
  np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>
) -> &v:U32 -> {Cr.Cir.eval.in(True{}, tg3m.tag_c(r, tg), st) == Some{v} : Maybe<&2, U32>}:
  match np:
    case STM.STM.NP{STM.STM.PP{STM.STM.EP{+har, +hnr, +hst, +hloop, +hlr, +hpo, +hos, +henv, +hh}, +hmr, +hag, +him, +hrm, +hmem, +hvm}, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      +ar = Cg.Cg.ctx.arity(ctx)
      +RS = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +c = Lg.St.reg(st, r)
      +hd = tg3m.hd(x, meta, ar, nr, st, L, ss, r, scruts, hss, e2)
      +hv = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, st, L, c), hd)
      +hin = K.bool.and_r(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, st, L, c), hd)
      +hlt = SE.se.env_reg_lt(ar, nr, r, hv, har)
      +hle = ST.st.nat_le_trans(nr, nregs, Lg.St.nregs(st), hnr, SE.se.op.cgh_nregs(x, meta, nregs, st, L, RS, sp, fs, hh))
      +hreg = ST.st.reg_some(st, r, SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), hlt, hle))
      +hcell = tg3m.in_is_cell(x, meta, nregs, st, L, c, tg3m.cgh_part(x, meta, nregs, st, L, RS, sp, fs, hh), SE.se.mk.room(x, meta, nregs, st, L, RS, sp, fs, hh), hin)
      +f0 = Hp.Fd(0n, Lg.St.cells(st), c)
      +eg = SP.sp.eval_get(st, r, c, hreg)
      +ef = SP.sp.eval_field(0n, Mc.M.g(r), st, c, eg, hcell)
      +ea = SP.sp.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63), st, f0, 63, ef, {==})
      +ee = SP.sp.eval_op(Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63)), Mc.M.c(tg), st,
        Cr.Cir.op.eval(Cr.Cir.Op.and{}, f0, 63), tg, ea, {==})
      (Cr.Cir.op.eval(Cr.Cir.Op.eq{}, Cr.Cir.op.eval(Cr.Cir.Op.and{}, f0, 63), tg), ee)

# the tag condition evaluates on the head cell scrutinee
def tg3m.ev_tag(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +scruts: List<&2, Cg.Cg.Scrut>, +next_p: Nat, +nr: Nat,
  +r: Nat, +t: Bk.Term, +tg: U32
) -> tg3m.Ev(x, meta, nregs, ctx, Con{Cg.Cg.Scrut.cell{r}, scruts}, next_p, nr, t, tg3m.tag_c(r, tg)):
  +mr => +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +e2 => +hpre =>
    tg3m.ev_tag.go(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t, r, scruts, tg, e2,
      STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t, hpre))

# the tuple path: from the chain on (label, payload) to the node
def tg3m.tup(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +stup: Cr.Cir.Stmt, +mrt: Nat, +ult: Bool,
  hch: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss,
    stup, mrt, ult)
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult, False{}):
  ?TODO

# the con path: a Con cell, its arm on (head, tail)
def tg3m.con(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bcon: Bk.Term,
  +hfc: {Cg.Cg.find_arm(arms, Mc.N.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr,
    bcon, sc, mrc, ulc, False{})
) -> tg3m.CSOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.con()), False{}, tg3m.con_s(r, nr, sc), Cg.Cg.nat_max(mrc, 2n+nr), ulc):
  ?TODO

# the word path: a Word cell, the WNil arm on (), the WCon arm on (bit, tail)
def tg3m.word(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bnil: Bk.Term, +bcon2: Bk.Term,
  +hfn: {Cg.Cg.find_arm(arms, Mc.N.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>},
  +hfw: {Cg.Cg.find_arm(arms, Mc.N.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>},
  +sn: Cr.Cir.Stmt, +mrn: Nat, +uln: Bool, +sc: Cr.Cir.Stmt, +mrc: Nat, +ulc: Bool,
  hn: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr,
    bnil, sn, mrn, uln, False{}),
  hc: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
    owned, next_p, 1n+nr, bcon2, sc, mrc, ulc, False{})
) -> tg3m.CSOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.word()), False{}, tg3m.word_s(r, nr, sn, sc),
    Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), uln || ulc):
  ?TODO

# =============================================================================
# 3. Assembly
# =============================================================================

# the branch with a Con arm
def tg3m.con_b(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bcon: Bk.Term,
  +hfc: {Cg.Cg.find_arm(arms, Mc.N.con()) == Some{bcon} : Maybe<&2, Bk.Term>},
  mt: Maybe<&2, Cg.Cg.Out>,
  ht: STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss, mt),
  mc: Maybe<&2, Cg.Cg.Out>,
  hc: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr,
    bcon, False{}, mc)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.bind_out(mt, otup =>
      Cg.Cg.bind_out(mc, oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc),
        Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))))):
  match mt mc:
    case Some{Cg.Cg.Out{+stup, +mrt, _, _, _, +ult, _}} Some{Cg.Cg.Out{+sc, +mrc, _, _, _, +ulc, _}}:
      tg3m.if_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
        tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.con()),
        tg3m.con_s(r, nr, sc), Cg.Cg.nat_max(mrc, 2n+nr), ulc,
        tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
        tg3m.ev_tag(x, meta, nregs, ctx, scruts, next_p, nr, r, tg3m.node(mk, mh, mm), Mc.T.con()),
        tg3m.con(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
          bcon, hfc, sc, mrc, ulc, hc),
        tg3m.cs_of_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
          tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.con()), True{},
          tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
          tg3m.tup(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
            stup, mrt, ult, ht)))
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}

# the branch with WNil and WCon arms
def tg3m.word_b(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +bnil: Bk.Term, +bcon2: Bk.Term,
  +hfn: {Cg.Cg.find_arm(arms, Mc.N.wnil()) == Some{bnil} : Maybe<&2, Bk.Term>},
  +hfw: {Cg.Cg.find_arm(arms, Mc.N.wcon()) == Some{Bk.Term.Prj{bcon2}} : Maybe<&2, Bk.Term>},
  mt: Maybe<&2, Cg.Cg.Out>,
  ht: STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss, mt),
  mn: Maybe<&2, Cg.Cg.Out>,
  hn: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, bnil, False{}, mn),
  mc: Maybe<&2, Cg.Cg.Out>,
  hc: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
    owned, next_p, 1n+nr, bcon2, False{}, mc)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.bind_out(mt, otup =>
      Cg.Cg.bind_out(mn, on =>
        Cg.Cg.bind_out(mc, oc =>
          Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
            Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))))))):
  match mt mn mc:
    case Some{Cg.Cg.Out{+stup, +mrt, _, _, _, +ult, _}} Some{Cg.Cg.Out{+sn, +mrn, _, _, _, +uln, _}} Some{Cg.Cg.Out{+sc, +mrc, _, _, _, +ulc, _}}:
      tg3m.if_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
        tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.word()),
        tg3m.word_s(r, nr, sn, sc), Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), uln || ulc,
        tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
        tg3m.ev_tag(x, meta, nregs, ctx, scruts, next_p, nr, r, tg3m.node(mk, mh, mm), Mc.T.word()),
        tg3m.word(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
          bnil, bcon2, hfn, hfw, sn, mrn, uln, sc, mrc, ulc, hn, hc),
        tg3m.cs_of_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
          tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.word()), True{},
          tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
          tg3m.tup(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
            stup, mrt, ult, ht)))
    case None{} _ _:
      Unit{}
    case Some{_} None{} _:
      Unit{}
    case Some{_} Some{_} None{}:
      Unit{}

# the branch with neither
def tg3m.none_b(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  mt: Maybe<&2, Cg.Cg.Out>,
  ht: STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss, mt)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.bind_out(mt, otup => Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)})):
  match mt:
    case Some{Cg.Cg.Out{+stup, +mrt, _, _, _, +ult, _}}:
      tg3m.tup(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        stup, mrt, ult, ht)
    case None{}:
      Unit{}

# the IH on the chain task
def tg3m.ih_chain(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +f: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +sm: U32, +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term
) -> STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss,
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, sm, arms, miss}))):
  G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, 3n+nr,
    Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, sm, arms, miss})

# the IH on a tree task
def tg3m.ih_tree(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +f: Nat,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +t: Bk.Term
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, False{},
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t}))):
  G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{t})

# the three arms of Cg.tbr.con_word
def tg3m.cw(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  m1: Maybe<&2, Bk.Term>, m2: Maybe<&2, Bk.Term>, m3: Maybe<&2, Bk.Term>,
  +h1: {Cg.Cg.find_arm(arms, Mc.N.con()) == m1 : Maybe<&2, Bk.Term>},
  +h2: {Cg.Cg.find_arm(arms, Mc.N.wnil()) == m2 : Maybe<&2, Bk.Term>},
  +h3: {Cg.Cg.find_arm(arms, Mc.N.wcon()) == m3 : Maybe<&2, Bk.Term>}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.tbr.con_word(m1, m2, m3,
      bcon =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
          Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
          Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
            oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc),
              Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))),
      bnil => bcon2 =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
          Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
          Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
            Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
              owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
              Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))))),
      _ =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
          Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
          Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))):
  match m1 m2 m3:
    case Some{+bcon} _ _:
      tg3m.con_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, bcon, h1,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 1, arms, miss),
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
        tg3m.ih_tree(x, meta, extra, nregs, ctx, sbody, f, ih, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, bcon))
    case None{} Some{+bnil} Some{Bk.Term.Prj{+bcon2}}:
      tg3m.word_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        bnil, bcon2, h2, h3,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 2, arms, miss),
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})),
        tg3m.ih_tree(x, meta, extra, nregs, ctx, sbody, f, ih, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, bnil),
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
          owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})),
        tg3m.ih_tree(x, meta, extra, nregs, ctx, sbody, f, ih, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
          owned, next_p, 1n+nr, bcon2))
    case None{} None{} _:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} None{}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Var{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Ref{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Ann{_, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Let{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Typ{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Min{_, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.All{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Lam{_, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.App{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Sig{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Tup{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Mat{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Enu{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Lab{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Efq{}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Eql{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Rfl{}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))
    case None{} Some{_} Some{Bk.Term.Rwt{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss))

# collect_mats of the Mat
def tg3m.ms(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  ms: Cg.Cg.Mats,
  +hms: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == ms : Cg.Cg.Mats}
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.tbr.mats(ms, +arms => +miss =>
      Cg.Cg.tbr.con_word(Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()),
        bcon =>
          Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
            Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
            Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
              oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc),
                Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))),
        bnil => bcon2 =>
          Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
            Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
            Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
              Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                  Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))))),
        _ =>
          Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
            Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
            Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)})))):
  match ms:
    case Cg.Cg.Mats{+arms, +miss}:
      tg3m.cw(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, mk, mh, mm, ih, arms, miss, hms,
        Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()), {==}, {==}, {==})

# the case (same statement as G3.tg3.mat)
def tg3m.mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> G3.tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, Bk.Term.Mat{mk, mh, mm}, None{}):
  tg3m.ms(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, mk, mh, mm, ih,
    Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)), {==})
