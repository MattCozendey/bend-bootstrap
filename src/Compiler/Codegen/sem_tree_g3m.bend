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
import ../Machine/header/spec.bend as Hs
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
import ./sem_bit_root.bend as SBR
import ./sem_tree_g2.bend as G2
import ./sem_tree_g3.bend as G3
import ./sem_tree_g5s.bend as SG
import ./sem_prims.bend as SP
import ../Machine/routines/copy.bend as CPY
import ../Machine/routines/out.bend as RO
import ../Machine/routines/unpack.bend as UP
import ../Machine/moves/ret.bend as Ret
import ./sem_vm.bend as VM
import ./sem_tree_g3p.bend as TG3P
import ./sem_tree_g3mc.bend as TG3MC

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
    +r8 = (SS.LiveVarsOk(es, t, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, ss))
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
      +g1 = K.bool.and_l(a1 && a2 && a3 && a4, STM.stm.ScsOk(x, meta, k, nr, st, L, rest), hs)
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

# =============================================================================
# 2b. The tuple-and-label path (tg3m.tup)
# =============================================================================

# the head's Pre conjunct of value facts, cut to the head cell's value
def tg3m.hv0(lv: Bool, v0: Bool, +v2: Bool, +e: Bool, +h: {(lv && (v0 && v2)) || e == True{} : Bool}) -> {v0 || e == True{} : Bool}:
  match lv v0:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} True{}:
      {==}
    case False{} False{}:
      h

# pick the then branch of an if on one Bool
def tg3m.sel1(b: Bool, -P: Cr.Cir.Stmt -> Type, +e: Cr.Cir.Stmt, +t: Cr.Cir.Stmt,
  ht: {b == True{} : Bool} -> P(t), he: P(e)) ->
  P(Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(b)), e, t)):
  match b:
    case True{}:
      ht({==})
    case False{}:
      he

# a term that is a label
def tg3m.lab_of(a: Bk.Term, +h: {RO.out.is_lab(a) == True{} : Bool}, -G: Type,
  k: @+j: List<&2, Word(8n)> -> @+ea: {a == Bk.Term.Lab{j} : Bk.Term} -> G) -> G:
  match a:
    case Bk.Term.Lab{+j}:
      k(j, {==})
    case Bk.Term.Var{+z0}:
      K.bool.ff(G, h)
    case Bk.Term.Ref{+z0}:
      K.bool.ff(G, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.bool.ff(G, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.bool.ff(G, h)
    case Bk.Term.Typ{+z0}:
      K.bool.ff(G, h)
    case Bk.Term.Min{+z0, +z1}:
      K.bool.ff(G, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.bool.ff(G, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.bool.ff(G, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.bool.ff(G, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.bool.ff(G, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.bool.ff(G, h)
    case Bk.Term.Prj{+z0}:
      K.bool.ff(G, h)
    case Bk.Term.Enu{+z0}:
      K.bool.ff(G, h)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.bool.ff(G, h)
    case Bk.Term.Efq{}:
      K.bool.ff(G, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.bool.ff(G, h)
    case Bk.Term.Rfl{}:
      K.bool.ff(G, h)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.bool.ff(G, h)

# a held cell with the label tag: its term is Lab{j}, its field 2 is j's id
def tg3m.lab_kid(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +c2: U32, +a: Bk.Term,
  +mp: VM.MetaPrimOk(x, meta),
  +hh: {SS.V.held.at(x, meta, st, c2, 0n, a) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c2) == 13 : U32},
  -G: Type,
  k: @+j: List<&2, Word(8n)> -> @+ea: {a == Bk.Term.Lab{j} : Bk.Term} ->
    @+hn: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, Lg.St.cells(st), c2)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>} ->
    @+hid: {Hp.Fd(2n, Lg.St.cells(st), c2) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32} -> G) -> G:
  +m = Lg.St.cells(st)
  +g = U32.to_nat(Lg.St.next(st))
  +Sm = VM.StripCells(m)
  +h1 = K.bool.and_l(Hp.V.is(SS.V.tm(g, x, meta, m, c2, 0n), a), Hp.V.rc(g, m, c2, 0n), hh)
  +is0 = VM.vm.v_tm.to_strip_is(g, x, meta, m, c2, 0n, a, mp, h1)
  +e0 = UP.up.v_is_some(Hp.V.tm(g, x, Sm, c2, 0n), a, is0)
  +etg0 : {Hp.Tg(Sm, c2) == 13 : U32} = Equal.trans(U32, Hp.Tg(Sm, c2), Hp.Tg(m, c2), 13, VM.vm.strip_tg(m, c2), etg)
  +h13 : {U32.is_eq(Hp.Tg(Sm, c2), 13) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(Sm, c2), 13, etg0) : {U32.is_eq(_, 13) == True{} : Bool}; {==})
  +hl : {RO.out.is_lab(a) == True{} : Bool} =
    Equal.trans(Bool, RO.out.is_lab(a), U32.is_eq(Hp.Tg(Sm, c2), 13), True{},
      Equal.sym(Bool, U32.is_eq(Hp.Tg(Sm, c2), 13), RO.out.is_lab(a), RO.out.lab_test(x, Sm, g, c2, a, e0)), h13)
  tg3m.lab_of(a, hl, G, +j => +ea =>
    +e1 : {Hp.V.tm(g, x, Sm, c2, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>} =
      (%ea : {Hp.V.tm(g, x, Sm, c2, 0n) == Some{_} : Maybe<&2, Bk.Term>}; e0)
    Ret.rt.tm_lab_info(g, x, Sm, c2, j, e1, G, +hn => +hid =>
      k(j, ea,
        (%VM.vm.strip_fd2(m, c2) : {Hp.V.name(Hp.Cx.ks(x), _) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}; hn),
        (%VM.vm.strip_fd2(m, c2) : {_ == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32}; hid))))

# the label branch: three sets (label, payload, label id), then the chain
def tg3m.tup.kids3(st: Cr.Cir.State,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +stup: Cr.Cir.Stmt, +mrt: Nat, +ult: Bool,
  hch: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss,
    stup, mrt, ult),
  +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrt, 3n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +c: U32,
  +hreg: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, nr) == True{} : Bool},
  +hn: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hmr: {Nat.is_le(Cg.Cg.nat_max(mrt, 3n+nr), nregs) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hR: {STM.stm.RtInB(SX.sx.Roots(st, os, p_args, rs_caller), st, c) || STM.stm.RtInB(SBR.sbr.Rts(), st, c) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hmk: {Hp.V.mask(Lg.St.cells(st), c) == Hs.Tbl.mask(10) : U32},
  +qt: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +ev: {v == Bk.Term.Tup{qt, a, b} : Bk.Term},
  +hqt: {El.Quan.live(qt) == True{} : Bool},
  +h2: {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, a) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
  +h3: {Hp.V.in(x, st, L, Hp.Fd(3n, Lg.St.cells(st), c)) &&
      SS.V.held.at(x, meta, st, Hp.Fd(3n, Lg.St.cells(st), c), 0n, b) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
  +hic2: {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), c)) == True{} : Bool},
  +j: List<&2, Word(8n)>,
  +ea: {a == Bk.Term.Lab{j} : Bk.Term},
  +hnm: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c))) == Some{j} : Maybe<&2, List<&2, Word(8n)>>},
  +hid: {Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32}
) -> SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r))), Mc.M.set(2n+nr, Mc.M.f(2n, Mc.M.g(nr))), stup]), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ult, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +S : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +ar = Cg.Cg.ctx.arity(ctx)
      +sk = SE.se.ctx.self_k(ctx)
      +qm = SE.se.ctx.qmask(ctx)
      +ds = Hp.Cx.ds(x)
      +funcs = R.Funcs(extra)
      +body : Bk.Term = Bk.Term.Mat{mk, mh, mm}
      Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ult, loop_in, S, p_args, rs_caller, sp, fs, bd, st2)
      +mr = Cg.Cg.nat_max(mrt, 3n+nr)
      +c2 = Hp.Fd(2n, cells, c)
      +c3 = Hp.Fd(3n, cells, c)
      +c4 = Hp.Fd(2n, cells, c2)
      +S1 = Lg.St.set(S, nr, c2)
      +S2 = Lg.St.set(S1, 1n+nr, c3)
      +S3 = Lg.St.set(S2, 2n+nr, c4)
      +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
      +ss0 : List<&2, STM.STM.Sc> = Con{sc0, ss2}
      +hnr3 = SE.se.nat_max_le_r(mrt, 3n+nr, nregs, hmr)
      +hmrt = SE.se.nat_max_le_l(mrt, 3n+nr, nregs, hmr)
      +h23 : {Nat.is_le(2n+nr, 3n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(2n+nr, 2n+nr, SE.se.nat_le_refl(2n+nr))
      +h12 : {Nat.is_le(1n+nr, 3n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(1n+nr, 2n+nr, SE.se.nat_le_succ_r(1n+nr, 1n+nr, SE.se.nat_le_refl(1n+nr)))
      +h01 : {Nat.is_le(1n+nr, 2n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(1n+nr, 1n+nr, SE.se.nat_le_refl(1n+nr))
      +hk1lt : {Nat.is_lt(nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, nregs, SE.se.nat_le_trans(1n+nr, 3n+nr, nregs, h12, hnr3))
      +hk2lt : {Nat.is_lt(1n+nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(1n+nr, nregs, SE.se.nat_le_trans(2n+nr, 3n+nr, nregs, h23, hnr3))
      +hk3lt : {Nat.is_lt(2n+nr, nregs) == True{} : Bool} = SE.se.nat_lt_of_succ_le(2n+nr, nregs, hnr3)
      +hltS : {Nat.is_lt(nr, Lg.St.nregs(S)) == True{} : Bool} = SE.se.nat_lt_via(nr, nregs, Lg.St.nregs(S), hk1lt, hn)
      +eN1 = SE.se.tr.st_set_nregs(S, nr, c2)
      +eN2 = SE.se.tr.st_set_nregs(S1, 1n+nr, c3)
      +hltS1 : {Nat.is_lt(1n+nr, Lg.St.nregs(S1)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(S1), Lg.St.nregs(S), eN1) : {Nat.is_lt(1n+nr, _) == True{} : Bool};
          SE.se.nat_lt_via(1n+nr, nregs, Lg.St.nregs(S), hk2lt, hn))
      +hltS1n : {Nat.is_lt(nr, Lg.St.nregs(S1)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(S1), Lg.St.nregs(S), eN1) : {Nat.is_lt(nr, _) == True{} : Bool}; hltS)
      +hltS2 : {Nat.is_lt(2n+nr, Lg.St.nregs(S2)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(S2), Lg.St.nregs(S1), eN2) : {Nat.is_lt(2n+nr, _) == True{} : Bool};
          (%Equal.sym(Nat, Lg.St.nregs(S1), Lg.St.nregs(S), eN1) : {Nat.is_lt(2n+nr, _) == True{} : Bool};
            SE.se.nat_lt_via(2n+nr, nregs, Lg.St.nregs(S), hk3lt, hn)))
      +hltS2n : {Nat.is_lt(nr, Lg.St.nregs(S2)) == True{} : Bool} =
        (%Equal.sym(Nat, Lg.St.nregs(S2), Lg.St.nregs(S1), eN2) : {Nat.is_lt(nr, _) == True{} : Bool}; hltS1n)
      +ev2 = UP.up.eval_field(True{}, 2n, Mc.M.g(r), S, c, hreg, hic)
      +hne_r : {Nat.is_eq(nr, r) == False{} : Bool} = SE.se.nat_ne_gt(nr, r, hrlt)
      +hreg1 : {Lg.Reg(S1, r) == Some{c} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, Lg.Reg(S1, r), Lg.Reg(S, r), Some{c}, UP.up.reg_set_ne(S, nr, c2, r, hltS, hne_r), hreg)
      +hic1 : {Lg.St.is_cell(S1, c) == True{} : Bool} = hic
      +ev3 = UP.up.eval_field(True{}, 3n, Mc.M.g(r), S1, c, hreg1, hic1)
      +hne_s : {Nat.is_eq(1n+nr, nr) == False{} : Bool} = SE.se.nat_ne_gt(1n+nr, nr, SX.sx.nat.lt_succ(nr))
      +hcA : {Lg.St.reg(S2, nr) == c2 : U32} = Equal.trans(U32, Lg.St.reg(S2, nr), Lg.St.reg(S1, nr), c2,
        SE.se.tr.st_set_reg_miss(S1, 1n+nr, nr, c3, hne_s), SE.se.tr.st_set_reg_hit(S, nr, c2, hltS))
      +hcB : {Lg.St.reg(S2, 1n+nr) == c3 : U32} = SE.se.tr.st_set_reg_hit(S1, 1n+nr, c3, hltS1)
      +hregA : {Lg.Reg(S2, nr) == Some{c2} : Maybe<&2, U32>} =
        (%hcA : {Lg.Reg(S2, nr) == Some{_} : Maybe<&2, U32>}; ST.st.reg_some(S2, nr, hltS2n))
      +hic2b : {Lg.St.is_cell(S2, c2) == True{} : Bool} = hic2
      +ev4 = UP.up.eval_field(True{}, 2n, Mc.M.g(nr), S2, c2, hregA, hic2b)
      +hcC : {Lg.St.reg(S3, 2n+nr) == c4 : U32} = SE.se.tr.st_set_reg_hit(S2, 2n+nr, c4, hltS2)
      +F = Cg.Cg.r.first(ar)
      +ltA : {Nat.is_lt(nr, 2n+nr) == True{} : Bool} = SE.se.nat_lt_of_succ_le(nr, 2n+nr, h01)
      +herv1 : {SS.EnvRegValid(ar, 2n+nr, nr) == True{} : Bool} =
        K.bool.or_r(Nat.is_lt(nr, ar), Nat.is_le(F, nr) && Nat.is_lt(nr, 2n+nr), K.bool.and_i(Nat.is_le(F, nr), Nat.is_lt(nr, 2n+nr), har, ltA))
      +herv2 : {SS.EnvRegValid(ar, 2n+nr, 1n+nr) == True{} : Bool} =
        K.bool.or_r(Nat.is_lt(1n+nr, ar), Nat.is_le(F, 1n+nr) && Nat.is_lt(1n+nr, 2n+nr),
          K.bool.and_i(Nat.is_le(F, 1n+nr), Nat.is_lt(1n+nr, 2n+nr), SE.se.nat_le_succ_r(F, nr, har), SX.sx.nat.lt_succ(1n+nr)))
      +fqa = TG3P.tg3p.fq(qt, q2)
      +ss1 : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, fqa, a}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{1n+nr}, q2, b}, ss2}}
      +sc1 = TG3P.tg3p.kid_sc(S, x, meta, ar, 2n+nr, L, nr, c2, 1n+nr, c3, nr, c2, fqa, a, herv1, hcA, h2)
      +sc2 = TG3P.tg3p.kid_sc(S, x, meta, ar, 2n+nr, L, nr, c2, 1n+nr, c3, 1n+nr, c3, q2, b, herv2, hcB, h3)
      hVAB : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, v, False{}) == True{} : Bool} ->
          {(Bool.not(El.Quan.live(fqa)) || El.Eval.vals(ds, a, False{})) && (Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, b, False{})) == True{} : Bool} =
        +hv0 => (
          +hv1 : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, Bk.Term.Tup{qt, a, b}, False{}) == True{} : Bool} =
            (%ev : {Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, _, False{}) == True{} : Bool}; hv0)
          K.bool.and_i(Bool.not(El.Quan.live(fqa)) || El.Eval.vals(ds, a, False{}), Bool.not(El.Quan.live(q2)) || El.Eval.vals(ds, b, False{}),
            TG3P.tg3p.kva(q2, qt, ds, a, b, hqt, hv1), TG3P.tg3p.kvb(q2, qt, ds, a, b, hv1)))
      +P1 = TG3P.tg3p.pre_set(x, meta, nregs, ctx, nr, mr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, nr, c2, SE.se.nat_le_refl(nr), hk1lt, hmr, hpre1)
      +P2 = TG3P.tg3p.pre_set(x, meta, nregs, ctx, 1n+nr, mr, mr, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, 1n+nr, c3, SE.se.nat_le_refl(1n+nr), hk2lt, hmr, P1)
      +len = List.length(&2, El.Arg, p_args)
      +hpl = K.bool.and_l(Nat.is_eq(len, ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo)
      +R0 = SX.sx.Roots(S, os, p_args, rs_caller)
      +R2 = SX.sx.Roots(S2, os, p_args, rs_caller)
      +eR : {R2 == R0 : List<&2, Hp.Rt>} = Equal.trans(List<&2, Hp.Rt>, R2, SX.sx.Roots(S1, os, p_args, rs_caller), R0,
        TG3P.tg3p.roots_set(S1, 1n+nr, c3, ar, nr, os, p_args, rs_caller, har, SE.se.nat_le_succ_r(nr, nr, SE.se.nat_le_refl(nr)), hos, hpl),
        TG3P.tg3p.roots_set(S, nr, c2, ar, nr, os, p_args, rs_caller, har, SE.se.nat_le_refl(nr), hos, hpl))
      +hb2 : {U32.is_zero(U32.and(Hp.V.mask(cells, c), Hp.V.bit(2n))) == False{} : Bool} =
        (%Equal.sym(U32, Hp.V.mask(cells, c), Hs.Tbl.mask(10), hmk) : {U32.is_zero(U32.and(_, Hp.V.bit(2n))) == False{} : Bool}; {==})
      +hb3 : {U32.is_zero(U32.and(Hp.V.mask(cells, c), Hp.V.bit(3n))) == False{} : Bool} =
        (%Equal.sym(U32, Hp.V.mask(cells, c), Hs.Tbl.mask(10), hmk) : {U32.is_zero(U32.and(_, Hp.V.bit(3n))) == False{} : Bool}; {==})
      +hRAB = TG3P.tg3p.kids_rt(S, nr, c, R0, R2, eR, hrc, hb2, hb3, hcA, hcB, hR)
      +hRA = K.bool.and_l(STM.stm.ScRt1(Cg.Cg.Scrut.cell{nr}, S2, R2), STM.stm.ScRt1(Cg.Cg.Scrut.cell{1n+nr}, S2, R2), hRAB)
      +hRB = K.bool.and_r(STM.stm.ScRt1(Cg.Cg.Scrut.cell{nr}, S2, R2), STM.stm.ScRt1(Cg.Cg.Scrut.cell{1n+nr}, S2, R2), hRAB)
      +hpre2 = TG3P.tg3p.prj_pre(x, meta, nregs, ctx, 2n+nr, mr, next_p, loop_in, S2, L, es, Cg.Cg.Scrut.cell{r}, q2, v, ss2, os, p_args,
        rs_caller, sp, fs, bd, body, Cg.Cg.Scrut.cell{nr}, fqa, a, Cg.Cg.Scrut.cell{1n+nr}, q2, b, sc1, sc2, hRA, hRB, hVAB, P2)
      +P3 = TG3P.tg3p.pre_set(x, meta, nregs, ctx, 2n+nr, mr, mrt, next_p, loop_in, S2, L, es, ss1, os, p_args, rs_caller, sp, fs, bd,
        body, 2n+nr, c4, SE.se.nat_le_refl(2n+nr), hk3lt, hmrt, hpre2)
      hER1 = TG3P.tg3p.er_pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, S, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, nr, c2, SE.se.nat_le_refl(nr), hpre1, hER)
      hER2 = TG3P.tg3p.er_pre(x, meta, nregs, ctx, 1n+nr, mr, next_p, loop_in, S1, L, es, ss0, os, p_args, rs_caller, sp, fs, bd,
        Bk.Term.Prj{body}, 1n+nr, c3, SE.se.nat_le_refl(1n+nr), P1, hER1)
      hER3 = TG3P.tg3p.er_pre(x, meta, nregs, ctx, 2n+nr, mr, next_p, loop_in, S2, L, es, ss1, os, p_args, rs_caller, sp, fs, bd,
        body, 2n+nr, c4, SE.se.nat_le_refl(2n+nr), hpre2, hER2)
      +hhd2 = TG3P.tg3p.hd2(q2, qt, STM.stm.AllLive(ss2), SG.tg5.Ef(body, 2n+List.length(&2, STM.STM.Sc, ss2)), hqt, hhd1)
      hw2 = TG3P.tg3p.hw2(q2, x, meta, extra, ctx, sbody, es, ss2, next_p, p_args, body, r, nr, v, qt, a, b, hw1, fx, ev, hqt, hpo, hhd1)
      her1 = TG3P.tg3p.eroom_le(L, Bk.Term.Prj{body}, body, bd,
        SE.se.nat_le_succ_r(Pg.Term.size(body), Pg.Term.size(body), SE.se.nat_le_refl(Pg.Term.size(body))), her)
      +ssJ : List<&2, STM.STM.Sc> = Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, fqa, Bk.Term.Lab{j}}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{1n+nr}, q2, b}, ss2}}
      +hpreJ : {STM.stm.Pre(x, meta, nregs, ctx, 3n+nr, mrt, next_p, loop_in, S3, L, es, ssJ, os, p_args, rs_caller, sp, fs, bd, body) == True{} : Bool} =
        (%ea : {STM.stm.Pre(x, meta, nregs, ctx, 3n+nr, mrt, next_p, loop_in, S3, L, es,
          Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, fqa, _}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{1n+nr}, q2, b}, ss2}}, os, p_args, rs_caller, sp, fs, bd, body) == True{} : Bool}; P3)
      hwJ : STM.stm.W2(ds, body, es, ssJ, next_p, p_args, sbody, sk) =
        (%ea : STM.stm.W2(ds, body, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{nr}, fqa, _}, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{1n+nr}, q2, b}, ss2}}, next_p, p_args, sbody, sk); hw2)
      +hrl : {Lg.St.reg(S3, 2n+nr) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32} = Equal.trans(U32, Lg.St.reg(S3, 2n+nr), c4, Mc.Img.id(Hp.Cx.ks(x), j, 0), hcC, hid)
      +hnmJ : {Hp.V.name(Hp.Cx.ks(x), Mc.Img.id(Hp.Cx.ks(x), j, 0)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>} =
        (%hid : {Hp.V.name(Hp.Cx.ks(x), _) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}; hnm)
      hc = hch(body, hcm, j, fqa, q2, b, S3, L, es, ss2, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, escr2, eown,
        hrl, SX.sx.nat.lt_succ(2n+nr), hnmJ, hhd2, hpreJ, hwJ, hER3, tb, hfr, her1)
      +el = K.nat.is_eq_ok(len, ar, hpl)
      +hlen0 : {Nat.is_le(len, nr) == True{} : Bool} =
        (%Equal.sym(Nat, len, ar, el) : {Nat.is_le(_, nr) == True{} : Bool};
          SE.se.nat_le_trans(ar, F, nr, SE.se.nat_le_add_l(7n, ar), har))
      +hlen1 : {Nat.is_le(len, 1n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(len, nr, hlen0)
      +hlen2 : {Nat.is_le(len, 2n+nr) == True{} : Bool} = SE.se.nat_le_succ_r(len, 1n+nr, hlen1)
      Q3 : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ult, loop_in, S3, p_args, rs_caller, sp, fs, bd, st2)
      +nop : Cr.Cir.Stmt = Cr.Cir.Stmt.nop{}
      E3 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{stup, nop}, S3, Q) =
        ST.st.exec.seq(x, bd, funcs, stup, nop, S3, Q,
          ST.st.exec.wk(x, bd, funcs, stup, S3, Q3, s4 => SS.Exec(x, bd, funcs, nop, s4, Q),
            +s4 => hp => ST.st.exec.nop(x, bd, funcs, s4, Q,
              TG3P.tg3p.post_set(x, meta, nregs, sk, ar, qm, ult, loop_in, S, nr, c2, p_args, rs_caller, sp, fs, bd, s4, hlen0,
                TG3P.tg3p.post_set(x, meta, nregs, sk, ar, qm, ult, loop_in, S1, 1n+nr, c3, p_args, rs_caller, sp, fs, bd, s4, hlen1,
                  TG3P.tg3p.post_set(x, meta, nregs, sk, ar, qm, ult, loop_in, S2, 2n+nr, c4, p_args, rs_caller, sp, fs, bd, s4, hlen2, hp)))),
            hc))
      +set3 : Cr.Cir.Stmt = Mc.M.set(2n+nr, Mc.M.f(2n, Mc.M.g(nr)))
      E2 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{set3, Cr.Cir.Stmt.seq{stup, nop}}, S2, Q) =
        ST.st.exec.seq(x, bd, funcs, set3, Cr.Cir.Stmt.seq{stup, nop}, S2, Q,
          ST.st.exec.set(x, bd, funcs, 2n+nr, Mc.M.f(2n, Mc.M.g(nr)), S2, c4, s => SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{stup, nop}, s, Q),
            ev4, hltS2, E3))
      +set2 : Cr.Cir.Stmt = Mc.M.set(1n+nr, Mc.M.f(3n, Mc.M.g(r)))
      +rest2 : Cr.Cir.Stmt = Cr.Cir.Stmt.seq{set3, Cr.Cir.Stmt.seq{stup, nop}}
      E1 : SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{set2, rest2}, S1, Q) =
        ST.st.exec.seq(x, bd, funcs, set2, rest2, S1, Q,
          ST.st.exec.set(x, bd, funcs, 1n+nr, Mc.M.f(3n, Mc.M.g(r)), S1, c3, s => SS.Exec(x, bd, funcs, rest2, s, Q),
            ev3, hltS1, E2))
      ST.st.exec.seq(x, bd, funcs, Mc.M.set(nr, Mc.M.f(2n, Mc.M.g(r))), Cr.Cir.Stmt.seq{set2, rest2}, S, Q,
        ST.st.exec.set(x, bd, funcs, nr, Mc.M.f(2n, Mc.M.g(r)), S, c2,
          s => SS.Exec(x, bd, funcs, Cr.Cir.Stmt.seq{set2, rest2}, s, Q), ev2, hltS, E1))

# the tuple path at a cell scrutinee: the pair test, the label test, then kids3
def tg3m.tup.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +stup: Cr.Cir.Stmt, +mrt: Nat, +ult: Bool,
  hch: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss,
    stup, mrt, ult),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +q2: Bk.Quan, +v: Bk.Term, +ss2: List<&2, STM.STM.Sc>,
  +escr2: {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>},
  +hpre1: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrt, 3n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd1: {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool},
  hw1: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, next_p, p_args, sbody,
    SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  +np: STM.STM.NP<x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrt, 3n+nr), next_p, loop_in, st, L, es,
    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}>,
  kc: ST.st.Copies(STM.STM.Kit<x, meta, extra, ctx>, 2n)) -> SS.Exec(x, bd, R.Funcs(extra), tg3m.tup_s(ctx, owned, r, nr, stup), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ult, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  match np:
    case STM.STM.NP{pp, +hss, +hnp, +hlv, +hnm, +hsg, +hsr}:
      match pp:
        case STM.STM.PP{ep, +hmr, +hag, +him, +hrm, +hmem, +hvm}:
          match ep:
            case STM.STM.EP{+g1, +g2, +g3, +g4, +g5, +g6, +g7, +g8, +g9}:
              +ar = Cg.Cg.ctx.arity(ctx)
              +funcs = R.Funcs(extra)
              +mr = Cg.Cg.nat_max(mrt, 3n+nr)
              +t : Bk.Term = Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}
              +rs0 : List<&2, Hp.Rt> =
                List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
              +c = Lg.St.reg(st, r)
              +sok = STM.stm.ScOk(x, meta, ar, nr, st, L, Cg.Cg.Scrut.cell{r}, q2, v)
              +hsc = K.bool.and_l(sok, STM.stm.ScsOk(x, meta, ar, nr, st, L, ss2), hss)
              +a1 = SS.EnvRegValid(ar, nr, r)
              +a2 = Hp.V.in(x, st, L, c)
              +a3 = SS.V.held.at(x, meta, st, c, 0n, v)
              +a4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
              +s3 = K.bool.and_l(a1 && a2 && a3, a4, hsc)
              +hall = K.bool.and_r(a1 && a2 && a3, a4, hsc)
              +s2 = K.bool.and_l(a1 && a2, a3, s3)
              +hheld = K.bool.and_r(a1 && a2, a3, s3)
              +hin = K.bool.and_r(a1, a2, s2)
              +herv = K.bool.and_l(a1, a2, s2)
              +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, rs0, sp, fs, g9)
              +hrlt = SE.se.env_reg_lt(ar, nr, r, herv, g1)
              +hlt : {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool} =
                SE.se.nat_lt_via(r, nr, Lg.St.nregs(st), hrlt, SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), g2, hn))
              +hreg = ST.st.reg_some(st, r, hlt)
              +hic = TG3P.tg3p.in_is_cell(x, meta, nregs, st, L, rs0, sp, fs, c, g9, hin)
              +R0 = SX.sx.Roots(st, os, p_args, rs_caller)
              +hR = K.bool.and_l(STM.stm.ScRt1(Cg.Cg.Scrut.cell{r}, st, R0), STM.stm.ScRt(ss2, st, R0), hsr)
              +hrc = K.bool.and_r(Hp.V.is(SS.V.at(x, meta, st, c, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), hheld)
              +mp = SX.sx.vm.mp(x, meta, st, hvm)
              +rm = SX.sx.vm.rm(x, meta, st, hvm)
              +cells = Lg.St.cells(st)
              +Tg = Hp.Tg(cells, c)
              +Qn = Hp.Qn(cells, c)
              +f0 = Hp.Fd(0n, cells, c)
              +gr = Mc.M.g(r)
              +ef0 = UP.up.eval_field(True{}, 0n, gr, st, c, hreg, hic)
              +ea = UP.up.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, gr), Mc.M.c(255), st, f0, 255, ef0, {==})
              +va = Cr.Cir.op.eval(Cr.Cir.Op.and{}, f0, 255)
              +hev = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.f(0n, gr), Mc.M.c(255)), Mc.M.c(U32.or(Mc.T.tup(), 64)), st,
                va, U32.or(Mc.T.tup(), 64), ea, {==})
              Q : Cr.Cir.State -> Type = st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ult, loop_in,
                st, p_args, rs_caller, sp, fs, bd, st2)
              +bst : Cr.Cir.Stmt = Cg.Cg.bail(ctx, owned)
              +kst : Cr.Cir.Stmt = Mc.M.do([
                Mc.M.set(nr, Mc.M.f(2n, gr)),
                Mc.M.set(1n+nr, Mc.M.f(3n, gr)),
                Mc.M.set(2n+nr, Mc.M.f(2n, Mc.M.g(nr))),
                stup])
              +lcond = Mc.M.eq(Mc.M.tag(Mc.M.f(2n, gr)), Mc.M.c(Mc.T.lab()))
              +ist : Cr.Cir.Stmt = Mc.M.if(lcond, kst, bst)
              ST.st.pair_elim(STM.STM.Kit<x, meta, extra, ctx>, ST.st.Copies(STM.STM.Kit<x, meta, extra, ctx>, 1n),
                SS.Exec(x, bd, R.Funcs(extra), tg3m.tup_s(ctx, owned, r, nr, stup), st,
                  st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ult, loop_in,
                    st, p_args, rs_caller, sp, fs, bd, st2)),
                kc, k1 => kr =>
                hb : SS.ERoom(L, t, bd) -> SS.Exec(x, bd, funcs, bst, st, Q) = hx =>
                  STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, owned, loop_in, ult, st, L, es,
                    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, t, eown, hpre1, hx, k1)
                hbi : SS.ERoom(L, t, bd) -> SS.Exec(x, bd, funcs, bst, st, Q) = hx =>
                  STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, mr, next_p, owned, loop_in, ult, st, L, es,
                    Con{STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}, ss2}, os, p_args, rs_caller, sp, fs, bd, t, eown, hpre1, hx, ST.st.copies_one(STM.STM.Kit<x, meta, extra, ctx>, kr))
                ht : SS.ERoom(L, t, bd) -> {U32.is_eq(va, U32.or(Mc.T.tup(), 64)) == True{} : Bool} -> SS.Exec(x, bd, funcs, ist, st, Q) =
                  hy => +e_p =>
                    +e2 : {U32.is_eq(Tg, 10) && U32.is_eq(Qn, 1) == True{} : Bool} =
                      (%RO.out.pair_eq(f0) : {_ == True{} : Bool}; e_p)
                    +e_tg = K.bool.and_l(U32.is_eq(Tg, 10), U32.is_eq(Qn, 1), e2)
                    +e_q1 = K.bool.and_r(U32.is_eq(Tg, 10), U32.is_eq(Qn, 1), e2)
                    +etg : {Tg == 10 : U32} = UP.up.u32_eq_ok(Tg, 10, e_tg)
                    +eqn : {Qn == 1 : U32} = UP.up.u32_eq_ok(Qn, 1, e_q1)
                    +e_q : {U32.is_ne(Qn, 0) == True{} : Bool} = (%Equal.sym(U32, Qn, 1, eqn) : {U32.is_ne(_, 0) == True{} : Bool}; {==})
                    +hmk = TG3P.tg3p.tup_mask(x, meta, st, c, v, mp, hheld, etg)
                    TG3P.tg3p.tup_kids(x, meta, st, L, c, v, mp, rm, hheld, hall, etg, SS.Exec(x, bd, funcs, ist, st, Q),
                      +qt => +a => +b => +ev => +eqq => +h2 => +h3 =>
                        +c2 = Hp.Fd(2n, cells, c)
                        +b1 = Hp.V.in(x, st, L, c2)
                        +b2 = SS.V.held.at(x, meta, st, c2, 0n, a)
                        +b3 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), cells, c2), x, st, L)
                        +h2a = K.bool.and_l(b1 && b2, b3, h2)
                        +hin2 = K.bool.and_l(b1, b2, h2a)
                        +hh2 = K.bool.and_r(b1, b2, h2a)
                        +hic2 = TG3P.tg3p.in_is_cell(x, meta, nregs, st, L, rs0, sp, fs, c2, g9, hin2)
                        +ev2 = UP.up.eval_field(True{}, 2n, gr, st, c, hreg, hic)
                        +et2 = UP.up.eval_tag(True{}, Mc.M.f(2n, gr), st, c2, ev2, hic2)
                        +Tg2 = Hp.Tg(cells, c2)
                        +hev2 = UP.up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, gr)), Mc.M.c(Mc.T.lab()), st, Tg2, Mc.T.lab(), et2, {==})
                        +hqt = TG3P.tg3p.qt_live(qt, Qn, eqq, e_q)
                        hlab : SS.ERoom(L, t, bd) -> {U32.is_eq(Tg2, Mc.T.lab()) == True{} : Bool} -> SS.Exec(x, bd, funcs, kst, st, Q) =
                          hz => +e_l =>
                            +etl : {Tg2 == 13 : U32} = UP.up.u32_eq_ok(Tg2, Mc.T.lab(), e_l)
                            tg3m.lab_kid(x, meta, st, c2, a, mp, hh2, etl, SS.Exec(x, bd, funcs, kst, st, Q),
                              +j => +eal => +hnm2 => +hid =>
                                tg3m.tup.kids3(st, x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm,
                                  arms, miss, hcm, stup, mrt, ult, hch, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown,
                                  q2, v, ss2, escr2, hpre1, hhd1, hw1, hER, tb, hfr, hz, c, hreg, hic, hrlt, hn, hmr, g1, g6, g7,
                                  STM.stm.rtinb_tup2(STM.stm.RtInB(R0, st, c), R0, st, c, v, x, meta, nregs, L, rs0, sp, fs, g9, hheld,
                                    (%Equal.sym(Bk.Term, v, Bk.Term.Tup{qt, a, b}, ev) : {STM.stm.is_tup(_) == True{} : Bool}; {==}), {==}, hR), hrc, hmk,
                                  qt, a, b, ev, hqt, h2, h3, hic2, j, eal, hnm2, hid))
                        TG3P.tg3p.er_dup(L, t, bd, hy, SS.Exec(x, bd, funcs, ist, st, Q),
                          herC => herD => SE.se.exec.if(x, bd, funcs, lcond, kst, bst, st,
                            Bool.to_u32(U32.is_eq(Tg2, Mc.T.lab())), Q, hev2,
                            tg3m.sel1(U32.is_eq(Tg2, Mc.T.lab()), z => SS.Exec(x, bd, funcs, z, st, Q), bst, kst, hlab(herC), hbi(herD)))))
                +pcond = Mc.M.pair(r)
                TG3P.tg3p.er_dup(L, t, bd, her, SS.Exec(x, bd, funcs, Mc.M.if(pcond, ist, bst), st, Q),
                  herA => herB => SE.se.exec.if(x, bd, funcs, pcond, ist, bst, st,
                    Bool.to_u32(U32.is_eq(va, U32.or(Mc.T.tup(), 64))), Q, hev,
                    tg3m.sel1(U32.is_eq(va, U32.or(Mc.T.tup(), 64)), z => SS.Exec(x, bd, funcs, z, st, Q), bst, ist, ht(herA), hb(herB)))))

# the tuple path: split the scrutinee list, then tup.fin
def tg3m.tup.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  +stup: Cr.Cir.Stmt, +mrt: Nat, +ult: Bool,
  hch: STM.stm.ChainOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss,
    stup, mrt, ult),
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +eenv: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +eown: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +ss: List<&2, STM.STM.Sc>,
  +hpre: {STM.stm.Pre(x, meta, nregs, ctx, nr, Cg.Cg.nat_max(mrt, 3n+nr), next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd,
    Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}) == True{} : Bool},
  +hhd: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, ss), STM.stm.HeadOk(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, ss)) ||
    SG.tg5.Ef(Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, List.length(&2, STM.STM.Sc, ss)) == True{} : Bool},
  hw: STM.stm.W2(Hp.Cx.ds(x), Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, es, ss, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)),
  hER: SX.sx.ER(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  her: SS.ERoom(L, Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}, bd),
  shp: TG3P.tg3p.Sh(ss, Cg.Cg.Scrut.cell{r}, scruts),
  kc: ST.st.Copies(STM.STM.Kit<x, meta, extra, ctx>, 2n)) -> SS.Exec(x, bd, R.Funcs(extra), tg3m.tup_s(ctx, owned, r, nr, stup), st,
    st2 => ST.TreePost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ult, loop_in,
      st, p_args, rs_caller, sp, fs, bd, st2)):
  (+q2, r1) = shp
  (+v, r2) = r1
  (+ss2, r3) = r2
  (+ess, +escr2) = r3
  +mr = Cg.Cg.nat_max(mrt, 3n+nr)
  +sc0 : STM.STM.Sc = STM.STM.Sc{Cg.Cg.Scrut.cell{r}, q2, v}
  +t : Bk.Term = Bk.Term.Prj{Bk.Term.Mat{mk, mh, mm}}
  +hpre1 : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool} =
    (%ess : {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, _, os, p_args, rs_caller, sp, fs, bd, t) == True{} : Bool}; hpre)
  +hhd1 : {(El.Quan.live(q2) && STM.stm.AllLive(ss2)) || SG.tg5.Ef(Bk.Term.Mat{mk, mh, mm}, 2n+List.length(&2, STM.STM.Sc, ss2)) == True{} : Bool} =
    (%ess : {Bool.pick(Bool, False{}, STM.stm.BindOk(t, _), STM.stm.HeadOk(t, _)) || SG.tg5.Ef(t, List.length(&2, STM.STM.Sc, _)) == True{} : Bool}; hhd)
  hw1 : STM.stm.W2(Hp.Cx.ds(x), t, es, Con{sc0, ss2}, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)) =
    (%ess : STM.stm.W2(Hp.Cx.ds(x), t, es, _, next_p, p_args, sbody, SE.se.ctx.self_k(ctx)); hw)
  tg3m.tup.fin(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, stup, mrt, ult,
    hch, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, q2, v, ss2, escr2, hpre1, hhd1, hw1, hER, tb, hfr, her,
    STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, Con{sc0, ss2}, os, p_args, rs_caller, sp, fs, bd, t, hpre1), kc)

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
    stup, mrt, ult),
  kc: ST.st.Copies(STM.STM.Kit<x, meta, extra, ctx>, 2n)) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => hER => tb => hfr => her =>
    tg3m.tup.go(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, stup, mrt, ult,
      hch, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, eenv, eown, ss, hpre, hhd, hw, hER, tb, hfr, her,
      TG3P.tg3p.sh(ss, Cg.Cg.Scrut.cell{r}, scruts, escr), kc)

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
    bcon, sc, mrc, ulc, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> tg3m.CSOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.con()), False{}, tg3m.con_s(r, nr, sc), Cg.Cg.nat_max(mrc, 2n+nr), ulc):
  TG3MC.tg3mc.con(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm, bcon, hfc,
    sc, mrc, ulc, hc, kb)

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
    owned, next_p, 1n+nr, bcon2, sc, mrc, ulc, False{}),
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> tg3m.CSOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.word()), False{}, tg3m.word_s(r, nr, sn, sc),
    Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), uln || ulc):
  TG3MC.tg3mc.word(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
    bnil, bcon2, hfn, hfw, sn, mrn, uln, sc, mrc, ulc, hn, hc, kb)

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
    bcon, False{}, mc),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.bind_out(mt, otup =>
      Cg.Cg.bind_out(mc, oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc),
        Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))))):
  match mt mc:
    case Some{Cg.Cg.Out{+stup, +mrt, _, _, _, +ult, _}} Some{Cg.Cg.Out{+sc, +mrc, _, _, _, +ulc, _}}:
      ST.st.pair_elim(STM.STM.Kit<x, meta, extra, ctx>, ST.st.Copies(STM.STM.Kit<x, meta, extra, ctx>, 2n),
        STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
          tg3m.node(mk, mh, mm), Cr.Cir.Stmt.if{tg3m.tag_c(r, Mc.T.con()), tg3m.con_s(r, nr, sc), tg3m.tup_s(ctx, owned, r, nr, stup)},
          Cg.Cg.nat_max(Cg.Cg.nat_max(mrc, 2n+nr), Cg.Cg.nat_max(mrt, 3n+nr)), (ulc) || ult, False{}),
        STM.stm.kl.kits(x, meta, extra, ctx, 3n, kb), k1 => kc =>
        tg3m.if_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
          tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.con()),
          tg3m.con_s(r, nr, sc), Cg.Cg.nat_max(mrc, 2n+nr), ulc,
          tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
          tg3m.ev_tag(x, meta, nregs, ctx, scruts, next_p, nr, r, tg3m.node(mk, mh, mm), Mc.T.con()),
          tg3m.con(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
            bcon, hfc, sc, mrc, ulc, hc, k1),
          tg3m.cs_of_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
            tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.con()), True{},
            tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
            tg3m.tup(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
              stup, mrt, ult, ht, kc))))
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
    owned, next_p, 1n+nr, bcon2, False{}, mc),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.bind_out(mt, otup =>
      Cg.Cg.bind_out(mn, on =>
        Cg.Cg.bind_out(mc, oc =>
          Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
            Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))))))):
  match mt mn mc:
    case Some{Cg.Cg.Out{+stup, +mrt, _, _, _, +ult, _}} Some{Cg.Cg.Out{+sn, +mrn, _, _, _, +uln, _}} Some{Cg.Cg.Out{+sc, +mrc, _, _, _, +ulc, _}}:
      ST.st.pair_elim(STM.STM.Kit<x, meta, extra, ctx>, ST.st.Copies(STM.STM.Kit<x, meta, extra, ctx>, 2n),
        STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
          tg3m.node(mk, mh, mm), Cr.Cir.Stmt.if{tg3m.tag_c(r, Mc.T.word()), tg3m.word_s(r, nr, sn, sc), tg3m.tup_s(ctx, owned, r, nr, stup)},
          Cg.Cg.nat_max(Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), Cg.Cg.nat_max(mrt, 3n+nr)), (uln || ulc) || ult, False{}),
        STM.stm.kl.kits(x, meta, extra, ctx, 3n, kb), k1 => kc =>
        tg3m.if_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
          tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.word()),
          tg3m.word_s(r, nr, sn, sc), Cg.Cg.nat_max(mrn, Cg.Cg.nat_max(mrc, 1n+nr)), uln || ulc,
          tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
          tg3m.ev_tag(x, meta, nregs, ctx, scruts, next_p, nr, r, tg3m.node(mk, mh, mm), Mc.T.word()),
          tg3m.word(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
            bnil, bcon2, hfn, hfw, sn, mrn, uln, sc, mrc, ulc, hn, hc, k1),
          tg3m.cs_of_sok(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
            tg3m.node(mk, mh, mm), tg3m.tag_c(r, Mc.T.word()), True{},
            tg3m.tup_s(ctx, owned, r, nr, stup), Cg.Cg.nat_max(mrt, 3n+nr), ult,
            tg3m.tup(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
              stup, mrt, ult, ht, kc))))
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
  ht: STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss, mt),
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
    tg3m.node(mk, mh, mm), False{},
    Cg.Cg.bind_out(mt, otup => Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)})):
  match mt:
    case Some{Cg.Cg.Out{+stup, +mrt, _, _, _, +ult, _}}:
      tg3m.tup(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        stup, mrt, ult, ht, STM.stm.kl.kits(x, meta, extra, ctx, 2n, kb))
    case None{}:
      Unit{}

# the IH on the chain task
def tg3m.ih_chain(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +f: Nat,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +sm: U32, +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term
) -> STM.stm.CMOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, 3n+nr, nr, 1n+nr, 2n+nr, arms, miss,
    Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, sm, arms, miss}))):
  G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, 3n+nr,
    Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, sm, arms, miss})

# the IH on a tree task
def tg3m.ih_tree(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +f: Nat,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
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
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih3: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +arms: List<&2, Cg.Cg.MatArm>, +miss: Bk.Term,
  +hcm: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == Cg.Cg.Mats{arms, miss} : Cg.Cg.Mats},
  m1: Maybe<&2, Bk.Term>, m2: Maybe<&2, Bk.Term>, m3: Maybe<&2, Bk.Term>,
  +h1: {Cg.Cg.find_arm(arms, Mc.N.con()) == m1 : Maybe<&2, Bk.Term>},
  +h2: {Cg.Cg.find_arm(arms, Mc.N.wnil()) == m2 : Maybe<&2, Bk.Term>},
  +h3: {Cg.Cg.find_arm(arms, Mc.N.wcon()) == m3 : Maybe<&2, Bk.Term>},
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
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
        tg3m.ih_tree(x, meta, extra, nregs, ctx, sbody, f, ih2, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, bcon), kb)
    case None{} Some{+bnil} Some{Bk.Term.Prj{+bcon2}}:
      tg3m.word_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        bnil, bcon2, h2, h3,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 2, arms, miss),
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})),
        tg3m.ih_tree(x, meta, extra, nregs, ctx, sbody, f, ih2, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, bnil),
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
          owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})),
        tg3m.ih_tree(x, meta, extra, nregs, ctx, sbody, f, ih3, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
          owned, next_p, 1n+nr, bcon2), kb)
    case None{} None{} _:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} None{}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Var{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Ref{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Ann{_, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Let{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Typ{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Min{_, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.All{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Lam{_, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.App{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Sig{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Tup{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Mat{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Enu{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Lab{_}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Efq{}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Eql{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Rfl{}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)
    case None{} Some{_} Some{Bk.Term.Rwt{_, _, _}}:
      tg3m.none_b(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, r, mk, mh, mm, arms, miss, hcm,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
        tg3m.ih_chain(x, meta, extra, nregs, ctx, sbody, f, ih, env, scruts, owned, next_p, nr, 0, arms, miss), kb)

# collect_mats of the Mat
def tg3m.ms(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat, +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih3: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  ms: Cg.Cg.Mats,
  +hms: {Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)) == ms : Cg.Cg.Mats},
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr,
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
      tg3m.cw(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, mk, mh, mm, ih, ih2, ih3, arms, miss, hms,
        Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()), {==}, {==}, {==}, kb)

# the case (same statement as G3.tg3.mat)
def tg3m.mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih3: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> G3.tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, Bk.Term.Mat{mk, mh, mm}, None{}):
  tg3m.ms(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, mk, mh, mm, ih, ih2, ih3,
    Cg.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, Cg.Cg.ctx.ids(ctx)), {==}, kb)
