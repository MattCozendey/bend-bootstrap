# compiler: the root of the tree theorem (treeG5): stm.top.pre and stm.top
# =========================================================================
#
# tg5.top.pre is stm.top.pre with the premises that BodyOk does not give yet;
# tg5.top proves the root from stm.go for tg5.BodyOk2 (ST.BodyOk with the
# premises the root needs: the loop register 0/1, FRoom, the register room,
# the VM facts).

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
import ./sem_vm.bend as VM
import ./sem_expr_main3.bend as SX3
import ./sem_tree_main.bend as STM
import ./sem_mem_room.bend as MR

# =============================================================================
# 1. Small lemmas
# =============================================================================

# a register that holds 0 or 1 holds the pick of its own test
def tg5.pick01(+v: U32, +h: {U32.is_eq(v, 0) || U32.is_eq(v, 1) == True{} : Bool}) ->
  {U32.is_eq(v, Bool.pick(U32, U32.is_ne(v, 0), 1, 0)) == True{} : Bool}:
  K.bool.case(U32.is_eq(v, 0), {U32.is_eq(v, Bool.pick(U32, U32.is_ne(v, 0), 1, 0)) == True{} : Bool},
    +h0 =>
      +e : {v == 0 : U32} = ST.st.u32_eq_ok(v, 0, h0)
      %Equal.sym(U32, v, 0, e) : {U32.is_eq(_, Bool.pick(U32, U32.is_ne(_, 0), 1, 0)) == True{} : Bool}
      {==},
    +h0 =>
      +h1 : {U32.is_eq(v, 1) == True{} : Bool} = (%h0 : {_ || U32.is_eq(v, 1) == True{} : Bool}; h)
      +e : {v == 1 : U32} = ST.st.u32_eq_ok(v, 1, h1)
      %Equal.sym(U32, v, 1, e) : {U32.is_eq(_, Bool.pick(U32, U32.is_ne(_, 0), 1, 0)) == True{} : Bool}
      {==})

# the loop flag of a body that may loop only when its def has a ref cell
def tg5.lro(+lp: Bool, +ul: Bool, +ctx: Cg.Cg.Ctx,
  +hloop: {Bool.not(lp) || ul == True{} : Bool},
  +hul: {Bool.not(ul) || SS.LoopRefOk(True{}, ctx) == True{} : Bool}) -> {SS.LoopRefOk(lp, ctx) == True{} : Bool}:
  match lp ul:
    case False{} _:
      match ctx:
        case Cg.Cg.Ctx{_, _, _, _, _, _, _, _, _, _, _}:
          {==}
    case True{} True{}:
      hul
    case True{} False{}:
      K.bool.ff({SS.LoopRefOk(True{}, ctx) == True{} : Bool}, hloop)

# ERoom gives the cap of MemOk
def tg5.cap_of_eroom(+L: List<&2, U32>, +e: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, e, bd)) -> ST.st.CapOk(L, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      ST.st.nat_le_trans(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), cap,
        ST.st.nat_le_add_r(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(e))), h)

# =============================================================================
# 2. The root's node facts
# =============================================================================

def tg5.top.pre(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mr: Nat, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32,
  +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool},
  +hh: {SS.CgH(x, meta, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), st, L,
     List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  +hst: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hloop: {Bool.not(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 0)) || ul == True{} : Bool},
  +hl01: {U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 0) ||
     U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 1) == True{} : Bool},
  +hul: {Bool.not(ul) || SS.LoopRefOk(True{}, ctx) == True{} : Bool},
  +hroom: {SX.sx.Room(Nil{}, Cg.Cg.ctx.arity(ctx), rs_caller, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))),
     Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))) == True{} : Bool},
  +hcap: ST.st.CapOk(L, bd),
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> {STM.stm.Pre(x, meta, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), ctx, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), mr, 0n,
       U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), 0), st, L, Nil{}, Nil{}, Nil{}, p_args, rs_caller, sp, fs, bd,
       sbody) == True{} : Bool}:
  match fx:
    case STM.STM.Fx{_, _, _, _, _, +hnm, _}:
      +ar = Cg.Cg.ctx.arity(ctx)
      +F = Cg.Cg.r.first(ar)
      +N = Cg.Cg.nat_max(mr, F)
      +lp = U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0)
      +hNN : {Nat.is_le(N, N) == True{} : Bool} = ST.st.nat_le_refl(N)
      +hep : {SE.ExprPre(x, meta, N, ctx, F, lp, st, L, Nil{}, Nil{}, p_args, rs_caller, sp, fs) == True{} : Bool} =
        SX3.sx3.ep.mk(x, meta, N, ctx, F, lp, st, L, Nil{}, Nil{}, p_args, rs_caller, sp, fs,
          ST.st.nat_le_refl(F), SE.se.nat_max_le_r(mr, F, N, hNN), hst,
          tg5.pick01(Lg.St.reg(st, Cg.Cg.r.loop(ar)), hl01), tg5.lro(lp, ul, ctx, hloop, hul),
          hpar, {==}, {==}, hh)
      +e1 = SE.ExprPre(x, meta, N, ctx, F, lp, st, L, Nil{}, Nil{}, p_args, rs_caller, sp, fs)
      +e2 = Nat.is_le(mr, N)
      +e3 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st))
      +e4 = U32.is_le(307, Hp.Cx.im(x))
      +e5 = SX.sx.Room(Nil{}, ar, rs_caller, N, F)
      +e6 = SS.MemOk(x, st, st, L, bd)
      +e7 = SX.sx.VmF(x, meta, st)
      +hsx : {e1 && e2 && e3 && e4 && e5 && e6 && e7 == True{} : Bool} =
        K.bool.and_i(e1 && e2 && e3 && e4 && e5 && e6, e7,
          K.bool.and_i(e1 && e2 && e3 && e4 && e5, e6,
            K.bool.and_i(e1 && e2 && e3 && e4, e5,
              K.bool.and_i(e1 && e2 && e3, e4,
                K.bool.and_i(e1 && e2, e3,
                  K.bool.and_i(e1, e2, hep, SE.se.nat_max_le_l(mr, F, N, hNN)),
                  ST.st.img_agree_refl(x, Lg.St.cells(st))),
                SE.se.hic.im307(x, meta, Lg.St.cells(st), SX.sx.vm.rm(x, meta, st, hvm))),
              hroom),
            ST.st.memok_refl(x, st, L, bd, hcap)),
          hvm)
      +f1 = SX.sx.Pre(x, meta, N, Lg.St.cells(st), ctx, F, mr, lp, st, L, Nil{}, Nil{}, p_args, rs_caller, sp, fs, bd)
      +f2 = STM.stm.ScsOk(x, meta, ar, F, st, L, Nil{})
      +f3 = Nat.is_le(0n, ar)
      +f4 = SS.LiveVarsOk(Nil{}, sbody, 0n)
      +f5 = STM.stm.NamesOk(Hp.Cx.ks(x), sbody)
      K.bool.and_i(f1 && f2 && f3 && f4, f5,
        K.bool.and_i(f1 && f2 && f3, f4,
          K.bool.and_i(f1 && f2, f3,
            K.bool.and_i(f1, f2, hsx, {==}),
            ST.st.nat_le_0(ar)),
          {==}),
        hnm)

# =============================================================================
# 3. The root
# =============================================================================

# room for the body's cells at the entry: |L| + 4 * size(sbody) <= cap
# (CgH: 2|L| <= 2*6144 + 3*(args + RtsSize(rs_caller) + FrsSize(fs)); TermBound: args <= s; FRoom; size(sbody) <= Defs.big)
def tg5.entry_room(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +sk: List<&2, Word(8n)>, +sbody: Bk.Term, +n: List<&2, Word(8n)>, +T: Bk.Term, +o: Bool,
  +hdef: {El.Book.get(Hp.Cx.ds(x), sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hh: {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd),
  hfr: SS.FRoom(x, rs_caller, fs, bd),
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> SS.ERoom(L, sbody, bd):
  MR.mr.eroom.entry(x, meta, nregs, st, L, p_args, rs_caller, sp, fs, bd, sk, sbody, n, T, o, hdef,
    SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.ic(x, meta, st, hvm), hh, tb, hfr)

# copies of the Type-valued room premises (each is Data in each Bound case)
def tg5.dup_froom(+x: Hp.Cx, +rs_caller: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, bd: SS.Bound, h: SS.FRoom(x, rs_caller, fs, bd)) ->
  SS.FRoom(x, rs_caller, fs, bd) & SS.FRoom(x, rs_caller, fs, bd):
  match bd h:
    case SS.Bound.any{} _:
      (Unit{}, Unit{})
    case SS.Bound.fin{_, +s, +cap} h1:
      +e : {Nat.is_le(Nat.add(Nat.mul(2n, Nat.add(6144n, SS.CgNeed(Hp.Cx.ds(x)))),
        Nat.mul(3n, Nat.add(Nat.add(SS.RtsSize(rs_caller), SS.FrsSize(fs)), s))), Nat.mul(2n, cap)) == True{} : Bool} = h1
      (e, e)

def tg5.dup_eroom(+L: List<&2, U32>, +t: Bk.Term, bd: SS.Bound, h: SS.ERoom(L, t, bd)) ->
  SS.ERoom(L, t, bd) & SS.ERoom(L, t, bd):
  match bd h:
    case SS.Bound.any{} _:
      (Unit{}, Unit{})
    case SS.Bound.fin{_, _, +cap} h1:
      +e : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.mul(4n, Pg.Term.size(t))), cap) == True{} : Bool} = h1
      (e, e)

def tg5.dup_tb(+ds: List<&2, Bk.Def>, +t: Bk.Term, bd: SS.Bound, h: SS.TermBound(ds, t, bd)) ->
  SS.TermBound(ds, t, bd) & SS.TermBound(ds, t, bd):
  match bd h:
    case SS.Bound.any{} _:
      (Unit{}, Unit{})
    case SS.Bound.fin{+n, +s, _} h1:
      (+k, p1) = h1
      (+u, hp) = p1
      +e : {Nat.is_le(k, n) && SS.Eval.peak(ds, k, t, u, s) && El.Eval.vals(ds, u, False{}) == True{} : Bool} = hp
      ((k, (u, e)), (k, (u, e)))

# ST.BodyOk with the premises the root needs
def tg5.BodyOk2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>,
  +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +ul: Bool, +body: Cr.Cir.Stmt
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+p_args:List<&2, El.Arg> ->
  @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+bd:SS.Bound ->
  {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool} ->
  {SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool} ->
  {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool} ->
  {Bool.not(U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0)) || ul == True{} : Bool} ->
  {U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0) || U32.is_eq(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 1) == True{} : Bool} ->
  SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(sk, p_args), bd) ->
  SS.FRoom(x, rs_caller, fs, bd) ->
  {SX.sx.Room(Nil{}, ar, rs_caller, nregs, Cg.Cg.r.first(ar)) == True{} : Bool} ->
  {SX.sx.VmF(x, meta, st) == True{} : Bool} ->
  SS.Exec(x, bd, R.Funcs(extra), body, st,
    st2 => ST.TreePost(x, meta, nregs, sk, ar, qm, ul, U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0),
      st, p_args, rs_caller, sp, fs, bd, st2))

def tg5.top(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +body: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Cg.Cg.TTask.tree{sbody})) ==
    Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>},
  +hul: {Bool.not(ul) || SS.LoopRefOk(True{}, ctx) == True{} : Bool},
  go: STM.stm.TaskOk(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), ctx, sbody,
    Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Cg.Cg.TTask.tree{sbody},
    Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Cg.Cg.TTask.tree{sbody}))
) -> tg5.BodyOk2(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), SE.se.ctx.self_k(ctx),
      Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, body):
  match fx:
    case STM.STM.Fx{+n, +T, +o, +hdef, +har4, +hnm, kb}:
      +fx2 : STM.STM.Fx<x, meta, extra, ctx, sbody> = STM.STM.Fx{n, T, o, hdef, har4, hnm, kb}
      +ar = Cg.Cg.ctx.arity(ctx)
      +F = Cg.Cg.r.first(ar)
      +N = Cg.Cg.nat_max(mr, F)
      sok : STM.stm.MOk(x, meta, extra, N, ctx, sbody, Nil{}, Nil{}, Nil{}, 0n, F, sbody, False{}, Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}}) =
        (%htree : STM.stm.MOk(x, meta, extra, N, ctx, sbody, Nil{}, Nil{}, Nil{}, 0n, F, sbody, False{}, _); go)
      +st => +L => +p_args => +rs_caller => +sp => +fs => +bd => +hpar => +hh => +hst => +hloop => +hl01 => tb => hfr => +hroom => +hvm =>
        +lp = U32.is_ne(Lg.St.reg(st, Cg.Cg.r.loop(ar)), 0)
        GOAL = SS.Exec(x, bd, R.Funcs(extra), body, st,
          st2 => ST.TreePost(x, meta, N, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), ul, lp,
            st, p_args, rs_caller, sp, fs, bd, st2))
        ST.st.pair_elim(SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd),
          SS.TermBound(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd), GOAL,
          tg5.dup_tb(Hp.Cx.ds(x), SS.CallTerm(SE.se.ctx.self_k(ctx), p_args), bd, tb),
          tb1 => tb2 =>
            ST.st.pair_elim(SS.FRoom(x, rs_caller, fs, bd), SS.FRoom(x, rs_caller, fs, bd), GOAL,
              tg5.dup_froom(x, rs_caller, fs, bd, hfr),
              hfr1 => hfr2 =>
                ST.st.pair_elim(SS.ERoom(L, sbody, bd), SS.ERoom(L, sbody, bd), GOAL,
                  tg5.dup_eroom(L, sbody, bd,
                    tg5.entry_room(x, meta, N, st, L, p_args, rs_caller, sp, fs, bd, SE.se.ctx.self_k(ctx), sbody, n, T, o, hdef, hh, tb1, hfr1, hvm)),
                  her1 => her2 =>
                    sok(st, L, Nil{}, Nil{}, Nil{}, p_args, rs_caller, sp, fs, bd, lp, {==}, {==}, {==},
                      tg5.top.pre(x, meta, extra, ctx, sbody, fx2, mr, ul, st, L, p_args, rs_caller, sp, fs, bd,
                        hpar, hh, hst, hloop, hl01, hul, hroom, tg5.cap_of_eroom(L, sbody, bd, her1), hvm),
                      {==}, Inl{{==}}, tb2, hfr2, her2))))

# =============================================================================
# 5. SigOk: what Cg.sig.go promises a node, as a Bool on the unconsumed params
# =============================================================================

# every path ends in an Efq on a scrutinee (Cg.sig.go gives any)
def tg5.Ef(t: Bk.Term, +n: Nat) -> Bool:
  match t n:
    case Bk.Term.Lam{+q, b} 0n:
      (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n))) && tg5.Ef(b, 0n)
    case Bk.Term.Lam{+q, b} 1n+s:
      El.Quan.live(q) && tg5.Ef(b, s)
    case Bk.Term.Prj{b} 0n:
      tg5.Ef(b, 2n)
    case Bk.Term.Prj{b} 1n+s:
      tg5.Ef(b, 2n+s)
    case Bk.Term.Mat{_, _, _} 0n:
      False{}
    case Bk.Term.Mat{_, h, m} 1n+s:
      tg5.Ef(h, s) && tg5.Ef(m, 1n+s)
    case Bk.Term.Efq{} 0n:
      False{}
    case Bk.Term.Efq{} 1n+_:
      True{}
    case Bk.Term.App{aq, f, Bk.Term.Var{_}} _:
      Cg.Cg.app_takes(f) && El.Quan.live(aq) && tg5.Ef(f, 1n+n)
    case _ _:
      False{}

def tg5.Sg.leaf(+n: Nat, ps: List<&2, El.Arg>) -> Bool:
  match ps:
    case Nil{}:
      Nat.is_eq(n, 0n)
    case Con{_, _}:
      False{}

def tg5.Sg.lam(+q: Bk.Quan, b: Bk.Term, ps: List<&2, El.Arg>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{El.Arg{q2, _}, rest}:
      El.Quan.lives_as(q, q2) && (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n))) && tg5.Sg(b, 0n, rest)

def tg5.Sg.prj(b: Bk.Term, ps: List<&2, El.Arg>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{El.Arg{q2, _}, rest}:
      El.Quan.live(q2) && tg5.Sg(b, 2n, rest)

# t, with n scrutinees pending and ps the unconsumed params, follows Cg.sig.go's result
def tg5.Sg1(t: Bk.Term, +n: Nat, ps: List<&2, El.Arg>) -> Bool:
  match t n:
    case Bk.Term.Lam{+q, b} 0n:
      tg5.Sg.lam(q, b, ps)
    case Bk.Term.Lam{+q, b} 1n+s:
      El.Quan.live(q) && tg5.Sg(b, s, ps)
    case Bk.Term.Prj{b} 0n:
      tg5.Sg.prj(b, ps)
    case Bk.Term.Prj{b} 1n+s:
      tg5.Sg(b, 2n+s, ps)
    case Bk.Term.Mat{_, _, _} 0n:
      False{}
    case Bk.Term.Mat{_, h, m} 1n+s:
      tg5.Sg(h, s, ps) && tg5.Sg(m, 1n+s, ps)
    case Bk.Term.Efq{} 0n:
      False{}
    case Bk.Term.Efq{} 1n+_:
      True{}
    case Bk.Term.App{aq, f, Bk.Term.Var{_}} _:
      Bool.pick(Bool, Cg.Cg.app_takes(f), El.Quan.live(aq) && tg5.Sg(f, 1n+n, ps), tg5.Sg.leaf(n, ps))
    case _ _:
      tg5.Sg.leaf(n, ps)

def tg5.Sg(t: Bk.Term, +n: Nat, ps: List<&2, El.Arg>) -> Bool:
  tg5.Ef(t, n) || tg5.Sg1(t, n, ps)
