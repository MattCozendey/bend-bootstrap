# compiler: the Tup case of Cg.expr (pasted into sem_expr_main.bend as sx.case.tup)
# ==============================================================================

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
import ./sem_expr_main.bend as SX
import ./sem_mem_room.bend as MM
import ./sem_post_mono.bend as PM
import ./sem_expr_room.bend as XR
import ./sem_expr_ops3.bend as OPS3
import ./sem_expr_ops2.bend as OPS2
import ./sem_img_root.bend as SIR
import ./sem_unit_root.bend as UR
# =============================================================================
# Fold: a constant tuple folded into one cell
# =============================================================================

def sx3.op.make(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m0, ctx)) -> SE.MakeSS(extra):
  (_, o1) = o
  (_, o2) = o1
  (m, _) = o2
  m

def sx3.fold.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +f0: U32, +f1: U32, +f2: U32, +f3: U32,
  +hfold: {Mc.Img.fold(e) == Some{Cr.Cir.Cell{f0, f1, f2, f3}} : Maybe<&2, Cr.Cir.Cell>}
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst,
    Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
      Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
      Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
        Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
          Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
          Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
    Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => op =>
    +mr = Cg.Cg.nat_max(nr, 1n+dst)
    +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
    SE.se.op.expr_fold(x, meta, extra, nregs, ctx, nr, dst, e, SS.EnvItems.terms(es), f0, f1, f2, f3, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
      SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre), hfold, tb, SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), sx3.op.make(x, meta, extra, m0, ctx, op), PM.pm.bd_room(x, 1n, L, e, bd, {==}, her),
      SX.sx.vm.mp(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.vm.rm(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)), SX.sx.vm.ic(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)))

# =============================================================================
# A leaf whose statement needs EnvRooted (sx.NtOk / sx.leaf, plus EnvRooted)
# =============================================================================

def sx3.NtOkR(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+os:List<&2, SS.OwnItem> ->
  @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> ->
  @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool} ->
  SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, e), bd) ->
  SS.ERoom(L, e, bd) ->
  SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) ->
  SX.sx.Op(x, meta, extra, m0, ctx) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in,
      st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2))

def sx3.leafr.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  kk: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, e), bd),
  her: SS.ERoom(L, e, bd),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  h: sx3.NtOkR(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), owned, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2)):
  (ko, kp) = kk
  +ar = Cg.Cg.ctx.arity(ctx)
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hdf = SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpar = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
    SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  %ho : SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, ar, s, Cg.Cg.ret_val(ar, _, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2))
  SE.se.finish_val(True{}, cf, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), nr, dst, s, ul,
    loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd,
    SE.se.nat_lt_via(dst, nr, nregs, SX.sx.df.lt(ar, nr, dst, es, os, hdf), hnrle),
    SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    hnrle, hpar,
    SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SX.sx.df.ne(ar, nr, dst, es, os, hdf), SX.sx.df.os(ar, nr, dst, es, os, hdf),
    SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko),
    SX.sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
    SX.sx.vm.mp(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    SX.sx.vm.rm(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    SX.sx.vm.ic(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    h(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, hroot, op))

def sx3.leafr.t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  k: SX.sx.Kit(1n+Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, e), bd),
  her: SS.ERoom(L, e, bd),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  h: sx3.NtOkR(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), owned, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2)):
  (op, k2) = k
  sx3.leafr.t2(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
    op, SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, k2), he, ho, hpre, tb, her, hroot, h)

def sx3.leafr(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, tail: Bool,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  h: sx3.NtOkR(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt})):
  match tail:
    case False{}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        h(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, hroot, SX.sx.kit.one(x, meta, extra, m0, ctx, kit(1n)))
    case True{}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        sx3.leafr.t(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          kit(1n+Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), he, ho, hpre, tb, her, hroot, h)

# =============================================================================
# Small facts (Nat, Bool, register lists)
# =============================================================================

def sx3.lt_s(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sx3.lt_s(p)

def sx3.lt_ss(a: Nat) -> {Nat.is_lt(a, 2n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sx3.lt_ss(p)

def sx3.lt4(a: Nat) -> {Nat.is_lt(a, 4n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sx3.lt4(p)

def sx3.le_s(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sx3.le_s(p)

def sx3.le_ss(a: Nat) -> {Nat.is_le(a, 2n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sx3.le_ss(p)

def sx3.ge_refl(+a: Nat) -> {Nat.is_ge(a, a) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_ge(a, a), Nat.is_le(a, a), SE.se.nat_ge_is_le(a, a)) : {_ == True{} : Bool};
  SE.se.nat_le_refl(a)

def sx3.ge_s(+a: Nat) -> {Nat.is_ge(1n+a, a) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_ge(1n+a, a), Nat.is_le(a, 1n+a), SE.se.nat_ge_is_le(1n+a, a)) : {_ == True{} : Bool};
  sx3.le_s(a)

# r < w and r below the scratch registers: r is not in Con{w, Scratch(ar)}
def sx3.has_low(+ar: Nat, +w: Nat, +r: Nat,
  +hw: {Nat.is_lt(r, w) == True{} : Bool},
  +h4: {Nat.is_lt(r, 4n+ar) == True{} : Bool}
) -> {K.Has(Con{w, SS.Scratch(ar)}, r) == False{} : Bool}:
  +h5 = SE.se.nat_lt_to_succ_r(r, 4n+ar, h4)
  +h6 = SE.se.nat_lt_to_succ_r(r, 5n+ar, h5)
  K.bool.or_f(Nat.is_eq(w, r), K.Has(SS.Scratch(ar), r), SE.se.nat_ne_gt(w, r, hw),
    K.bool.or_f(Nat.is_eq(4n+ar, r), Nat.is_eq(5n+ar, r) || (Nat.is_eq(6n+ar, r) || False{}), SE.se.nat_ne_gt(4n+ar, r, h4),
      K.bool.or_f(Nat.is_eq(5n+ar, r), Nat.is_eq(6n+ar, r) || False{}, SE.se.nat_ne_gt(5n+ar, r, h5),
        K.bool.or_f(Nat.is_eq(6n+ar, r), False{}, SE.se.nat_ne_gt(6n+ar, r, h6), {==}))))

# the first register is above k+ar (k < 7)
def sx3.lt_first(+ar: Nat, +w: Nat, +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool}) ->
  {Nat.is_lt(ar, w) == True{} : Bool}:
  SE.se.nat_lt_of_succ_le(ar, w, SE.se.nat_le_trans(1n+ar, 7n+ar, w, SE.se.nat_le_add_l(6n, 1n+ar), hfw))

def sx3.lt_first3(+ar: Nat, +w: Nat, +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool}) ->
  {Nat.is_lt(3n+ar, w) == True{} : Bool}:
  SE.se.nat_lt_of_succ_le(3n+ar, w, SE.se.nat_le_trans(4n+ar, 7n+ar, w, SE.se.nat_le_add_l(3n, 4n+ar), hfw))

# registers in [lo, hi) miss any r >= hi
def sx3.has_ge(rs: List<&2, Nat>, +lo: Nat, +hi: Nat, +r: Nat,
  +hin: {SS.RegsInRange(rs, lo, hi) == True{} : Bool},
  +hge: {Nat.is_le(hi, r) == True{} : Bool}
) -> {K.Has(rs, r) == False{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x0, +rest}:
      +h1 = K.bool.and_l(Nat.is_le(lo, x0) && Nat.is_lt(x0, hi), SS.RegsInRange(rest, lo, hi), hin)
      +h2 = K.bool.and_r(Nat.is_le(lo, x0) && Nat.is_lt(x0, hi), SS.RegsInRange(rest, lo, hi), hin)
      +hlt = K.bool.and_r(Nat.is_le(lo, x0), Nat.is_lt(x0, hi), h1)
      +hxr = SE.se.nat_lt_of_succ_le(x0, r, SE.se.nat_le_trans(1n+x0, hi, r, SE.se.nat_succ_le_of_lt(x0, hi, hlt), hge))
      K.bool.or_f(Nat.is_eq(x0, r), K.Has(rest, r), SE.se.nat_ne_of_lt(x0, r, hxr),
        sx3.has_ge(rest, lo, hi, r, h2, hge))

# subset_below: reflexive, and stable under a new head
def sx3.sub.cons(ws: List<&2, Nat>, +nr: Nat, +ws3: List<&2, Nat>, +w: Nat,
  +h: {SE.se.subset_below(ws, nr, ws3) == True{} : Bool}
) -> {SE.se.subset_below(ws, nr, Con{w, ws3}) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h0 = K.bool.and_l(Nat.is_ge(r, nr) || K.Has(ws3, r), SE.se.subset_below(rest, nr, ws3), h)
      +h1 = K.bool.and_r(Nat.is_ge(r, nr) || K.Has(ws3, r), SE.se.subset_below(rest, nr, ws3), h)
      +hh : {Nat.is_ge(r, nr) || K.Has(Con{w, ws3}, r) == True{} : Bool} =
        K.bool.case(Nat.is_ge(r, nr), {Nat.is_ge(r, nr) || K.Has(Con{w, ws3}, r) == True{} : Bool},
          +ht => K.bool.or_l(Nat.is_ge(r, nr), K.Has(Con{w, ws3}, r), ht),
          +hf =>
            +hh3 : {K.Has(ws3, r) == True{} : Bool} = (%hf : {Bool.or(_, K.Has(ws3, r)) == True{} : Bool}; h0)
            K.bool.or_r(Nat.is_ge(r, nr), K.Has(Con{w, ws3}, r), K.bool.or_r(Nat.is_eq(w, r), K.Has(ws3, r), hh3)))
      K.bool.and_i(Nat.is_ge(r, nr) || K.Has(Con{w, ws3}, r), SE.se.subset_below(rest, nr, Con{w, ws3}),
        hh, sx3.sub.cons(rest, nr, ws3, w, h1))

def sx3.sub.refl(ws: List<&2, Nat>, +nr: Nat) -> {SE.se.subset_below(ws, nr, ws) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      K.bool.and_i(Nat.is_ge(r, nr) || K.Has(Con{r, rest}, r), SE.se.subset_below(rest, nr, Con{r, rest}),
        K.bool.or_r(Nat.is_ge(r, nr), K.Has(Con{r, rest}, r),
          K.bool.or_l(Nat.is_eq(r, r), K.Has(rest, r), K.nat.is_eq_refl(r))),
        sx3.sub.cons(rest, nr, rest, r, sx3.sub.refl(rest, nr)))

# a list of the form Con{w, ws} with w >= nr is below-nr inside ws3 when ws is
def sx3.sub.hi(+w: Nat, ws: List<&2, Nat>, +nr: Nat, +ws3: List<&2, Nat>,
  +hw: {Nat.is_ge(w, nr) == True{} : Bool},
  +h: {SE.se.subset_below(ws, nr, ws3) == True{} : Bool}
) -> {SE.se.subset_below(Con{w, ws}, nr, ws3) == True{} : Bool}:
  K.bool.and_i(Nat.is_ge(w, nr) || K.Has(ws3, w), SE.se.subset_below(ws, nr, ws3),
    K.bool.or_l(Nat.is_ge(w, nr), K.Has(ws3, w), hw), h)

# picks of a Type by a Bool with a known value
def sx3.pick.t(b: Bool, -A: Type, -B: Type, +h: {b == True{} : Bool}, v: A) -> Bool.pick(Type, b, A, B):
  match b:
    case True{}:
      v
    case False{}:
      K.bool.ff(B, h)

def sx3.pick.f(b: Bool, -A: Type, -B: Type, +h: {b == False{} : Bool}, v: B) -> Bool.pick(Type, b, A, B):
  match b:
    case True{}:
      K.bool.tf(A, h)
    case False{}:
      v

def sx3.pick.te(b: Bool, -A: Type, -B: Type, +h: {b == True{} : Bool}, v: Bool.pick(Type, b, A, B)) -> A:
  match b:
    case True{}:
      v
    case False{}:
      K.bool.ff(A, h)

def sx3.pick.fe(b: Bool, -A: Type, -B: Type, +h: {b == False{} : Bool}, v: Bool.pick(Type, b, A, B)) -> B:
  match b:
    case True{}:
      K.bool.tf(B, h)
    case False{}:
      v

# a register's code is 0 exactly when the register is 0
def sx3.nz(+v: U32, +h: {Nat.is_eq(U32.to_nat(v), 0n) == False{} : Bool}) -> {U32.is_zero(v) == False{} : Bool}:
  K.bool.case(U32.is_zero(v), {U32.is_zero(v) == False{} : Bool},
    +ht => K.bool.tf({U32.is_zero(v) == False{} : Bool},
      (%SE.se.u32_to_nat_zero(v, ht) : {Nat.is_eq(_, 0n) == False{} : Bool}; h)),
    +hf => hf)

# not (a || b)
def sx3.not_or(a: Bool, -b: Bool, +h: {Bool.not(a || b) == True{} : Bool}) ->
  {Bool.not(a) && Bool.not(b) == True{} : Bool}:
  match a:
    case True{}:
      K.bool.ff({Bool.not(True{}) && Bool.not(b) == True{} : Bool}, h)
    case False{}:
      h

# =============================================================================
# Liveness of a live tuple's parts
# =============================================================================

def sx3.lvo.hd(live: Bool, q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +d: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h: {live || Bool.not(Cg.Cg.free_in(Bk.Term.Tup{q, a, b}, d)) == True{} : Bool}
) -> {(live || Bool.not(Cg.Cg.free_in(a, d))) && (live || Bool.not(Cg.Cg.free_in(b, d))) == True{} : Bool}:
  match live:
    case True{}:
      {==}
    case False{}:
      match q:
        case Bk.Quan.Q0{}:
          K.bool.ff({Bool.not(Cg.Cg.free_in(a, d)) && Bool.not(Cg.Cg.free_in(b, d)) == True{} : Bool}, hl)
        case Bk.Quan.Q1{}:
          sx3.not_or(Cg.Cg.free_in(a, d), Cg.Cg.free_in(b, d), h)
        case Bk.Quan.Q2{}:
          sx3.not_or(Cg.Cg.free_in(a, d), Cg.Cg.free_in(b, d), h)

def sx3.lvo.tup(es: List<&2, SS.EnvItem>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +d: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +h: {SS.LiveVarsOk(es, Bk.Term.Tup{q, a, b}, d) == True{} : Bool}
) -> {SS.LiveVarsOk(es, a, d) && SS.LiveVarsOk(es, b, d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      +h0 = K.bool.and_l(live || Bool.not(Cg.Cg.free_in(Bk.Term.Tup{q, a, b}, d)), SS.LiveVarsOk(rest, Bk.Term.Tup{q, a, b}, 1n+d), h)
      +h1 = K.bool.and_r(live || Bool.not(Cg.Cg.free_in(Bk.Term.Tup{q, a, b}, d)), SS.LiveVarsOk(rest, Bk.Term.Tup{q, a, b}, 1n+d), h)
      +hd = sx3.lvo.hd(live, q, a, b, d, hl, h0)
      +ih = sx3.lvo.tup(rest, q, a, b, 1n+d, hl, h1)
      +A = live || Bool.not(Cg.Cg.free_in(a, d))
      +B = live || Bool.not(Cg.Cg.free_in(b, d))
      +LA = SS.LiveVarsOk(rest, a, 1n+d)
      +LB = SS.LiveVarsOk(rest, b, 1n+d)
      K.bool.and_i(A && LA, B && LB,
        K.bool.and_i(A, LA, K.bool.and_l(A, B, hd), K.bool.and_l(LA, LB, ih)),
        K.bool.and_i(B, LB, K.bool.and_r(A, B, hd), K.bool.and_r(LA, LB, ih)))

# =============================================================================
# Environment registers, room, owned registers, ExprPre
# =============================================================================

def sx3.erv(+ar: Nat, +nr: Nat, +r: Nat, +w: Nat,
  +hw: {Nat.is_le(nr, w) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool},
  +hv: {SS.EnvRegValid(ar, nr, r) == True{} : Bool}
) -> {Nat.is_lt(r, w) && (Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r)) == True{} : Bool}:
  K.bool.case(Nat.is_lt(r, ar), {Nat.is_lt(r, w) && (Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r)) == True{} : Bool},
    +ht =>
      K.bool.and_i(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r),
        SE.se.nat_lt_of_succ_le(r, w, SE.se.nat_le_trans(1n+r, ar, w, SE.se.nat_succ_le_of_lt(r, ar, ht),
          SE.se.nat_le_of_lt(ar, w, sx3.lt_first(ar, w, hfw)))),
        K.bool.or_l(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r), ht)),
    +hf =>
      +hx : {Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr) == True{} : Bool} =
        (%hf : {Bool.or(_, Nat.is_le(Cg.Cg.r.first(ar), r) && Nat.is_lt(r, nr)) == True{} : Bool}; hv)
      +hlt = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), hx)
      K.bool.and_i(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r),
        SE.se.nat_lt_of_succ_le(r, w, SE.se.nat_le_trans(1n+r, nr, w, SE.se.nat_succ_le_of_lt(r, nr, hlt), hw)),
        K.bool.or_r(Nat.is_lt(r, ar), Nat.is_le(Cg.Cg.r.first(ar), r),
          K.bool.and_l(Nat.is_le(Cg.Cg.r.first(ar), r), Nat.is_lt(r, nr), hx))))

def sx3.env_nohas(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +w: Nat,
  +hw: {Nat.is_le(nr, w) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool},
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool}
) -> {K.Has(SS.EnvItems.regs(es), w) == False{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      +hv = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, st, L, Lg.St.reg(st, r)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)), SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)))))
      +hr = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)
      +hlt = K.bool.and_l(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), sx3.erv(ar, nr, r, w, hw, hfw, hv))
      K.bool.or_f(Nat.is_eq(r, w), K.Has(SS.EnvItems.regs(rest), w), SE.se.nat_ne_of_lt(r, w, hlt),
        sx3.env_nohas(rest, x, meta, ar, nr, st, L, w, hw, hfw, hr))

def sx3.env_disj(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +w: Nat,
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
      +he2 = sx3.erv(ar, nr, r, w, hw, hfw, hv)
      +hlt = K.bool.and_l(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), he2)
      +hsc = K.bool.and_r(Nat.is_lt(r, w), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), he2)
      K.bool.and_i(Bool.not(K.Has(Con{w, SS.Scratch(ar)}, r)), SE.se.disj_list(SS.EnvItems.regs(rest), Con{w, SS.Scratch(ar)}),
        K.bool.not_f(K.Has(Con{w, SS.Scratch(ar)}, r),
          K.bool.or_f(Nat.is_eq(w, r), K.Has(SS.Scratch(ar), r), SE.se.nat_ne_gt(w, r, hlt), SE.se.has_scratch_false(ar, r, hsc))),
        sx3.env_disj(rest, x, meta, ar, nr, st, L, w, hw, hfw, hr))

def sx3.room.a(+os: List<&2, SS.OwnItem>, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +nregs: Nat, +nr: Nat,
  +h: {SX.sx.Room(os, ar, rs_caller, nregs, nr) == True{} : Bool}
) -> {SX.sx.Room(os, ar, rs_caller, nregs, 2n+nr) == True{} : Bool}:
  SE.se.nat_le_trans(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, nr), Nat.add(64n, 2n+nr), h, sx3.le_ss(Nat.add(64n, nr)))

def sx3.room.b(+os: List<&2, SS.OwnItem>, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +nregs: Nat, +nr: Nat, +va: Bk.Term,
  +h: {SX.sx.Room(os, ar, rs_caller, nregs, nr) == True{} : Bool}
) -> {SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, ar, rs_caller, nregs, 2n+nr) == True{} : Bool}:
  SE.se.nat_le_trans(1n+Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), 1n+Nat.add(64n, nr), Nat.add(64n, 2n+nr), h, sx3.le_s(1n+Nat.add(64n, nr)))

def sx3.owned.b(+ar: Nat, +nr: Nat, +os: List<&2, SS.OwnItem>, +va: Bk.Term,
  +h: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hf: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}
) -> {SS.OwnedOk(ar, 2n+nr, Con{SS.OwnItem{nr, va}, os}) == True{} : Bool}:
  +hnd = K.bool.and_l(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), h)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), h)
  +hno = sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, nr, hin, SE.se.nat_le_refl(nr))
  K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)) && SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(Con{nr, SS.OwnItems.regs(os)}, Cg.Cg.r.first(ar), 2n+nr),
    K.bool.and_i(Bool.not(K.Has(SS.OwnItems.regs(os), nr)), SS.RegsNodup(SS.OwnItems.regs(os)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), hno), hnd),
    K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_lt(nr, 2n+nr), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), 2n+nr),
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_lt(nr, 2n+nr), hf, sx3.lt_ss(nr)),
      SE.se.regs_in_range_weaken(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, 2n+nr, sx3.le_ss(nr), hin)))

def sx3.plen(+ds: List<&2, Bk.Def>, +ar: Nat, +qm: U32, +p_args: List<&2, El.Arg>,
  +h: {SS.ParamsOk(ds, ar, qm, p_args) == True{} : Bool}
) -> {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}:
  +he = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), h))
  %Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, he) : {Nat.is_le(_, ar) == True{} : Bool};
  SE.se.nat_le_refl(ar)

def sx3.ar_le(+ar: Nat, +nr: Nat, +h: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool}) ->
  {Nat.is_le(ar, nr) == True{} : Bool}:
  SE.se.nat_le_trans(ar, 7n+ar, nr, SE.se.nat_le_add_l(7n, ar), h)

def sx3.ep.mk(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool,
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
  +h9: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool}
) -> {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}:
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os) && SS.EnvOk(x, meta, ar, nr, st, L, es), SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nr, os), SS.EnvOk(x, meta, ar, nr, st, L, es), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) && SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), SS.OwnedOk(ar, nr, os), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) && SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) && SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs) && U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr) && Nat.is_le(nr, nregs), U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(ar), nr), Nat.is_le(nr, nregs), h1, h2), h3), h4), h5), h6), h7), h8), h9)

# =============================================================================
# Frames
# =============================================================================

def sx3.fr.weak(+st: Cr.Cir.State, +st2: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +h: {SS.FrameBelow(st, st2, 2n+nr, ws) == True{} : Bool}
) -> {SS.FrameBelow(st, st2, nr, ws) == True{} : Bool}:
  SE.se.op.frame_below_trans(st, st, st2, nr, 2n+nr, Nil{}, ws, ws, sx3.le_ss(nr),
    K.bool.and_i(SE.se.subset_below(Nil{}, nr, ws), SE.se.subset_below(ws, nr, ws), {==}, sx3.sub.refl(ws, nr)),
    SE.se.frame_below.refl(st, nr, Nil{}), h)

def sx3.fr.roots(+ar: Nat, +nr: Nat, +w: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +hf: {SS.FrameBelow(st, st2, nr, Con{w, SS.Scratch(ar)}) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(ar), w) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), w) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), ar) == True{} : Bool}
) -> {SX.sx.Roots(st2, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>}:
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +E1 = SE.se.own_rts.frame(os, st, st2, ar, nr, Con{w, SS.Scratch(ar)}, hf, hin, SE.se.disj_list_of_dst(SS.OwnItems.regs(os), ar, nr, w, hin, hnw))
  +E2 = SE.se.param_rts.frame.go(p_args, 0n, st, st2, nr, Con{w, SS.Scratch(ar)}, hf,
    SE.se.nat_le_trans(List.length(&2, El.Arg, p_args), ar, nr, hplen, sx3.ar_le(ar, nr, hfn)),
    SE.se.disj_range_of_dst(ar, w, List.length(&2, El.Arg, p_args), 0n, hplen, hfw))
  %Equal.sym(List<&2, Hp.Rt>, SS.OwnItems.rts(st2, os), SS.OwnItems.rts(st, os), E1) :
    {List.append(&2, Hp.Rt, _, List.append(&2, Hp.Rt, SS.ParamRts.go(st2, p_args, 0n), rs_caller)) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>};
  %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts.go(st2, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), E2) :
    {List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, _, rs_caller)) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>};
  {==}

# the law se.op.env_ok_frame (not yet filled): every use goes through this def
def sx3.law.efr(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ar: Nat, +nr1: Nat, +nr2: Nat, +ws: List<&2, Nat>,
  +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L1: List<&2, U32>, +L2: List<&2, U32>, +es: List<&2, SS.EnvItem>,
  +rs2: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hnr: {Nat.is_le(nr1, nr2) == True{} : Bool},
  +he1: {SS.EnvOk(x, meta, ar, nr1, st1, L1, es) == True{} : Bool},
  +hfb: {SS.FrameBelow(st1, st2, nr1, ws) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hh2: {SS.CgH(x, meta, nregs, st2, L2, rs2, sp, fs, []) == True{} : Bool},
  +hdisj: {SE.se.disj_list(SS.EnvItems.regs(es), ws) == True{} : Bool},
  hroot: SE.se.EnvRooted(es, st2, rs2, x, meta)
) -> {SS.EnvOk(x, meta, ar, nr2, st2, L2, es) == True{} : Bool}:
  SE.se.op.env_ok_frame(x, meta, nregs, ar, nr1, nr2, ws, st1, st2, L1, L2, es, rs2, sp, fs, hnr, he1, hfb, hag, hh2, hdisj, hroot)

# every env register is below nr
def sx3.env_lt(es: List<&2, SS.EnvItem>, +x: Hp.Cx, +meta: Mc.Img.Trie, +ar: Nat, +nr: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hf: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +he: {SS.EnvOk(x, meta, ar, nr, st, L, es) == True{} : Bool}
) -> {SE.se.regs_lt(SS.EnvItems.regs(es), nr) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{+r, +live, +t}, +rest}:
      +hv = K.bool.and_l(SS.EnvRegValid(ar, nr, r), Hp.V.in(x, st, L, Lg.St.reg(st, r)), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)), SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L), (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), K.bool.and_l(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)))))
      +hr = K.bool.and_r(SS.EnvRegValid(ar, nr, r) && Hp.V.in(x, st, L, Lg.St.reg(st, r)) && SS.V.held.at(x, meta, st, Lg.St.reg(st, r), 0n, t) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, r)), x, st, L) && (Bool.not(live) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), SS.EnvOk(x, meta, ar, nr, st, L, rest), he)
      +hlt = K.bool.and_l(Nat.is_lt(r, nr), Nat.is_lt(r, ar) || Nat.is_le(Cg.Cg.r.first(ar), r), sx3.erv(ar, nr, r, nr, SE.se.nat_le_refl(nr), hf, hv))
      K.bool.and_i(Nat.is_lt(r, nr), SE.se.regs_lt(SS.EnvItems.regs(rest), nr), hlt, sx3.env_lt(rest, x, meta, ar, nr, st, L, hf, hr))


# =============================================================================
# The children's preconditions
# =============================================================================

def sx3.preA(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +mra: Nat, +a: Bk.Term,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hna: {SE.ExprNamesOk(Hp.Cx.ks(x), a) == True{} : Bool},
  +hla: {SS.LiveVarsOk(es, a, 0n) == True{} : Bool},
  +hn2: {Nat.is_le(2n+nr, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), a) && SS.LiveVarsOk(es, a, 0n) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hep2 = sx3.ep.mk(x, meta, nregs, ctx, 2n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs,
    SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 2n+nr, hfirst, sx3.le_ss(nr)), hn2,
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SE.se.owned_ok.weaken(ar, nr, 2n+nr, os, sx3.le_ss(nr), hos),
    sx3.law.efr(x, meta, nregs, ar, nr, 2n+nr, Con{nr, SS.Scratch(ar)}, st, st, L, L, es, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs,
      sx3.le_ss(nr), henv, SE.se.frame_below.refl(st, nr, Con{nr, SS.Scratch(ar)}), SE.se.op.img_agree_refl(x, Lg.St.cells(st)), hcgh,
      sx3.env_disj(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
      hroot),
    hcgh)
  +hpre = SX.sx.pre.fold(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 2n+nr) && SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 2n+nr), SS.MemOk(x, st, st, L, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 2n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mra, nregs), hep2, hmra), hag0), h307), sx3.room.a(os, ar, rs_caller, nregs, nr, hroom)), hmem), hvm))
  +hdf = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 2n+nr) && Bool.not(K.Has(SS.OwnItems.regs(os), nr)), Bool.not(K.Has(SS.EnvItems.regs(es), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 2n+nr), Bool.not(K.Has(SS.OwnItems.regs(os), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 2n+nr), hfirst, sx3.lt_ss(nr)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, nr, hin, SE.se.nat_le_refl(nr)))), K.bool.not_f(K.Has(SS.EnvItems.regs(es), nr), sx3.env_nohas(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv)))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), a), SS.LiveVarsOk(es, a, 0n), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, nr, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), a), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, nr, es, os), hpre, hdf), hna), hla)

def sx3.preB(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +mrb: Nat, +b: Bk.Term,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hnb: {SE.ExprNamesOk(Hp.Cx.ks(x), b) == True{} : Bool},
  +hlb: {SS.LiveVarsOk(es, b, 0n) == True{} : Bool},
  +hn2: {Nat.is_le(2n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  +hfaA: {SS.SameFixed(st, stA) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)) == True{} : Bool},
  +hbA: {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  hroot: SE.se.EnvRooted(es, stA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta)
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, es, Con{SS.OwnItem{nr, va}, os}) && SE.ExprNamesOk(Hp.Cx.ks(x), b) && SS.LiveVarsOk(es, b, 0n) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpar = SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hplen = sx3.plen(Hp.Cx.ds(x), ar, SE.se.ctx.qmask(ctx), p_args, hpar)
  +hcghA = K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hfrA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hmemA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)
  +hagA = K.bool.and_r(SS.SameFixed(st, stA), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)), hfaA)
  +hf2 = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 2n+nr, hfirst, sx3.le_ss(nr))
  +hf1 = SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+nr, hfirst, sx3.le_s(nr))
  +F1 = sx3.fr.weak(st, stA, nr, Con{nr, SS.Scratch(ar)}, hfrA)
  +hnonr = sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, nr, hin, SE.se.nat_le_refl(nr))
  +EA = sx3.fr.roots(ar, nr, nr, st, stA, os, p_args, rs_caller, F1, hfirst, hfirst, hos, hnonr, hplen)
  +R1 = SE.se.frame_below.reg(st, stA, 2n+nr, Con{nr, SS.Scratch(ar)}, ar, hfrA, sx3.lt_first(ar, 2n+nr, hf2),
    sx3.has_low(ar, nr, ar, sx3.lt_first(ar, nr, hfirst), sx3.lt4(ar)))
  +R2 = SE.se.frame_below.reg(st, stA, 2n+nr, Con{nr, SS.Scratch(ar)}, 3n+ar, hfrA, sx3.lt_first3(ar, 2n+nr, hf2),
    sx3.has_low(ar, nr, 3n+ar, sx3.lt_first3(ar, nr, hfirst), sx3.lt_s(3n+ar)))
  +h3 : {U32.is_zero(Lg.St.reg(stA, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(stA, ar), Lg.St.reg(st, ar), R1) : {U32.is_zero(_) == True{} : Bool};
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +h4 : {SS.LoopOk(loop_in, Lg.St.reg(stA, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(stA, 3n+ar), Lg.St.reg(st, 3n+ar), R2) : {SS.LoopOk(loop_in, _, p_args) == True{} : Bool};
    SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +h9 : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(stA, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), EA) :
      {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, _}, sp, fs, []) == True{} : Bool};
    hcghA
  +hep2 = sx3.ep.mk(x, meta, nregs, ctx, 2n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs,
    hf2, hn2, h3, h4, SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hpar,
    sx3.owned.b(ar, nr, os, va, hos, hfirst),
    sx3.law.efr(x, meta, nregs, ar, nr, 2n+nr, Con{nr, SS.Scratch(ar)}, st, stA, L, LA, es,
      Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs,
      sx3.le_ss(nr), henv, F1, hagA, hcghA,
      sx3.env_disj(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
      hroot),
    h9)
  +hpre = SX.sx.pre.fold(x, meta, nregs, m0, ctx, 2n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd, K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 2n+nr) && SS.MemOk(x, stA, stA, LA, bd), SX.sx.VmF(x, meta, stA), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 2n+nr), SS.MemOk(x, stA, stA, LA, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(Con{SS.OwnItem{nr, va}, os}, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 2n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(stA)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs) && Nat.is_le(mrb, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(stA)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 2n+nr, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs), Nat.is_le(mrb, nregs), hep2, hmrb), SE.se.op.img_agree_trans(x, m0, Lg.St.cells(st), Lg.St.cells(stA), hag0, hagA)), h307), sx3.room.b(os, ar, rs_caller, nregs, nr, va, hroom)), SE.se.mem_ok_self(x, st, stA, LA, bd, hmemA)), SX.sx.vm.frame(x, meta, st, stA, hfaA, hvm)))
  +hdf = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr) && Nat.is_lt(1n+nr, 2n+nr) && Bool.not(K.Has(SS.OwnItems.regs(Con{SS.OwnItem{nr, va}, os}), 1n+nr)), Bool.not(K.Has(SS.EnvItems.regs(es), 1n+nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr) && Nat.is_lt(1n+nr, 2n+nr), Bool.not(K.Has(SS.OwnItems.regs(Con{SS.OwnItem{nr, va}, os}), 1n+nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), 1n+nr), Nat.is_lt(1n+nr, 2n+nr), hf1, sx3.lt_s(1n+nr)), K.bool.not_f(K.Has(SS.OwnItems.regs(Con{SS.OwnItem{nr, va}, os}), 1n+nr), K.bool.or_f(Nat.is_eq(nr, 1n+nr), K.Has(SS.OwnItems.regs(os), 1n+nr), SE.se.nat_ne_succ_r(nr), sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, 1n+nr, hin, sx3.le_s(nr))))), K.bool.not_f(K.Has(SS.EnvItems.regs(es), 1n+nr), sx3.env_nohas(es, x, meta, ar, nr, st, L, 1n+nr, sx3.le_s(nr), hf1, henv)))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, es, Con{SS.OwnItem{nr, va}, os}) && SE.ExprNamesOk(Hp.Cx.ks(x), b), SS.LiveVarsOk(es, b, 0n), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, es, Con{SS.OwnItem{nr, va}, os}), SE.ExprNamesOk(Hp.Cx.ks(x), b), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, es, Con{SS.OwnItem{nr, va}, os}), hpre, hdf), hnb), hlb)

# a child's precondition under BdShrink(bd, k), from its ERoom there
def sx3.pre4.shrink(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +k: Nat, +dst: Nat, +c: Bk.Term,
  +h: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), c) && SS.LiveVarsOk(es, c, 0n) == True{} : Bool},
  her: SS.ERoom(L, c, SS.BdShrink(bd, k))
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, k)) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), c) && SS.LiveVarsOk(es, c, 0n) == True{} : Bool}:
  +h3 = K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), c), SS.LiveVarsOk(es, c, 0n), h)
  +h2 = K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), c), h3)
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, k)) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), c), SS.LiveVarsOk(es, c, 0n),
    K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, k)) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), c),
      K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, k)), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os),
        SX.sx.pre.shrink(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, k, c, K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), h2), her),
        K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), h2)),
      K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), c), h3)),
    K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), c), SS.LiveVarsOk(es, c, 0n), h))

# =============================================================================
# Two children, then a make (Cg.out.join_tup / join_con)
# =============================================================================

# the semantic facts of the two children's targets
def sx3.SemB(+ds: List<&2, Bk.Def>, +T: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound, -V: Bk.Term -> Bk.Term -> Bk.Term, +va: Bk.Term) -> Type:
  SS.TermBound(ds, Tb, bd) & (SS.Eval.stuck(ds, Tb) -> SS.Eval.stuck(ds, T)) &
    (@+vb:Bk.Term -> {El.Eval.vals(ds, vb, False{}) == True{} : Bool} -> SS.Steps0B(ds, Tb, vb, bd) -> SS.Steps0B(ds, T, V(va, vb), bd))

def sx3.SemA(+ds: List<&2, Bk.Def>, +T: Bk.Term, +Ta: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound, -V: Bk.Term -> Bk.Term -> Bk.Term) -> Type:
  SS.TermBound(ds, Ta, bd) & (SS.Eval.stuck(ds, Ta) -> SS.Eval.stuck(ds, T)) &
    (@+va:Bk.Term -> {El.Eval.vals(ds, va, False{}) == True{} : Bool} -> SS.Steps0B(ds, Ta, va, bd) -> sx3.SemB(ds, T, Tb, bd, V, va))

# a Kept from st1 on extends to one from st
def sx3.KT(+st: Cr.Cir.State, +st1: Cr.Cir.State, +rs: List<&2, Hp.Rt>) -> Type:
  @+st2:Cr.Cir.State -> {SS.Kept(st1, st2, rs) == True{} : Bool} -> {SS.Kept(st, st2, rs) == True{} : Bool}

# after both children: their values in nr and 1+nr
def sx3.Succ(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +T: Bk.Term, +bd: SS.Bound, -V: Bk.Term -> Bk.Term -> Bk.Term, +st1: Cr.Cir.State) -> Type:
  &L1:List<&2, U32> -> &va:Bk.Term -> &vb:Bk.Term ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) && SS.MemOk(x, st, st1, L1, bd) == True{} : Bool} & (SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) & (sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)) & SE.BdRoom(x, 1n, L1, bd)))

# after both children: success, or the parent's failure
def sx3.Mid(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +cf: Bool, +loop_in: Bool,
  +st: Cr.Cir.State, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +T: Bk.Term, +bd: SS.Bound, -V: Bk.Term -> Bk.Term -> Bk.Term, +st1: Cr.Cir.State) -> Type:
  {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} & Bool.pick(Type, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1), SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1))

# a failure of the second child is a failure of the parent
def sx3.fb(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cfa: Bool, +cfb: Bool, +Tb: Bk.Term, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +st1: Cr.Cir.State,
  +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool},
  +hmemA: {SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  +EP: {SS.ParamRts(stA, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  lift: SS.Eval.stuck(Hp.Cx.ds(x), Tb) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, Tb, bd, st1)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1):
  match code_n h:
    case 0n _:
      K.bool.tf(SS.NonTailPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1), hne0)
    case 1n he:
      Empty.absurd(SS.NonTailPost.of(1n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1), he)
    case 2n Tuple{+L2, hb_raw}:
      +hb : {cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []) && SS.MemOk(x, stA, st1, L2, bd) == True{} : Bool} = hb_raw
      (L2, K.bool.and_i((cfa || cfb) && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, st, st1, L2, bd), K.bool.and_i((cfa || cfb) && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), K.bool.and_i((cfa || cfb) && loop_in, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_i((cfa || cfb), loop_in, K.bool.or_r(cfa, cfb, K.bool.and_l(cfb, loop_in, K.bool.and_l(cfb && loop_in, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), K.bool.and_l(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))))), K.bool.and_r(cfb, loop_in, K.bool.and_l(cfb && loop_in, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), K.bool.and_l(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))))), K.bool.and_r(cfb && loop_in, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), K.bool.and_l(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb)))), K.bool.and_r(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), K.bool.and_l(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))), SE.se.op.mem_ok_trans(x, st, stA, st1, LA, L2, bd, hmemA, K.bool.and_r(cfb && loop_in && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, Con{Hp.Rt{Lg.St.reg(st1, Cg.Cg.r.res(Cg.Cg.ctx.arity(ctx))), 0n, SS.CallTerm(SE.se.ctx.self_k(ctx), p_args)}, rs_caller}, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))))
    case 3n Tuple{+L2, Tuple{hb_raw, hs}}:
      +hb : {cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []) && SS.MemOk(x, stA, st1, L2, bd) == True{} : Bool} = hb_raw
      (L2, (K.bool.and_i((cfa || cfb) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), SS.MemOk(x, st, st1, L2, bd), K.bool.and_i((cfa || cfb) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), K.bool.and_i((cfa || cfb), U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.or_r(cfa, cfb, K.bool.and_l(cfb, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), K.bool.and_l(cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb)))), K.bool.and_r(cfb, U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), K.bool.and_l(cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb)))), K.bool.and_r(cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), K.bool.and_l(cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))), SE.se.op.mem_ok_trans(x, st, stA, st1, LA, L2, bd, hmemA, K.bool.and_r(cfb && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, rs_caller, sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))), lift(hs)))
    case 4n Tuple{+L2, hb_raw}:
      +hb : {cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []) && SS.MemOk(x, stA, st1, L2, bd) == True{} : Bool} = hb_raw
      +hc : {SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
        %EP :
          {SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool};
        K.bool.and_r(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), K.bool.and_l(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))
      (L2, K.bool.and_i((cfa || cfb) && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []), SS.MemOk(x, st, st1, L2, bd), K.bool.and_i((cfa || cfb) && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []), K.bool.and_i((cfa || cfb) && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_i((cfa || cfb), Bool.not(loop_in), K.bool.or_r(cfa, cfb, K.bool.and_l(cfb, Bool.not(loop_in), K.bool.and_l(cfb && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), K.bool.and_l(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))))), K.bool.and_r(cfb, Bool.not(loop_in), K.bool.and_l(cfb && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), K.bool.and_l(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))))), K.bool.and_r(cfb && Bool.not(loop_in), U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), K.bool.and_l(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))), SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), K.bool.and_l(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb)))), hc), SE.se.op.mem_ok_trans(x, st, stA, st1, LA, L2, bd, hmemA, K.bool.and_r(cfb && Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.cont(Cg.Cg.ctx.arity(ctx)))) && SS.CgH(x, meta, nregs, st1, L2, List.append(&2, Hp.Rt, SS.ParamRts(stA, p_args), rs_caller), sp, fs, []), SS.MemOk(x, stA, st1, L2, bd), hb))))
    case 5n+p he:
      Empty.absurd(SS.NonTailPost.of(5n+p, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1), he)

def sx3.nf(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +st1: Cr.Cir.State, +hne0: {Nat.is_eq(code_n, 0n) == False{} : Bool}, h: SS.NonTailPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)
) -> Empty:
  match code_n h:
    case 0n _:
      K.bool.tf(Empty, hne0)
    case 1n he:
      he
    case 2n Tuple{+L2, hb}:
      K.bool.ff(Empty, hb)
    case 3n h3:
      (+L2, p1) = h3
      (+hb, _) = p1
      K.bool.ff(Empty, hb)
    case 4n Tuple{+L2, hb}:
      K.bool.ff(Empty, hb)
    case 5n+p he:
      he

# the make's post, from st1, is the parent's post from st
def sx3.rb(
  code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cf: Bool, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L1: List<&2, U32>,
  +F2: {SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hmem1: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +E: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  kt: sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  h: SS.NonTailPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)
) -> SS.NonTailPost.of(code_n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  match code_n h:
    case 0n h0:
      (+L2, p1) = h0
      (+v, p2) = p1
      (+hb, p3) = p2
      (hs, hk) = p3
      +hc : {SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool} =
        %E : {SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, _}, sp, fs, []) == True{} : Bool};
        K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb)))
      +hf = SE.se.op.frame_below_trans(st, st1, st2, nr, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, SE.se.nat_le_refl(nr),
        K.bool.and_i(SE.se.subset_below(Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), SE.se.subset_below(Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}),
          sx3.sub.refl(Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr), sx3.sub.refl(Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr)), F2, K.bool.and_r(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb))))
      (L2, (v, (K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st, st2, L2, bd), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_i(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), hc, hf), K.bool.and_r(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), v, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb))), SE.se.op.mem_ok_trans(x, st, st1, st2, L1, L2, bd, hmem1, K.bool.and_r(SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, dst), 0n, v}, SX.sx.Roots(st1, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st1, st2, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), v, False{}), SS.MemOk(x, st1, st2, L2, bd), hb))), (hs, kt(st2, (%E : {SS.Kept(st1, st2, _) == True{} : Bool}; hk))))))
    case 1n he:
      Empty.absurd(SS.NonTailPost.of(1n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), he)
    case 2n Tuple{+L2, hb}:
      K.bool.ff(SS.NonTailPost.of(2n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), hb)
    case 3n h3:
      (+L2, p1) = h3
      (+hb, _) = p1
      K.bool.ff(SS.NonTailPost.of(3n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), hb)
    case 4n Tuple{+L2, hb}:
      K.bool.ff(SS.NonTailPost.of(4n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), hb)
    case 5n+p he:
      Empty.absurd(SS.NonTailPost.of(5n+p, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2), he)

def sx3.rebase(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cf: Bool, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L1: List<&2, U32>,
  +F2: {SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +hmem1: {SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +E: {SX.sx.Roots(st1, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  kt: sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  q: SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)
) -> SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2):
  (+hfa2, of) = q
  (K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
    SE.se.same_fixed.trans(st, st1, st2,
      K.bool.and_l(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
      K.bool.and_l(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2)),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st1), Lg.St.cells(st2),
      K.bool.and_r(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hfa1),
      K.bool.and_r(SS.SameFixed(st1, st2), I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)), hfa2))),
   sx3.rb(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cf, st1, st2, L1, F2, hmem1, E, kt, of))

# both children succeeded: the make, then the parent's post
def sx3.sx(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cf: Bool, +mk: Cr.Cir.Stmt, +st1: Cr.Cir.State, +L1: List<&2, U32>, +va: Bk.Term, +vb: Bk.Term,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  +hb: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) && SS.MemOk(x, st, st1, L1, bd) == True{} : Bool},
  hs: SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd),
  kt: sx3.KT(st, st1, SX.sx.Roots(st, os, p_args, rs_caller)),
  hrm: SE.BdRoom(x, 1n, L1, bd),
  mkf: @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)),
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  +F2 = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, st, st1, L1, bd), hb))))
  +hmem1 = K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, st, st1, L1, bd), hb)
  +E = sx3.fr.roots(Cg.Cg.ctx.arity(ctx), nr, dst, st, st1, os, p_args, rs_caller, F2, hfw, hfn, hos, hnw, hplen)
  +hc : {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(st1, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), E) :
      {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, _}}, sp, fs, []) == True{} : Bool};
    K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, st, st1, L1, bd), hb))))
  SE.se.exec.wk(x, bd, R.Funcs(extra), mk, st1,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2),
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
    +st2 => q => sx3.rebase(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cf, st1, st2, L1, F2, hmem1, hfa1, E, kt, q),
    mkf(st1, L1, va, vb, hz, hc,
      K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, st, st1, L1, bd), hb))), K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, st, st1, L1, bd), hb))),
      SE.se.mem_ok_self(x, st, st1, L1, bd, hmem1), hrm, SX.sx.vm.frame(x, meta, st, st1, hfa1, hvm), hs))

def sx3.sx.s(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cf: Bool, +mk: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  succ: sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1),
  mkf: @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)),
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  (+L1, p1) = succ
  (+va, p2) = p1
  (+vb, p3) = p2
  (+hb, p4) = p3
  (hs, p5) = p4
  (kt, hrm) = p5
  sx3.sx(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cf, mk, st1, L1, va, vb, hfa1, hz, hb, hs, kt, hrm, mkf, hfw, hfn, hos, hnw, hplen, harn, hvm)

# the outer Cg.seq_if's continuation
def sx3.cont.ts(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +mk: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool},
  succ: sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1),
  mkf: @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)),
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))) == Some{v} : Maybe<&2, U32>} &
    Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  (+L1, p1) = succ
  (+va, p2) = p1
  (+vb, p3) = p2
  (+hb, p4) = p3
  (hs, p5) = p4
  (kt, hrm) = p5
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st1, L1,
    Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, st, st1, L1, bd), hb)))))
  (Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), (Lg.reg.some(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), SE.se.nat_lt_of_succ_le(Cg.Cg.ctx.arity(ctx), Lg.St.nregs(st1), SE.se.nat_le_trans(1n+Cg.Cg.ctx.arity(ctx), nregs, Lg.St.nregs(st1), SE.se.nat_le_trans(1n+Cg.Cg.ctx.arity(ctx), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs, SE.se.nat_le_add_l(6n, 1n+Cg.Cg.ctx.arity(ctx)), harn), hn))),
    sx3.pick.t(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1), hz,
      sx3.sx(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, True{}, mk, st1, L1, va, vb, hfa1, hz, hb, hs, kt, hrm, mkf, hfw, hfn, hos, hnw, hplen, harn, hvm))))

def sx3.cont.tf(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +mk: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hnz: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == False{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  pair: {Nat.is_le(nregs, Lg.St.nregs(st1)) == True{} : Bool} & SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))) == Some{v} : Maybe<&2, U32>} &
    Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  (+hn, of2) = pair
  (Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), (Lg.reg.some(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), SE.se.nat_lt_of_succ_le(Cg.Cg.ctx.arity(ctx), Lg.St.nregs(st1), SE.se.nat_le_trans(1n+Cg.Cg.ctx.arity(ctx), nregs, Lg.St.nregs(st1), SE.se.nat_le_trans(1n+Cg.Cg.ctx.arity(ctx), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs, SE.se.nat_le_add_l(6n, 1n+Cg.Cg.ctx.arity(ctx)), harn), hn))),
    sx3.pick.f(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1), hnz,
      (hfa1, of2))))

def sx3.cont.tg(b: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +mk: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hb: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == b : Bool},
  pk: Bool.pick(Type, b, sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1), SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)),
  mkf: @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)),
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))) == Some{v} : Maybe<&2, U32>} &
    Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  match b pk:
    case True{} pk:
      sx3.cont.ts(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, mk, st1, hfa1, hb, pk, mkf, hfw, hfn, hos, hnw, hplen, harn, hvm)
    case False{} pk:
      sx3.cont.tf(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, mk, st1, hfa1, hb, harn,
        SE.se.nontail_with_nregs(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1, pk))

def sx3.cont.fg(b: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +mk: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  +hfa1: {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool},
  +hb: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == b : Bool},
  pk: Bool.pick(Type, b, sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1), SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)),
  mkf: @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)),
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  match b pk:
    case True{} pk:
      sx3.sx.s(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, False{}, mk, st1, hfa1, hb, pk, mkf, hfw, hfn, hos, hnw, hplen, harn, hvm)
    case False{} pk:
      Empty.absurd(SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)),
        sx3.nf(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, st1, SE.se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), hb), pk))

def sx3.cont(cf: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +mk: Cr.Cir.Stmt, +st1: Cr.Cir.State,
  mid: sx3.Mid(x, meta, nregs, ctx, nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1),
  mkf: @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)),
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool}
) -> Bool.pick(Type, cf,
    &v:U32 -> {Lg.Reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))) == Some{v} : Maybe<&2, U32>} &
      Bool.pick(Type, U32.is_zero(v), SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)),
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2))):
  match cf mid:
    case True{} mid:
      (+hfa1, pk) = mid
      sx3.cont.tg(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, mk, st1, hfa1, {==}, pk, mkf, hfw, hfn, hos, hnw, hplen, harn, hvm)
    case False{} mid:
      (+hfa1, pk) = mid
      sx3.cont.fg(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, mk, st1, hfa1, {==}, pk, mkf, hfw, hfn, hos, hnw, hplen, harn, hvm)

# a failure of the first child is a failure of the parent
def sx3.fla(cfa: Bool, +cfb: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +Ta: Bk.Term, +k: Nat,
  lift: SS.Eval.stuck(Hp.Cx.ds(x), Ta) -> SS.Eval.stuck(Hp.Cx.ds(x), T)
) -> Bool.pick(Type, cfa,
    @st1:Cr.Cir.State -> {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} -> {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, nr, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, Ta, SS.BdShrink(bd, k), st1) ->
    sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1),
    Unit):
  match cfa:
    case False{}:
      Unit{}
    case True{}:
      +st1 => +hfa => +hne0 => h =>
        (hfa, sx3.pick.f(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1), SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1),
          sx3.nz(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), hne0),
          SX.sx.fail.nt1(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, nr, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs,
            Ta, T, bd, st1, hne0, lift, PM.pm.ntp.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, nr, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, Ta, bd, k, st1, h))))

# the second child's success: both values held
def sx3.midB.s0(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cfa: Bool, +cfb: Bool, +Tb: Bk.Term, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +st1: Cr.Cir.State,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), va, False{}) == True{} : Bool},
  +hmemA: {SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  +F1: {SS.FrameBelow(st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +EA: {SX.sx.Roots(stA, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts(stA, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hkA: {SS.Kept(st, stA, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +L1: List<&2, U32>, +vb: Bk.Term,
  +hbB: {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) && SS.MemOk(x, stA, st1, L1, bd) == True{} : Bool},
  hsB: SS.Steps0B(Hp.Cx.ds(x), Tb, vb, bd),
  hkB: {SS.Kept(stA, st1, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}) == True{} : Bool},
  hrm: SE.BdRoom(x, 1n, L1, bd),
  stepsB: @+vb:Bk.Term -> {El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} -> SS.Steps0B(Hp.Cx.ds(x), Tb, vb, bd) -> SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd)
) -> sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1):
  +hkB2 : {SS.Kept(stA, st1, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} =
    %EA : {SS.Kept(stA, st1, _) == True{} : Bool};
    SE.se.kept.tail(stA, st1, Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller), hkB)
  +hk01 = SE.se.kept.trans(x, meta, nregs, st, stA, st1, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hh0, hkA, hkB2)
  +R3 = SE.se.frame_below.reg(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr, K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []), SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, stA, st1, L1, bd), hbB))), sx3.lt_ss(nr),
    K.bool.or_f(Nat.is_eq(1n+nr, nr), K.Has(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr), SE.se.nat_ne_succ_l(nr),
      SE.se.has_scratch_false(Cg.Cg.ctx.arity(ctx), nr, K.bool.or_r(Nat.is_lt(nr, Cg.Cg.ctx.arity(ctx)), Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), hfirst))))
  +hc : {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st1, nr), Lg.St.reg(stA, nr), R3) :
      {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{_, 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool};
    %EA :
      {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, _}}, sp, fs, []) == True{} : Bool};
    K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []), SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, stA, st1, L1, bd), hbB)))
  +F2 = SE.se.op.frame_below_trans(st, stA, st1, nr, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, sx3.le_ss(nr),
    K.bool.and_i(SE.se.subset_below(Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), SE.se.subset_below(Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}),
      sx3.sub.hi(nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, sx3.ge_refl(nr), sx3.sub.cons(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), dst, sx3.sub.refl(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr))), sx3.sub.hi(1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, sx3.ge_s(nr), sx3.sub.cons(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), dst, sx3.sub.refl(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr)))),
    F1, K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []), SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, stA, st1, L1, bd), hbB))))
  (L1, (va, (vb, (K.bool.and_i(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, st, st1, L1, bd), K.bool.and_i(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_i(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_i(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}}, sp, fs, []), SS.FrameBelow(st, st1, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), hc, F2), hva), K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, stA, st1, L1, bd), hbB))), SE.se.op.mem_ok_trans(x, st, stA, st1, LA, L1, bd, hmemA, K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, stA, st1, L1, bd), hbB))),
    (stepsB(vb, K.bool.and_r(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vb, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}), SS.MemOk(x, stA, st1, L1, bd), hbB)), hsB), ((+st2 => +h => SE.se.kept.trans(x, meta, nregs, st, st1, st2, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hh0, hk01, h)), hrm))))))


def sx3.midB.s(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cfa: Bool, +cfb: Bool, +Tb: Bk.Term, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +st1: Cr.Cir.State,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), va, False{}) == True{} : Bool},
  +hmemA: {SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  +F1: {SS.FrameBelow(st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +EA: {SX.sx.Roots(stA, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts(stA, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hkA: {SS.Kept(st, stA, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +e: Bk.Term, her: SS.ERoom(L, e, bd), +hn1: N.Le(1n, Nat.mul(4n, Pg.Term.size(e))),
  of0: SS.NonTailPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, Tb, SS.BdShrink(bd, 1n), st1),
  stepsB: @+vb:Bk.Term -> {El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} -> SS.Steps0B(Hp.Cx.ds(x), Tb, vb, bd) -> SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd)
) -> sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1):
  (+L1, p1) = of0
  (+vb, p2) = p1
  (+hbB, p3) = p2
  (hsB, hkB) = p3
  +C = SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(stA, os, p_args, rs_caller)}}, sp, fs, []) && SS.FrameBelow(stA, st1, 2n+nr, Con{1n+nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{})
  +hmB = K.bool.and_r(C, SS.MemOk(x, stA, st1, L1, SS.BdShrink(bd, 1n)), hbB)
  sx3.midB.s0(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cfa, cfb, Tb, stA, LA, va, st1, hfirst, hfw, hva, hmemA, F1, EA, EP, hh0, hkA, L1, vb,
    K.bool.and_i(C, SS.MemOk(x, stA, st1, L1, bd), K.bool.and_l(C, SS.MemOk(x, stA, st1, L1, SS.BdShrink(bd, 1n)), hbB), MM.mr.mem.wk(x, stA, st1, L1, bd, 1n, hmB)),
    MM.mr.s0.wk(Hp.Cx.ds(x), Tb, vb, bd, 1n, hsB), hkB, XR.xr.bd_room.mem(x, stA, st1, L, L1, e, bd, 1n, her, hn1, hmB), stepsB)

def sx3.midB.go(b: Bool,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cfa: Bool, +cfb: Bool, +Tb: Bk.Term, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +st1: Cr.Cir.State,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), va, False{}) == True{} : Bool},
  +hmemA: {SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  +F1: {SS.FrameBelow(st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +EA: {SX.sx.Roots(stA, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts(stA, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hkA: {SS.Kept(st, stA, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +e: Bk.Term, her: SS.ERoom(L, e, bd), +hn1: N.Le(1n, Nat.mul(4n, Pg.Term.size(e))),
  +hb: {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == b : Bool},
  ofB: SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, Tb, SS.BdShrink(bd, 1n), st1),
  liftB: SS.Eval.stuck(Hp.Cx.ds(x), Tb) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  stepsB: @+vb:Bk.Term -> {El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} -> SS.Steps0B(Hp.Cx.ds(x), Tb, vb, bd) -> SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd)
) -> Bool.pick(Type, b, sx3.Succ(x, meta, nregs, ctx, nr, dst, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1), SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st1)):
  match b:
    case True{}:
      sx3.midB.s(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cfa, cfb, Tb, stA, LA, va, st1, hfirst, hfw, hva, hmemA, F1, EA, EP, hh0, hkA, e, her, hn1,
        (%SE.se.u32_to_nat_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), hb) : SS.NonTailPost.of(_, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, Tb, SS.BdShrink(bd, 1n), st1); ofB),
        stepsB)
    case False{}:
      sx3.fb(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cfa, cfb, Tb, stA, LA, va, st1,
        SE.se.u32_to_nat_ne_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), hb), hmemA, EP, liftB, PM.pm.ntp.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, Tb, bd, 1n, st1, ofB))

def sx3.midB(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +cfa: Bool, +cfb: Bool, +Tb: Bk.Term, +stA: Cr.Cir.State, +LA: List<&2, U32>, +va: Bk.Term, +st1: Cr.Cir.State,
  +hfirst: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), va, False{}) == True{} : Bool},
  +hmemA: {SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  +F1: {SS.FrameBelow(st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) == True{} : Bool},
  +EA: {SX.sx.Roots(stA, os, p_args, rs_caller) == SX.sx.Roots(st, os, p_args, rs_caller) : List<&2, Hp.Rt>},
  +EP: {SS.ParamRts(stA, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>},
  +hh0: {SS.CgH(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, []) == True{} : Bool},
  +hkA: {SS.Kept(st, stA, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +hfaA: {SS.SameFixed(st, stA) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)) == True{} : Bool},
  +e: Bk.Term, her: SS.ERoom(L, e, bd), +hn1: N.Le(1n, Nat.mul(4n, Pg.Term.size(e))),
  liftB: SS.Eval.stuck(Hp.Cx.ds(x), Tb) -> SS.Eval.stuck(Hp.Cx.ds(x), T),
  stepsB: @+vb:Bk.Term -> {El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} -> SS.Steps0B(Hp.Cx.ds(x), Tb, vb, bd) -> SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd),
  q: SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, Tb, SS.BdShrink(bd, 1n), st1)
) -> sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1):
  (+hfaB, ofB) = q
  (K.bool.and_i(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)),
    SE.se.same_fixed.trans(st, stA, st1,
      K.bool.and_l(SS.SameFixed(st, stA), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)), hfaA),
      K.bool.and_l(SS.SameFixed(stA, st1), I.ImgOK.agree(x, Lg.St.cells(stA), Lg.St.cells(st1)), hfaB)),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(stA), Lg.St.cells(st1),
      K.bool.and_r(SS.SameFixed(st, stA), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)), hfaA),
      K.bool.and_r(SS.SameFixed(stA, st1), I.ImgOK.agree(x, Lg.St.cells(stA), Lg.St.cells(st1)), hfaB))),
   sx3.midB.go(U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cfa, cfb, Tb, stA, LA, va, st1, hfirst, hfw, hva, hmemA, F1, EA, EP, hh0, hkA, e, her, hn1, {==}, ofB, liftB, stepsB))

def sx3.er.trip2(+es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie,
  p: SE.se.EnvRooted(es, st, rs, x, meta) & SE.se.EnvRooted(es, st, rs, x, meta)
) -> SE.se.EnvRooted(es, st, rs, x, meta) & SE.se.EnvRooted(es, st, rs, x, meta) & SE.se.EnvRooted(es, st, rs, x, meta):
  (a, b) = p
  (a, SX.sx.er.dup(es, st, rs, x, meta, b))

def sx3.er.trip(+es: List<&2, SS.EnvItem>, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, h: SE.se.EnvRooted(es, st, rs, x, meta)) ->
  SE.se.EnvRooted(es, st, rs, x, meta) & SE.se.EnvRooted(es, st, rs, x, meta) & SE.se.EnvRooted(es, st, rs, x, meta):
  sx3.er.trip2(es, st, rs, x, meta, SX.sx.er.dup(es, st, rs, x, meta, h))

# =============================================================================
# Plain tuples: the semantic facts, the make, the two children
# =============================================================================

def sx3.sem.c(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +Ta: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound, +va: Bk.Term, +vb: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +k: Nat, +hk: {El.Eval.steps(k, ds, Bk.Term.Tup{q, Ta, Tb}) == Some{Bk.Term.Tup{q, va, Tb}} : Maybe<Bk.Term>},
  s1: Pr.Steps0(ds, Tb, vb), tb4: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd)
) -> SS.Steps0B(ds, Bk.Term.Tup{q, Ta, Tb}, Bk.Term.Tup{q, va, vb}, bd):
  (+j, hj) = s1
  SE.se.steps0.trans.go(ds, Bk.Term.Tup{q, Ta, Tb}, Bk.Term.Tup{q, va, Tb}, Bk.Term.Tup{q, va, vb}, bd, (k, hk),
    (j, SE.se.steps.tup_b(j, ds, q, va, Tb, vb, hva, hj)), tb4)

def sx3.sem.b(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +Ta: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound, +va: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +k: Nat, +hk: {El.Eval.steps(k, ds, Bk.Term.Tup{q, Ta, Tb}) == Some{Bk.Term.Tup{q, va, Tb}} : Maybe<Bk.Term>},
  tb2: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd), tb3: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd),
  tb4: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd)
) -> sx3.SemB(ds, Bk.Term.Tup{q, Ta, Tb}, Tb, bd, va1 => vb1 => Bk.Term.Tup{q, va1, vb1}, va):
  tbm = SE.se.termbound.step0(ds, Bk.Term.Tup{q, Ta, Tb}, Bk.Term.Tup{q, va, Tb}, bd, tb2,
    SE.se.steps0.of_steps(ds, Bk.Term.Tup{q, Ta, Tb}, Bk.Term.Tup{q, va, Tb}, bd, (k, hk), tb3))
  (SE.se.tb.tup_b(ds, q, va, Tb, bd, hva, tbm),
    (hs => SE.se.eval_stuck.of_steps0(ds, Bk.Term.Tup{q, Ta, Tb}, Bk.Term.Tup{q, va, Tb}, (k, hk), SE.se.stuck.tup_b(ds, q, va, Tb, hva, hs)),
     +vb => +hvb => hsb => sx3.sem.c(ds, q, Ta, Tb, bd, va, vb, hva, k, hk, SE.se.steps0.to_steps(ds, Tb, vb, bd, hsb), tb4)))

def sx3.sem.a(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +Ta: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound,
  +hl: {El.Quan.live(q) == True{} : Bool}, +va: Bk.Term,
  +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  s0: Pr.Steps0(ds, Ta, va),
  tb2: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd), tb3: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd),
  tb4: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd)
) -> sx3.SemB(ds, Bk.Term.Tup{q, Ta, Tb}, Tb, bd, va1 => vb1 => Bk.Term.Tup{q, va1, vb1}, va):
  (+k, hk) = s0
  sx3.sem.b(ds, q, Ta, Tb, bd, va, hva, k, SE.se.steps.tup_a(k, ds, q, Ta, va, Tb, hl, hk), tb2, tb3, tb4)

def sx3.sem.t4(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +Ta: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound,
  +hl: {El.Quan.live(q) == True{} : Bool},
  tbs: SX.sx.TB4(ds, Bk.Term.Tup{q, Ta, Tb}, bd)
) -> sx3.SemA(ds, Bk.Term.Tup{q, Ta, Tb}, Ta, Tb, bd, va1 => vb1 => Bk.Term.Tup{q, va1, vb1}):
  (tb1, p1) = tbs
  (tb2, p2) = p1
  (tb3, tb4) = p2
  (SE.se.tb.tup_a(ds, q, Ta, Tb, bd, hl, tb1),
    (hs => SE.se.stuck.tup_a(ds, q, Ta, Tb, hl, hs),
     +va => +hva => hsa => sx3.sem.a(ds, q, Ta, Tb, bd, hl, va, hva, SE.se.steps0.to_steps(ds, Ta, va, bd, hsa), tb2, tb3, tb4)))

# the semantic facts of a live tuple's two children
def sx3.sem.tup(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +Ta: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound,
  +hl: {El.Quan.live(q) == True{} : Bool},
  tb: SS.TermBound(ds, Bk.Term.Tup{q, Ta, Tb}, bd)
) -> sx3.SemA(ds, Bk.Term.Tup{q, Ta, Tb}, Ta, Tb, bd, va1 => vb1 => Bk.Term.Tup{q, va1, vb1}):
  sx3.sem.t4(ds, q, Ta, Tb, bd, hl, SX.sx.tb.dup4(ds, Bk.Term.Tup{q, Ta, Tb}, bd, tb))

# the make of a tuple from nr and 1+nr into dst
def sx3.mk.tup(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, +q: Bk.Quan,
  +hdl: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hn2: {Nat.is_le(2n+nr, nregs) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  hmk: SE.MakeSS(extra)
) -> @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, Bk.Term.Tup{q, va, vb}, bd) ->
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(Mc.Img.quan(q)), Mc.M.c(Mc.F.value())),
      Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(Mc.Img.quan(q)))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))),
      Mc.M.g(nr), Mc.M.g(1n+nr)), st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  +st1 => +L1 => +va => +vb => +hz => +hh => +hv => +hmem => hrm => +hvm1 => hs =>
    SE.se.op.make_tup(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, q, nr, 1n+nr, dst, va, vb, T, loop_in, st1, L1, os, p_args, rs_caller, sp, fs, bd,
      K.bool.and_i(Nat.is_lt(dst, nr) && Nat.is_le(nr, nr) && Nat.is_lt(nr, 1n+nr), Nat.is_lt(1n+nr, nregs), K.bool.and_i(Nat.is_lt(dst, nr) && Nat.is_le(nr, nr), Nat.is_lt(nr, 1n+nr), K.bool.and_i(Nat.is_lt(dst, nr), Nat.is_le(nr, nr), hdl, SE.se.nat_le_refl(nr)), sx3.lt_s(nr)), SE.se.nat_lt_of_succ_le(1n+nr, nregs, hn2)),
      hfw, hz, hv, hh, hs, hmem, hmk, hrm,
      SX.sx.vm.mp(x, meta, st1, hvm1), SX.sx.vm.rm(x, meta, st1, hvm1), SX.sx.vm.ic(x, meta, st1, hvm1))

# after the first child: the second child, into 1+nr, with nr owned
def sx3.kb2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +env: List<&2, Nat>, +owned: List<&2, Nat>, +a: Bk.Term, +b: Bk.Term, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hnb: {SE.ExprNamesOk(Hp.Cx.ks(x), b) == True{} : Bool},
  +hlb: {SS.LiveVarsOk(es, b, 0n) == True{} : Bool},
  +hn2: {Nat.is_le(2n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +hnwA: {K.Has(SS.OwnItems.regs(os), nr) == False{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  +stA: Cr.Cir.State, +hfaA: {SS.SameFixed(st, stA) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)) == True{} : Bool}, +LA: List<&2, U32>, +va: Bk.Term,
  +hbA: {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && SS.MemOk(x, st, stA, LA, bd) == True{} : Bool},
  +hkA: {SS.Kept(st, stA, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool},
  +e: Bk.Term, her: SS.ERoom(L, e, bd), +hn1: N.Le(1n, Nat.mul(4n, Pg.Term.size(e))), herB: SS.ERoom(LA, b, SS.BdShrink(bd, 1n)),
  semb: sx3.SemB(Hp.Cx.ds(x), T, SX.sx.Tgt(es, b), bd, V, va),
  ihb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  hrB2: SE.se.EnvRooted(es, stA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta) & SE.se.EnvRooted(es, stA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, stA, st1 => sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1)):
  (tbB, p1) = semb
  (liftB, stepsB) = p1
  (hrP, hrI0) = hrB2
  +hpreB = sx3.preB(x, meta, extra, nregs, m0, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, stA, LA, va, mrb, b,
    hep, hag0, h307, hroom, hnb, hlb, hn2, hmrb, hvm, hfaA, hbA, hrP)
  +F1 = sx3.fr.weak(st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA))))
  +EA = sx3.fr.roots(Cg.Cg.ctx.arity(ctx), nr, nr, st, stA, os, p_args, rs_caller, F1, hfn, hfn, hos, hnwA, hplen)
  +hle0 : {Nat.is_le(Nat.add(0n, List.length(&2, El.Arg, p_args)), Cg.Cg.ctx.arity(ctx)) == True{} : Bool} = hplen
  +EP = SE.se.param_rts.frame.go(p_args, 0n, st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, F1,
    SE.se.nat_le_trans(Nat.add(0n, List.length(&2, El.Arg, p_args)), Cg.Cg.ctx.arity(ctx), nr, hle0, sx3.ar_le(Cg.Cg.ctx.arity(ctx), nr, hfn)),
    SE.se.disj_range_of_dst(Cg.Cg.ctx.arity(ctx), nr, List.length(&2, El.Arg, p_args), 0n, hle0, hfn))
  +ho2 : {SS.OwnItems.regs(Con{SS.OwnItem{nr, va}, os}) == Con{nr, owned} : List<&2, Nat>} =
    %ho : {Con{nr, SS.OwnItems.regs(os)} == Con{nr, _} : List<&2, Nat>};
    {==}
  XR.xr.eroom.dup(LA, b, SS.BdShrink(bd, 1n), herB, SS.Exec(x, bd, R.Funcs(extra), sb, stA, st1 => sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1)), herB1 => herB2 =>
  SE.se.exec.wk(x, bd, R.Funcs(extra), sb, stA,
    st1 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, b), SS.BdShrink(bd, 1n), st1),
    st1 => sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1),
    +st1 => qq => sx3.midB(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, cfa, cfb, SX.sx.Tgt(es, b), stA, LA, va, st1, hfn, hfw, K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)), K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA), F1, EA, EP, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hkA,
      hfaA, e, her, hn1, liftB, stepsB, qq),
    MM.mr.exec.shrink(x, bd, 1n, R.Funcs(extra), sb, stA, st1 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, b), SS.BdShrink(bd, 1n), st1), st1 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, 1n+nr, cfb, loop_in, stA, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, b), SS.BdShrink(bd, 1n), st1), st1 => q => q,
    ihb(stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, SS.BdShrink(bd, 1n), loop_in, Unit{}, he, ho2,
      sx3.pre4.shrink(x, meta, nregs, m0, ctx, 2n+nr, mrb, loop_in, stA, LA, es, Con{SS.OwnItem{nr, va}, os}, p_args, rs_caller, sp, fs, bd, 1n, 1n+nr, b, hpreB, herB1),
      MM.mr.tb.shrink(Hp.Cx.ds(x), SX.sx.Tgt(es, b), bd, 1n, tbB), herB2,
      (%Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(stA, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), EA) : SE.se.EnvRooted(es, stA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, _}, x, meta); hrI0)))))

def sx3.kb(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +env: List<&2, Nat>, +owned: List<&2, Nat>, +a: Bk.Term, +b: Bk.Term, +cfa: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hnb: {SE.ExprNamesOk(Hp.Cx.ks(x), b) == True{} : Bool},
  +hlb: {SS.LiveVarsOk(es, b, 0n) == True{} : Bool},
  +hn2: {Nat.is_le(2n+nr, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +hnwA: {K.Has(SS.OwnItems.regs(os), nr) == False{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  semrest: @+va:Bk.Term -> {El.Eval.vals(Hp.Cx.ds(x), va, False{}) == True{} : Bool} -> SS.Steps0B(Hp.Cx.ds(x), SX.sx.Tgt(es, a), va, bd) -> sx3.SemB(Hp.Cx.ds(x), T, SX.sx.Tgt(es, b), bd, V, va),
  ihb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  +e: Bk.Term, her: SS.ERoom(L, e, bd), herM: SS.ERoom(L, e, bd), +hk1: N.Le(Nat.add(1n, Nat.mul(4n, Pg.Term.size(b))), Nat.mul(4n, Pg.Term.size(e))), +hn1: N.Le(1n, Nat.mul(4n, Pg.Term.size(e))),
  +stA: Cr.Cir.State, +hfaA: {SS.SameFixed(st, stA) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)) == True{} : Bool},
  ofA: SS.NonTailPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, nr, cfa, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, a), SS.BdShrink(bd, Nat.add(1n, Nat.mul(4n, Pg.Term.size(b)))), stA)
) -> SS.Exec(x, bd, R.Funcs(extra), sb, stA, st1 => sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1)):
  (+LA, p1) = ofA
  (+va, p2) = p1
  (hbA_raw, p3) = p2
  (hsA, hkA_raw) = p3
  +hkA : {SS.Kept(st, stA, SX.sx.Roots(st, os, p_args, rs_caller)) == True{} : Bool} = hkA_raw
  +kA = Nat.add(1n, Nat.mul(4n, Pg.Term.size(b)))
  +hbS : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && SS.MemOk(x, st, stA, LA, SS.BdShrink(bd, kA)) == True{} : Bool} = hbA_raw
  +hmA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, SS.BdShrink(bd, kA)), hbS)
  +hbA : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}) && SS.MemOk(x, st, stA, LA, bd) == True{} : Bool} = K.bool.and_i(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, SS.BdShrink(bd, kA)), hbS), MM.mr.mem.wk(x, st, stA, LA, bd, kA, hmA))
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hcA = K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))
  +UI = Hp.V.img(x, Lg.St.cells(stA), Mc.I.lab(Mc.N.unit()))
  +UH = SS.V.held.at(x, meta, stA, Mc.I.lab(Mc.N.unit()), 0n, Bk.Term.Lab{Pg.Program.name.unit()})
  +UA = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(stA)), Lg.St.cells(stA), Mc.I.lab(Mc.N.unit())), x, stA, LA)
  +hU = K.bool.and_r(UI, UH, K.bool.and_l(UI && UH, UA, UR.ur.unit(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, hcA)))
  sx3.kb2(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, env, owned, a, b, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, he, ho, hep, hag0, h307, hroom, hnb, hlb, hn2, hmrb, hnwA, hfw, hfn, hos, hnw, hplen, harn, hvm, stA, hfaA, LA, va, hbA, hkA, e, herM, hn1, PM.pm.eroom.next(x, st, stA, L, LA, e, b, bd, kA, 1n, her, hk1, hmA, N.le_refl(kA)), semrest(va, K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)), MM.mr.s0.wk(Hp.Cx.ds(x), SX.sx.Tgt(es, a), va, bd, kA, hsA)), ihb,
    SX.sx.er.dup(es, stA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, x, meta,
      SE.se.env_rooted.cons(es, stA, Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller), x, meta,
        SE.se.env_rooted.kept(es, x, meta, nregs, st, stA, L, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs,
          SX.sx.vm.mp(x, meta, st, hvm), SX.sx.vm.rm(x, meta, stA, SX.sx.vm.frame(x, meta, st, stA, hfaA, hvm)), SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
          sx3.fr.weak(st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), va, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, va}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 2n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), va, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))),
          sx3.env_disj(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, nr, SE.se.nat_le_refl(nr), hfn, henv),
          sx3.env_lt(es, x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, hfn, henv), hkA, hU, K.bool.and_r(SS.SameFixed(st, stA), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)), hfaA), hroot))))

# two children (into nr, then 1+nr with nr owned), then a make: Cg.out.join_tup / join_con
def sx3.pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term, -V: Bk.Term -> Bk.Term -> Bk.Term, +env: List<&2, Nat>, +owned: List<&2, Nat>, +a: Bk.Term, +b: Bk.Term,
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +hnta: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +mk: Cr.Cir.Stmt,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hna: {SE.ExprNamesOk(Hp.Cx.ks(x), a) == True{} : Bool},
  +hla: {SS.LiveVarsOk(es, a, 0n) == True{} : Bool},
  +hnb: {SE.ExprNamesOk(Hp.Cx.ks(x), b) == True{} : Bool},
  +hlb: {SS.LiveVarsOk(es, b, 0n) == True{} : Bool},
  +hn2: {Nat.is_le(2n+nr, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +hmrb: {Nat.is_le(mrb, nregs) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hnw: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +harn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  iha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}),
  ihb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb}),
  sem: sx3.SemA(Hp.Cx.ds(x), T, SX.sx.Tgt(es, a), SX.sx.Tgt(es, b), bd, V),
  mkf: @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, V(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), mk, st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)),
  hrs: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) & SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) & SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  +e: Bk.Term, her: SS.ERoom(L, e, bd),
  +hsz: N.Le(Nat.add(Nat.add(1n, Nat.mul(4n, Pg.Term.size(b))), Nat.mul(4n, Pg.Term.size(a))), Nat.mul(4n, Pg.Term.size(e)))
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), mk), st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  (tbA, p1) = sem
  (liftA, semrest) = p1
  (hrA, pr) = hrs
  (hrI, hrK) = pr
  +hpreA = sx3.preA(x, meta, extra, nregs, m0, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, mra, a,
    hep, hag0, h307, hroom, hmem, hna, hla, hn2, hmra, hvm, hrA)
  +hnwA = K.bool.not_t(K.Has(SS.OwnItems.regs(os), nr), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 2n+nr), Bool.not(K.Has(SS.OwnItems.regs(os), nr)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 2n+nr) && Bool.not(K.Has(SS.OwnItems.regs(os), nr)), Bool.not(K.Has(SS.EnvItems.regs(es), nr)), K.bool.and_r(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, nr, es, os), K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, nr, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), a), K.bool.and_l(SX.sx.Pre(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 2n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), a), SS.LiveVarsOk(es, a, 0n), hpreA))))))
  +kA = Nat.add(1n, Nat.mul(4n, Pg.Term.size(b)))
  +hk1 = XR.xr.sz.k1(kA, Nat.mul(4n, Pg.Term.size(a)), Nat.mul(4n, Pg.Term.size(e)), hsz)
  +hn1 = XR.xr.sz.n1(Nat.mul(4n, Pg.Term.size(b)), Nat.mul(4n, Pg.Term.size(e)), hk1)
  XR.xr.eroom.dup4(L, e, bd, her, SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), mk), st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2)), herA1 => herA2 => herK => herM =>
  SE.se.exec.seq_if(cfa || cfb, x, bd, R.Funcs(extra), Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), mk, st,
    st1 => sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, st2),
    XR.xr.seq.gs(cfa, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 2n+nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, a), bd, kA, sa, sb,
      st1 => sx3.Mid(x, meta, nregs, ctx, nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, T, bd, V, st1), harn,
      iha(st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, kA), loop_in, Unit{}, he, ho,
        sx3.pre4.shrink(x, meta, nregs, m0, ctx, 2n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, kA, nr, a, hpreA, PM.pm.eroom.child(L, e, a, bd, kA, herA1, hsz)),
        MM.mr.tb.shrink(Hp.Cx.ds(x), SX.sx.Tgt(es, a), bd, kA, tbA), PM.pm.eroom.child(L, e, a, bd, kA, herA2, hsz), hrI),
      +stA => +hfaA => ofA => sx3.kb(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, env, owned, a, b, cfa, sb, mrb, dpb, cfb, ueb, ulb, hntb, he, ho, hep, hag0, h307, hroom, hnb, hlb, hn2, hmrb, hnwA, hfw, hfn, hos, hnw, hplen, harn, hvm, semrest, ihb, hrK, e, herK, herM, hk1, hn1, stA, hfaA, ofA),
      sx3.fla(cfa, cfb, x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, SX.sx.Tgt(es, a), kA, liftA)),
    +st1 => mid => sx3.cont(cfa || cfb, x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, T, V, mk, st1, mid, mkf, hfw, hfn, hos, hnw, hplen, harn, hvm)))

# the statement of a live tuple, run from a state that holds the precondition
def sx3.plain.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +hnta: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +hma: {Nat.is_le(2n+nr, mra) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Tup{q, a, b}) && SS.LiveVarsOk(es, Bk.Term.Tup{q, a, b}, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{q, a, b}), bd),
  her: SS.ERoom(L, Bk.Term.Tup{q, a, b}, bd),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  iha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}),
  ihb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(Mc.Img.quan(q)), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(Mc.Img.quan(q)))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr))), st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{q, a, b}), bd, st2)):
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{q, a, b}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hmr = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hdf = SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{q, a, b}, hpre)
  +hnm = SX.sx.pe.names(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{q, a, b}, hpre)
  +hlv = sx3.lvo.tup(es, q, a, b, 0n, hl, SX.sx.pe.lvo(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{q, a, b}, hpre))
  +hfn = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hmra = SE.se.nat_max_le_l(mra, mrb, nregs, SE.se.nat_max_le_l(Cg.Cg.nat_max(mra, mrb), 1n+dst, nregs, hmr))
  +hmrb = SE.se.nat_max_le_r(mra, mrb, nregs, SE.se.nat_max_le_l(Cg.Cg.nat_max(mra, mrb), 1n+dst, nregs, hmr))
  +hn2 = SE.se.nat_le_trans(2n+nr, mra, nregs, hma, hmra)
  +hfw = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hdl = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hnw = K.bool.not_t(K.Has(SS.OwnItems.regs(os), dst), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  sx3.pair(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, SX.sx.Tgt(es, Bk.Term.Tup{q, a, b}), va1 => vb1 => Bk.Term.Tup{q, va1, vb1}, env, owned, a, b, sa, mra, dpa, cfa, uea, ula, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb,
    Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(Mc.Img.quan(q)), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(Mc.Img.quan(q)))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr)),
    he, ho, hep, SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
    K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), a), SE.ExprNamesOk(Hp.Cx.ks(x), b), hnm), K.bool.and_l(SS.LiveVarsOk(es, a, 0n), SS.LiveVarsOk(es, b, 0n), hlv),
    K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), a), SE.ExprNamesOk(Hp.Cx.ks(x), b), hnm), K.bool.and_r(SS.LiveVarsOk(es, a, 0n), SS.LiveVarsOk(es, b, 0n), hlv),
    hn2, hmra, hmrb,
    hfw, hfn, SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hnw,
    sx3.plen(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)),
    SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, hfn, hnrle), hvm,
    iha, ihb,
    sx3.sem.tup(Hp.Cx.ds(x), q, SX.sx.Tgt(es, a), SX.sx.Tgt(es, b), bd, hl, tb),
    sx3.mk.tup(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, SX.sx.Tgt(es, Bk.Term.Tup{q, a, b}), q, hdl, hn2, hfw, sx3.op.make(x, meta, extra, m0, ctx, op)),
    sx3.er.trip(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, hroot), Bk.Term.Tup{q, a, b}, her, XR.xr.sz.two(1n, Pg.Term.size(a), Pg.Term.size(b), XR.xr.le14()))

def sx3.plain.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +hnta: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +hma: {Nat.is_le(2n+nr, mra) == True{} : Bool},
  iha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}),
  ihb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})
) -> sx3.NtOkR(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Tup{q, a, b}, dst, Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(Mc.Img.quan(q)), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(Mc.Img.quan(q)))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr))), Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), cfa || cfb):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => hroot => op =>
    sx3.plain.go(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, a, b, dst, hl, sa, mra, dpa, cfa, uea, ula, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb, hma, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, hroot, op, iha, ihb)

def sx3.plain.c(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  oa: Cg.Cg.Out, ob: Cg.Cg.Out,
  ha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, oa),
  hma: MR.sxm.MrE(2n+nr, Some{oa}),
  hb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, ob),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)):
  match oa ob ha hma hb:
    case Cg.Cg.Out{+sa, +mra, +dpa, +cfa, +uea, +ula, +hnta} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb} ha hma hb:
      sx3.leafr(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst, Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(Mc.Img.quan(q)), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(Mc.Img.quan(q)))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr))), Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), U32.max(dpa, dpb), cfa || cfb, False{}, False{}, hnta || hntb, kit,
        sx3.plain.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, q, a, b, dst, hl, sa, mra, dpa, cfa, uea, ula, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb, hma, ha, hb))

def sx3.plain.b(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  oa: Cg.Cg.Out,
  ha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, oa),
  hma: MR.sxm.MrE(2n+nr, Some{oa}),
  mb: Maybe<&2, Cg.Cg.Out>,
  hb: SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, mb),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.bind_out(mb, ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))):
  match mb hb:
    case None{} _:
      Unit{}
    case Some{ob} hb:
      sx3.plain.c(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, hl, oa, ob, ha, hma, hb, kit)

def sx3.plain.a(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat,
  +hl: {El.Quan.live(q) == True{} : Bool},
  ma: Maybe<&2, Cg.Cg.Out>,
  ha: SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, ma),
  hma: MR.sxm.MrE(2n+nr, ma),
  rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.bind_out(ma, oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))):
  match ma ha hma:
    case None{} _ _:
      Unit{}
    case Some{oa} ha hma:
      sx3.plain.b(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, hl, oa, ha, hma, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})),
        rec2(env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr}), kit)

# =============================================================================
# Con tuples: the shape, the semantic facts, the make
# =============================================================================

def sx3.cp.h(m: Maybe<&2, Cg.Cg.ConParts>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{Cg.Cg.ConParts{h, _}}:
      h

def sx3.cp.t(m: Maybe<&2, Cg.Cg.ConParts>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{Cg.Cg.ConParts{_, t}}:
      t

def sx3.unit_ok(u: Bk.Term, +h: {Mc.Img.is_unit(u) == True{} : Bool}) -> {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}:
  match u:
    case Bk.Term.Var{_}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Ref{_}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Typ{_}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Min{_, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Prj{_}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Enu{_}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Lab{+k}:
      %SE.se.name_eq_ok(k, Pg.Program.name.unit(), h) : {Bk.Term.Lab{k} == Bk.Term.Lab{_} : Bk.Term}
      {==}
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}, h)


def sx3.con.inv2(c: Bool, +k: List<&2, Word(8n)>, +h2: Bk.Term, +tl2: Bk.Term, +u: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +hcq: {Sd.Name.is_eq(k, Pg.Program.name.con()) && Mc.Img.is_unit(u) == c : Bool},
  +hc: {Mc.Img.maybe_if(Cg.Cg.ConParts, c, _ => Some{Cg.Cg.ConParts{h2, tl2}}, _ => None{}) == Some{Cg.Cg.ConParts{h, tl}} : Maybe<&2, Cg.Cg.ConParts>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  match c:
    case False{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case True{}:
      +eh : {h2 == h : Bk.Term} = Equal.cong(Maybe<&2, Cg.Cg.ConParts>, Bk.Term, m => sx3.cp.h(m), Some{Cg.Cg.ConParts{h2, tl2}}, Some{Cg.Cg.ConParts{h, tl}}, hc)
      +et : {tl2 == tl : Bk.Term} = Equal.cong(Maybe<&2, Cg.Cg.ConParts>, Bk.Term, m => sx3.cp.t(m), Some{Cg.Cg.ConParts{h2, tl2}}, Some{Cg.Cg.ConParts{h, tl}}, hc)
      +ek = SE.se.name_eq_ok(k, Pg.Program.name.con(), K.bool.and_l(Sd.Name.is_eq(k, Pg.Program.name.con()), Mc.Img.is_unit(u), hcq))
      +eu = sx3.unit_ok(u, K.bool.and_r(Sd.Name.is_eq(k, Pg.Program.name.con()), Mc.Img.is_unit(u), hcq))
      %ek : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
      %eh : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
      %et : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
      %eu : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{Bk.Quan.Q1{}, tl2, _}}} : Bk.Term}
      {==}

def sx3.con.inv.q3(+k: List<&2, Word(8n)>, +h2: Bk.Term, +tl2: Bk.Term, +u: Bk.Term, +q3: Bk.Quan, +h: Bk.Term, +tl: Bk.Term,
  +hc: {Cg.Cg.as_con(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{q3, tl2, u}}}) == Some{Cg.Cg.ConParts{h, tl}} : Maybe<&2, Cg.Cg.ConParts>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{q3, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  match q3:
    case Bk.Quan.Q0{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{q3, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Quan.Q2{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, Bk.Term.Tup{q3, tl2, u}}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Quan.Q1{}:
      sx3.con.inv2(Sd.Name.is_eq(k, Pg.Program.name.con()) && Mc.Img.is_unit(u), k, h2, tl2, u, h, tl, {==}, hc)

def sx3.con.inv.r(+k: List<&2, Word(8n)>, +h2: Bk.Term, +r: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +hc: {Cg.Cg.as_con(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}}) == Some{Cg.Cg.ConParts{h, tl}} : Maybe<&2, Cg.Cg.ConParts>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  match r:
    case Bk.Term.Var{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Ref{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Ann{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Typ{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Min{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.All{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Lam{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.App{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Tup{+q3, +tl2, +u}:
      sx3.con.inv.q3(k, h2, tl2, u, q3, h, tl, hc)
    case Bk.Term.Prj{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Enu{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Lab{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Efq{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Rfl{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))

def sx3.con.inv.q2(+k: List<&2, Word(8n)>, +h2: Bk.Term, +r: Bk.Term, +q2: Bk.Quan, +h: Bk.Term, +tl: Bk.Term,
  +hc: {Cg.Cg.as_con(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, h2, r}}) == Some{Cg.Cg.ConParts{h, tl}} : Maybe<&2, Cg.Cg.ConParts>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  match q2:
    case Bk.Quan.Q0{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Quan.Q2{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, h2, r}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Quan.Q1{}:
      sx3.con.inv.r(k, h2, r, h, tl, hc)

def sx3.con.inv.b(+k: List<&2, Word(8n)>, +b: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +hc: {Cg.Cg.as_con(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}) == Some{Cg.Cg.ConParts{h, tl}} : Maybe<&2, Cg.Cg.ConParts>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  match b:
    case Bk.Term.Var{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Ref{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Ann{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Typ{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Min{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.All{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Lam{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.App{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Tup{+q2, +h2, +r}:
      sx3.con.inv.q2(k, h2, r, q2, h, tl, hc)
    case Bk.Term.Prj{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Enu{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Lab{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Efq{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Rfl{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))

def sx3.con.inv.a(+b: Bk.Term, +a: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +hc: {Cg.Cg.as_con(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{Cg.Cg.ConParts{h, tl}} : Maybe<&2, Cg.Cg.ConParts>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  match a:
    case Bk.Term.Var{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Ref{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Ann{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Typ{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Min{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.All{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Lam{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.App{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Tup{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Prj{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Enu{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Lab{+k}:
      sx3.con.inv.b(k, b, h, tl, hc)
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Efq{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Rfl{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))

# a term that Cg.as_con splits is a Con cell
def sx3.con.inv(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +h: Bk.Term, +tl: Bk.Term,
  +hc: {Cg.Cg.as_con(Bk.Term.Tup{q, a, b}) == Some{Cg.Cg.ConParts{h, tl}} : Maybe<&2, Cg.Cg.ConParts>}
) -> {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      Empty.absurd({Bk.Term.Tup{q, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Quan.Q2{}:
      Empty.absurd({Bk.Term.Tup{q, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}, (%hc : K.maybe.T(Cg.Cg.ConParts, _); Unit{}))
    case Bk.Quan.Q1{}:
      sx3.con.inv.a(b, a, h, tl, hc)


# =============================================================================
# Con cells: the semantic facts of the two children
# =============================================================================

def sx3.semc.c(+ds: List<&2, Bk.Def>, +L: Bk.Term, +Ta: Bk.Term, +Tb: Bk.Term, +U: Bk.Term, +bd: SS.Bound, +va: Bk.Term, +vb: Bk.Term, +hL: {El.Eval.vals(ds, L, False{}) == True{} : Bool}, +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +k: Nat, +hk: {El.Eval.steps(k, ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}} : Maybe<Bk.Term>},
  s1: Pr.Steps0(ds, Tb, vb), tb4: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd)
) -> SS.Steps0B(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, vb, U}}}, bd):
  (+j, hj) = s1
  SE.se.steps0.trans.go(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, vb, U}}}, bd, (k, hk),
    (j, SE.se.steps.tup_b(j, ds, Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, vb, U}}, hL,
      SE.se.steps.tup_b(j, ds, Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}, Bk.Term.Tup{Bk.Quan.Q1{}, vb, U}, hva,
        SE.se.steps.tup_a(j, ds, Bk.Quan.Q1{}, Tb, vb, U, {==}, hj)))), tb4)

def sx3.semc.b(+ds: List<&2, Bk.Def>, +L: Bk.Term, +Ta: Bk.Term, +Tb: Bk.Term, +U: Bk.Term, +bd: SS.Bound, +va: Bk.Term, +hL: {El.Eval.vals(ds, L, False{}) == True{} : Bool}, +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  +k: Nat, +hk: {El.Eval.steps(k, ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}} : Maybe<Bk.Term>},
  tb2: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd), tb3: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd), tb4: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd)
) -> sx3.SemB(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Tb, bd, va1 => vb1 => Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va1, Bk.Term.Tup{Bk.Quan.Q1{}, vb1, U}}}, va):
  tbm = SE.se.termbound.step0(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd, tb2, SE.se.steps0.of_steps(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd, (k, hk), tb3))
  (SE.se.tb.tup_a(ds, Bk.Quan.Q1{}, Tb, U, bd, {==}, SE.se.tb.tup_b(ds, Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}, bd, hva, SE.se.tb.tup_b(ds, Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}, bd, hL, tbm))),
    (hs => SE.se.eval_stuck.of_steps0(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, (k, hk),
        SE.se.stuck.tup_b(ds, Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}, hL, SE.se.stuck.tup_b(ds, Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}, hva, SE.se.stuck.tup_a(ds, Bk.Quan.Q1{}, Tb, U, {==}, hs)))),
     +vb => +hvb => hsb => sx3.semc.c(ds, L, Ta, Tb, U, bd, va, vb, hL, hva, k, hk, SE.se.steps0.to_steps(ds, Tb, vb, bd, hsb), tb4)))

def sx3.semc.a(+ds: List<&2, Bk.Def>, +L: Bk.Term, +Ta: Bk.Term, +Tb: Bk.Term, +U: Bk.Term, +bd: SS.Bound, +hL: {El.Eval.vals(ds, L, False{}) == True{} : Bool}, +va: Bk.Term, +hva: {El.Eval.vals(ds, va, False{}) == True{} : Bool},
  s0: Pr.Steps0(ds, Ta, va), tb2: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd), tb3: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd), tb4: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd)
) -> sx3.SemB(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Tb, bd, va1 => vb1 => Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va1, Bk.Term.Tup{Bk.Quan.Q1{}, vb1, U}}}, va):
  (+k, hk) = s0
  sx3.semc.b(ds, L, Ta, Tb, U, bd, va, hL, hva, k,
    SE.se.steps.tup_b(k, ds, Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}, Bk.Term.Tup{Bk.Quan.Q1{}, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}, hL, SE.se.steps.tup_a(k, ds, Bk.Quan.Q1{}, Ta, va, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}, {==}, hk)),
    tb2, tb3, tb4)

def sx3.semc.t4(+ds: List<&2, Bk.Def>, +L: Bk.Term, +Ta: Bk.Term, +Tb: Bk.Term, +U: Bk.Term, +bd: SS.Bound, +hL: {El.Eval.vals(ds, L, False{}) == True{} : Bool}, tbs: SX.sx.TB4(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, bd)
) -> sx3.SemA(ds, Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}}, Ta, Tb, bd, va1 => vb1 => Bk.Term.Tup{Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, va1, Bk.Term.Tup{Bk.Quan.Q1{}, vb1, U}}}):
  (tb1, p1) = tbs
  (tb2, p2) = p1
  (tb3, tb4) = p2
  (SE.se.tb.tup_a(ds, Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}, bd, {==}, SE.se.tb.tup_b(ds, Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}, bd, hL, tb1)),
    (hs => SE.se.stuck.tup_b(ds, Bk.Quan.Q1{}, L, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}}, hL, SE.se.stuck.tup_a(ds, Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, U}, {==}, hs)),
     +va => +hva => hsa => sx3.semc.a(ds, L, Ta, Tb, U, bd, hL, va, hva, SE.se.steps0.to_steps(ds, Ta, va, bd, hsa), tb2, tb3, tb4)))

# the semantic facts of a Con cell's two children
def sx3.semc(+ds: List<&2, Bk.Def>, +Ta: Bk.Term, +Tb: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, Bk.Term.Lab{Pg.Program.name.unit()}}}}, bd)
) -> sx3.SemA(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, Bk.Term.Lab{Pg.Program.name.unit()}}}}, Ta, Tb, bd, va1 => vb1 => Hp.V.con(va1, vb1)):
  sx3.semc.t4(ds, Bk.Term.Lab{Pg.Program.name.con()}, Ta, Tb, Bk.Term.Lab{Pg.Program.name.unit()}, bd, {==}, SX.sx.tb.dup4(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, Ta, Bk.Term.Tup{Bk.Quan.Q1{}, Tb, Bk.Term.Lab{Pg.Program.name.unit()}}}}, bd, tb))

# the make of a Con cell from nr and 1+nr into dst
def sx3.mk.con(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +T: Bk.Term,
  +hdl: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hn2: {Nat.is_le(2n+nr, nregs) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  hmk: SE.MakeSS(extra)
) -> @+st1:Cr.Cir.State -> @+L1:List<&2, U32> -> @+va:Bk.Term -> @+vb:Bk.Term ->
    {U32.is_zero(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} ->
    {SS.CgH(x, meta, nregs, st1, L1, Con{Hp.Rt{Lg.St.reg(st1, 1n+nr), 0n, vb}, Con{Hp.Rt{Lg.St.reg(st1, nr), 0n, va}, SX.sx.Roots(st1, os, p_args, rs_caller)}}, sp, fs, []) == True{} : Bool} ->
    {El.Eval.vals(Hp.Cx.ds(x), va, False{}) && El.Eval.vals(Hp.Cx.ds(x), vb, False{}) == True{} : Bool} ->
    {SS.MemOk(x, st1, st1, L1, bd) == True{} : Bool} -> SE.BdRoom(x, 1n, L1, bd) -> {SX.sx.VmF(x, meta, st1) == True{} : Bool} ->
    SS.Steps0B(Hp.Cx.ds(x), T, Hp.V.con(va, vb), bd) ->
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
      Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(1))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))),
      Mc.M.g(nr), Mc.M.g(1n+nr)), st1, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, st1, os, p_args, rs_caller, sp, fs, T, bd, st2)):
  +st1 => +L1 => +va => +vb => +hz => +hh => +hv => +hmem => hrm => +hvm1 => hs =>
    SE.se.op.make_con(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, 1n+nr, dst, va, vb, T, loop_in, st1, L1, os, p_args, rs_caller, sp, fs, bd,
      K.bool.and_i(Nat.is_lt(dst, nr) && Nat.is_le(nr, nr) && Nat.is_lt(nr, 1n+nr), Nat.is_lt(1n+nr, nregs), K.bool.and_i(Nat.is_lt(dst, nr) && Nat.is_le(nr, nr), Nat.is_lt(nr, 1n+nr), K.bool.and_i(Nat.is_lt(dst, nr), Nat.is_le(nr, nr), hdl, SE.se.nat_le_refl(nr)), sx3.lt_s(nr)), SE.se.nat_lt_of_succ_le(1n+nr, nregs, hn2)),
      hfw, hz, hv, hh, hs, hmem, hmk, hrm,
      SX.sx.vm.mp(x, meta, st1, hvm1), SX.sx.vm.rm(x, meta, st1, hvm1), SX.sx.vm.ic(x, meta, st1, hvm1))

# the statement of a Con cell, run from a state that holds the precondition
def sx3.con.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +a: Bk.Term, +b: Bk.Term, +dst: Nat,
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +hnta: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +hma: {Nat.is_le(2n+nr, mra) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}) && SS.LiveVarsOk(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}), bd),
  her: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, bd),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  iha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}),
  ihb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(1))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr))), st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfa || cfb, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}), bd, st2)):
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hmr = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hdf = SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, hpre)
  +hnm = SX.sx.pe.names(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, hpre)
  +nX = K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Lab{Pg.Program.name.con()}), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}), hnm)
  +na = K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), a), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}), nX)
  +nb = K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), b), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Lab{Pg.Program.name.unit()}), K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), a), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}), nX))
  +lX = K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Lab{Pg.Program.name.con()}, 0n), SS.LiveVarsOk(es, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}, 0n), sx3.lvo.tup(es, Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}, 0n, {==}, SX.sx.pe.lvo(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, hpre)))
  +lY = sx3.lvo.tup(es, Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}, 0n, {==}, lX)
  +la = K.bool.and_l(SS.LiveVarsOk(es, a, 0n), SS.LiveVarsOk(es, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}, 0n), lY)
  +lb = K.bool.and_l(SS.LiveVarsOk(es, b, 0n), SS.LiveVarsOk(es, Bk.Term.Lab{Pg.Program.name.unit()}, 0n), sx3.lvo.tup(es, Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}, 0n, {==}, K.bool.and_r(SS.LiveVarsOk(es, a, 0n), SS.LiveVarsOk(es, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}, 0n), lY)))
  +hfn = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hmra = SE.se.nat_max_le_l(mra, mrb, nregs, SE.se.nat_max_le_l(Cg.Cg.nat_max(mra, mrb), 1n+dst, nregs, hmr))
  +hmrb = SE.se.nat_max_le_r(mra, mrb, nregs, SE.se.nat_max_le_l(Cg.Cg.nat_max(mra, mrb), 1n+dst, nregs, hmr))
  +hn2 = SE.se.nat_le_trans(2n+nr, mra, nregs, hma, hmra)
  +hfw = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hdl = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hnw = K.bool.not_t(K.Has(SS.OwnItems.regs(os), dst), K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  sx3.pair(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}), va1 => vb1 => Hp.V.con(va1, vb1), env, owned, a, b, sa, mra, dpa, cfa, uea, ula, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb,
    Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(1))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr)),
    he, ho, hep, SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
    na, la, nb, lb,
    hn2, hmra, hmrb,
    hfw, hfn, SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hnw,
    sx3.plen(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)),
    SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, hfn, hnrle), hvm,
    iha, ihb,
    sx3.semc(Hp.Cx.ds(x), SX.sx.Tgt(es, a), SX.sx.Tgt(es, b), bd, tb),
    sx3.mk.con(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}), hdl, hn2, hfw, sx3.op.make(x, meta, extra, m0, ctx, op)),
    sx3.er.trip(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, hroot), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, her, XR.xr.sz.con(a, b, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Lab{Pg.Program.name.unit()}))

def sx3.con.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +a: Bk.Term, +b: Bk.Term, +dst: Nat,
  +sa: Cr.Cir.Stmt, +mra: Nat, +dpa: U32, +cfa: Bool, +uea: Bool, +ula: Bool, +hnta: Bool,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  +hma: {Nat.is_le(2n+nr, mra) == True{} : Bool},
  iha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, Cg.Cg.Out{sa, mra, dpa, cfa, uea, ula, hnta}),
  ihb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})
) -> sx3.NtOkR(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, dst, Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(1))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr))), Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), cfa || cfb):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => hroot => op =>
    sx3.con.go(x, meta, extra, nregs, m0, ctx, env, owned, nr, a, b, dst, sa, mra, dpa, cfa, uea, ula, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb, hma, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, hroot, op, iha, ihb)

def sx3.con.c(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat,
  oa: Cg.Cg.Out, ob: Cg.Cg.Out,
  ha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, oa),
  hma: MR.sxm.MrE(2n+nr, Some{oa}),
  hb: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, ob),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, dst,
       Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oa, ob)):
  match oa ob ha hma hb:
    case Cg.Cg.Out{+sa, +mra, +dpa, +cfa, +uea, +ula, +hnta} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb} ha hma hb:
      sx3.leafr(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, dst, Cg.Cg.seq_if(cfa || cfb, Cg.Cg.ctx.arity(ctx), Cg.Cg.seq_if(cfa, Cg.Cg.ctx.arity(ctx), sa, sb), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(nr), Mc.M.g(1n+nr), Mc.M.c(1))), Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(nr)), Mc.M.fv(Mc.M.g(1n+nr))), Mc.M.c(13))), Mc.M.g(nr), Mc.M.g(1n+nr))), Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), U32.max(dpa, dpb), cfa || cfb, False{}, False{}, hnta || hntb, kit,
        sx3.con.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, a, b, dst, sa, mra, dpa, cfa, uea, ula, hnta, sb, mrb, dpb, cfb, ueb, ulb, hntb, hma, ha, hb))

def sx3.con.b(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat,
  oa: Cg.Cg.Out,
  ha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, oa),
  hma: MR.sxm.MrE(2n+nr, Some{oa}),
  mb: Maybe<&2, Cg.Cg.Out>,
  hb: SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, Con{nr, owned}, 2n+nr, False{}, b, 1n+nr, mb),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, dst,
       Cg.Cg.bind_out(mb, ob => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oa, ob))):
  match mb hb:
    case None{} _:
      Unit{}
    case Some{ob} hb:
      sx3.con.c(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, b, dst, f, oa, ob, ha, hma, hb, kit)

def sx3.con.a(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat,
  ma: Maybe<&2, Cg.Cg.Out>,
  ha: SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 2n+nr, False{}, a, nr, ma),
  hma: MR.sxm.MrE(2n+nr, ma),
  rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Lab{Pg.Program.name.unit()}}}}, dst,
       Cg.Cg.bind_out(ma, oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oa, ob)))):
  match ma ha hma:
    case None{} _ _:
      Unit{}
    case Some{oa} ha hma:
      sx3.con.b(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, a, b, dst, f, oa, ha, hma, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})),
        rec2(env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr}), kit)

# =============================================================================
# Static singletons (Nil, True, False, LT, EQ, GT): a set of the static cell
# =============================================================================

# the static singletons: the image cell, as a closed value
def sx3.mget(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{v}:
      v
    case None{}:
      0

def sx3.si.core(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, v) == True{} : Bool},
  +hcl: {SIR.sir.Closed(v) == True{} : Bool},
  +hv: {El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool}
) -> {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) &&
    El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool}:
  K.bool.and_i(Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), El.Eval.vals(Hp.Cx.ds(x), v, False{}),
    OPS3.ops3.img.root(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, c, v, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), hat, hcl), hv)

def sx3.si.leaf(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32, +kn: List<&2, Word(8n)>, +cc: U32,
  +ek: {k == kn : List<&2, Word(8n)>},
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +esc: {cc == sc : U32},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), cc, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kn}, Bk.Term.Lab{Pg.Program.name.unit()}}) == True{} : Bool}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  %Equal.sym(List<&2, Word(8n)>, k, kn, ek) : {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, u}), False{}) == True{} : Bool}
  %Equal.sym(Bk.Term, u, Bk.Term.Lab{Pg.Program.name.unit()}, eu) : {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kn}, _})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kn}, _}), False{}) == True{} : Bool}
  %esc : {Hp.V.img(x, Lg.St.cells(st), _) && SS.V.held.at(x, meta, st, _, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kn}, Bk.Term.Lab{Pg.Program.name.unit()}})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), _), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kn}, Bk.Term.Lab{Pg.Program.name.unit()}}), False{}) == True{} : Bool}
  sx3.si.core(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, cc, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{kn}, Bk.Term.Lab{Pg.Program.name.unit()}}, hep, hat, {==}, {==})

def sx3.si.n6(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hs: {None{} == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))

def sx3.si.n5(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hb: {Sd.Name.is_eq(k, Mc.Img.name.gt()) == b : Bool},
  +hs: {Mc.Img.maybe_if(U32, b, _ => Some{Mc.I.gt()}, _ => None{}) == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  match b:
    case True{}:
      sx3.si.leaf(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, Mc.Img.name.gt(), Mc.I.gt(), SE.se.name_eq_ok(k, Mc.Img.name.gt(), hb), eu,
        Equal.cong(Maybe<&2, U32>, U32, m => sx3.mget(m), Some{Mc.I.gt()}, Some{sc}, hs), hep,
        OPS3.ops3.fx24(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(st), OPS3.ops3.fix_imgok(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))))))
    case False{}:
      sx3.si.n6(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, eu, hep, hs)

def sx3.si.n4(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hb: {Sd.Name.is_eq(k, Mc.Img.name.eq()) == b : Bool},
  +hs: {Mc.Img.maybe_if(U32, b, _ => Some{Mc.I.eq()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.gt()), _ => Some{Mc.I.gt()}, _ => None{})) == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  match b:
    case True{}:
      sx3.si.leaf(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, Mc.Img.name.eq(), Mc.I.eq(), SE.se.name_eq_ok(k, Mc.Img.name.eq(), hb), eu,
        Equal.cong(Maybe<&2, U32>, U32, m => sx3.mget(m), Some{Mc.I.eq()}, Some{sc}, hs), hep,
        OPS3.ops3.fx23(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(st), OPS3.ops3.fix_imgok(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))))))
    case False{}:
      sx3.si.n5(Sd.Name.is_eq(k, Mc.Img.name.gt()), x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, eu, hep, {==}, hs)

def sx3.si.n3(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hb: {Sd.Name.is_eq(k, Mc.Img.name.lt()) == b : Bool},
  +hs: {Mc.Img.maybe_if(U32, b, _ => Some{Mc.I.lt()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.eq()), _ => Some{Mc.I.eq()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.gt()), _ => Some{Mc.I.gt()}, _ => None{}))) == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  match b:
    case True{}:
      sx3.si.leaf(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, Mc.Img.name.lt(), Mc.I.lt(), SE.se.name_eq_ok(k, Mc.Img.name.lt(), hb), eu,
        Equal.cong(Maybe<&2, U32>, U32, m => sx3.mget(m), Some{Mc.I.lt()}, Some{sc}, hs), hep,
        OPS3.ops3.fx22(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(st), OPS3.ops3.fix_imgok(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))))))
    case False{}:
      sx3.si.n4(Sd.Name.is_eq(k, Mc.Img.name.eq()), x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, eu, hep, {==}, hs)

def sx3.si.n2(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hb: {Sd.Name.is_eq(k, Pg.Program.name.false()) == b : Bool},
  +hs: {Mc.Img.maybe_if(U32, b, _ => Some{Mc.I.false()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.lt()), _ => Some{Mc.I.lt()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.eq()), _ => Some{Mc.I.eq()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.gt()), _ => Some{Mc.I.gt()}, _ => None{})))) == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  match b:
    case True{}:
      sx3.si.leaf(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, Pg.Program.name.false(), Mc.I.false(), SE.se.name_eq_ok(k, Pg.Program.name.false(), hb), eu,
        Equal.cong(Maybe<&2, U32>, U32, m => sx3.mget(m), Some{Mc.I.false()}, Some{sc}, hs), hep,
        OPS3.ops3.fx19(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(st), OPS3.ops3.fix_imgok(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))))))
    case False{}:
      sx3.si.n3(Sd.Name.is_eq(k, Mc.Img.name.lt()), x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, eu, hep, {==}, hs)

def sx3.si.n1(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hb: {Sd.Name.is_eq(k, Pg.Program.name.true()) == b : Bool},
  +hs: {Mc.Img.maybe_if(U32, b, _ => Some{Mc.I.true()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.false()), _ => Some{Mc.I.false()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.lt()), _ => Some{Mc.I.lt()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.eq()), _ => Some{Mc.I.eq()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.gt()), _ => Some{Mc.I.gt()}, _ => None{}))))) == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  match b:
    case True{}:
      sx3.si.leaf(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, Pg.Program.name.true(), Mc.I.true(), SE.se.name_eq_ok(k, Pg.Program.name.true(), hb), eu,
        Equal.cong(Maybe<&2, U32>, U32, m => sx3.mget(m), Some{Mc.I.true()}, Some{sc}, hs), hep,
        OPS3.ops3.fx18(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(st), OPS3.ops3.fix_imgok(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))))))
    case False{}:
      sx3.si.n2(Sd.Name.is_eq(k, Pg.Program.name.false()), x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, eu, hep, {==}, hs)

def sx3.si.n0(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +eu: {u == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hb: {Sd.Name.is_eq(k, Pg.Program.name.nil()) == b : Bool},
  +hs: {Mc.Img.maybe_if(U32, b, _ => Some{Mc.I.nil()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.true()), _ => Some{Mc.I.true()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.false()), _ => Some{Mc.I.false()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.lt()), _ => Some{Mc.I.lt()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.eq()), _ => Some{Mc.I.eq()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.gt()), _ => Some{Mc.I.gt()}, _ => None{})))))) == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  match b:
    case True{}:
      sx3.si.leaf(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, Pg.Program.name.nil(), Mc.I.nil(), SE.se.name_eq_ok(k, Pg.Program.name.nil(), hb), eu,
        Equal.cong(Maybe<&2, U32>, U32, m => sx3.mget(m), Some{Mc.I.nil()}, Some{sc}, hs), hep,
        OPS3.ops3.fx17(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(st), OPS3.ops3.fix_imgok(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))))))
    case False{}:
      sx3.si.n1(Sd.Name.is_eq(k, Pg.Program.name.true()), x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, eu, hep, {==}, hs)

def sx3.si.u(b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +k: List<&2, Word(8n)>, +u: Bk.Term, +sc: U32,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hb: {Mc.Img.is_unit(u) == b : Bool},
  +hs: {Mc.Img.maybe_if(U32, b, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.nil()), _ => Some{Mc.I.nil()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.true()), _ => Some{Mc.I.true()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Pg.Program.name.false()), _ => Some{Mc.I.false()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.lt()), _ => Some{Mc.I.lt()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.eq()), _ => Some{Mc.I.eq()}, _ => Mc.Img.maybe_if(U32, Sd.Name.is_eq(k, Mc.Img.name.gt()), _ => Some{Mc.I.gt()}, _ => None{})))))), _ => None{}) == Some{sc} : Maybe<&2, U32>}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}:
  match b:
    case True{}:
      sx3.si.n0(Sd.Name.is_eq(k, Pg.Program.name.nil()), x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, k, u, sc, sx3.unit_ok(u, hb), hep, {==}, hs)
    case False{}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))

def sx3.static.img(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +e: Bk.Term, +sc: U32,
  +hs: {Cg.Cg.static_singleton(e) == Some{sc} : Maybe<&2, U32>},
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool}
) -> {Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, e)) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, e), False{}) == True{} : Bool}:
  match e:
    case Bk.Term.Var{+f0}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Var{f0})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Var{f0}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Ref{+f0}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Ref{f0})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Ref{f0}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Ann{+f0, +f1}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Ann{f0, f1})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Ann{f0, f1}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Let{+f0, +f1, +f2}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Let{f0, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Let{f0, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Typ{+f0}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Typ{f0})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Typ{f0}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Min{+f0, +f1}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Min{f0, f1})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Min{f0, f1}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.All{+f0, +f1, +f2}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.All{f0, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.All{f0, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Lam{+f0, +f1}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Lam{f0, f1})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Lam{f0, f1}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.App{+f0, +f1, +f2}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.App{f0, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.App{f0, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Sig{+f0, +f1, +f2}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Sig{f0, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Sig{f0, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Tup{+f0, +f1, +f2}:
      match f0:
        case Bk.Quan.Q0{}:
          Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q0{}, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q0{}, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
        case Bk.Quan.Q1{}:
          match f1:
            case Bk.Term.Var{+g0}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{g0}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{g0}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Ref{+g0}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{g0}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{g0}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Ann{+g0, +g1}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{g0, g1}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{g0, g1}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Let{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Typ{+g0}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{g0}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{g0}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Min{+g0, +g1}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{g0, g1}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{g0, g1}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.All{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Lam{+g0, +g1}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{g0, g1}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{g0, g1}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.App{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Sig{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Tup{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Prj{+g0}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{g0}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{g0}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Enu{+g0}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{g0}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{g0}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Lab{+g0}:
              sx3.si.u(Mc.Img.is_unit(f2), x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, g0, f2, sc, hep, {==}, hs)
            case Bk.Term.Mat{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Efq{}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Eql{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Rfl{}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
            case Bk.Term.Rwt{+g0, +g1, +g2}:
              Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{g0, g1, g2}, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{g0, g1, g2}, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
        case Bk.Quan.Q2{}:
          Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q2{}, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q2{}, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Prj{+f0}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Prj{f0})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Prj{f0}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Enu{+f0}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Enu{f0})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Enu{f0}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Lab{+f0}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Lab{f0})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Lab{f0}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Mat{+f0, +f1, +f2}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Mat{f0, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Mat{f0, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Efq{}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Efq{})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Efq{}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Eql{+f0, +f1, +f2}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Eql{f0, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Eql{f0, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Rfl{}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Rfl{})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Rfl{}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))
    case Bk.Term.Rwt{+f0, +f1, +f2}:
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), sc) && SS.V.held.at(x, meta, st, sc, 0n, SX.sx.Tgt(es, Bk.Term.Rwt{f0, f1, f2})) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), sc), x, st, L) && El.Eval.vals(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Rwt{f0, f1, f2}), False{}) == True{} : Bool}, (%hs : K.maybe.T(U32, _); Unit{}))

def sx3.static.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +sc: U32,
  +hs: {Cg.Cg.static_singleton(e) == Some{sc} : Maybe<&2, U32>}
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => op =>
    +mr = Cg.Cg.nat_max(nr, 1n+dst)
    +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
    +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
    SE.se.op.static_root(x, meta, extra, nregs, ctx, nr, dst, sc, SX.sx.Tgt(es, e), SX.sx.Tgt(es, e), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
      hep, SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre),
      sx3.static.img(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, e, sc, hs, hep),
      SE.se.steps0.of_steps(Hp.Cx.ds(x), SX.sx.Tgt(es, e), SX.sx.Tgt(es, e), bd, (0n, {==}), tb), SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))
def sx3.fold(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +e: Bk.Term, +dst: Nat, cell: Cr.Cir.Cell,
  +hf: {Mc.Img.fold(e) == Some{cell} : Maybe<&2, Cr.Cir.Cell>},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst, Cg.Cg.expr_fold(tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr, cell)):
  match cell:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst,
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
        Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
        kit, sx3.fold.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, f0, f1, f2, f3, hf))

# =============================================================================
# Static singletons (Nil, True, False, LT, EQ, GT)
# =============================================================================

def sx3.static(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), +sc: U32,
  +hs: {Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}) == Some{sc} : Maybe<&2, U32>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
         Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})):
  SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst, Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
    kit, sx3.static.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Tup{q, a, b}, dst, sc, hs))

# =============================================================================
# Con, succ and plain tuples (two or one children, then a make)
# =============================================================================

def sx3.con(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), +cp: Cg.Cg.ConParts,
  +hc: {Cg.Cg.as_con(Bk.Term.Tup{q, a, b}) == Some{cp} : Maybe<&2, Cg.Cg.ConParts>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.tbr.con_parts(cp, ch => ct =>
              Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
                  Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot))))):
  match cp:
    case Cg.Cg.ConParts{+h, +tl}:
      %Equal.sym(Bk.Term, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()}, Bk.Term.Tup{Bk.Quan.Q1{}, h, Bk.Term.Tup{Bk.Quan.Q1{}, tl, Bk.Term.Lab{Pg.Program.name.unit()}}}}, sx3.con.inv(q, a, b, h, tl, hc)) : SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, _, dst,
        Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, h, nr})), oa =>
          Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, tl, 1n+nr})), ob =>
            Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oa, ob))))
      sx3.con.a(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, h, tl, dst, f, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, h, nr})),
        rec1(env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, h, nr}),
        MR.sxm.main(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, h, nr}), rec2, kit)

# =============================================================================
# Succ cells
# =============================================================================

def sx3.room.a1(+os: List<&2, SS.OwnItem>, +ar: Nat, +rs_caller: List<&2, Hp.Rt>, +nregs: Nat, +nr: Nat,
  +h: {SX.sx.Room(os, ar, rs_caller, nregs, nr) == True{} : Bool}
) -> {SX.sx.Room(os, ar, rs_caller, nregs, 1n+nr) == True{} : Bool}:
  SE.se.nat_le_trans(Nat.add(Nat.add(Nat.add(List.length(&2, SS.OwnItem, os), ar), List.length(&2, Hp.Rt, rs_caller)), nregs), Nat.add(64n, nr), Nat.add(64n, 1n+nr), h, sx3.le_s(Nat.add(64n, nr)))

def sx3.preA1(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +mra: Nat, +a: Bk.Term,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hag0: {I.ImgOK.agree(x, m0, Lg.St.cells(st)) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hroom: {SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, nr) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hna: {SE.ExprNamesOk(Hp.Cx.ks(x), a) == True{} : Bool},
  +hla: {SS.LiveVarsOk(es, a, 0n) == True{} : Bool},
  +hn2: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hmra: {Nat.is_le(mra, nregs) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta)
) -> {SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), a) && SS.LiveVarsOk(es, a, 0n) == True{} : Bool}:
  +ar = Cg.Cg.ctx.arity(ctx)
  +hfirst = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +henv = SX.sx.ep.env(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hep2 = sx3.ep.mk(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs,
    SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, 1n+nr, hfirst, sx3.le_s(nr)), hn2,
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.loop(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.lref(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep), SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SE.se.owned_ok.weaken(ar, nr, 1n+nr, os, sx3.le_s(nr), hos),
    sx3.law.efr(x, meta, nregs, ar, nr, 1n+nr, Con{nr, SS.Scratch(ar)}, st, st, L, L, es, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs,
      sx3.le_s(nr), henv, SE.se.frame_below.refl(st, nr, Con{nr, SS.Scratch(ar)}), SE.se.op.img_agree_refl(x, Lg.St.cells(st)), hcgh,
      sx3.env_disj(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv),
      hroot),
    hcgh)
  +hpre = SX.sx.pre.fold(x, meta, nregs, m0, ctx, 1n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr) && SS.MemOk(x, st, st, L, bd), SX.sx.VmF(x, meta, st), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)) && SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), SS.MemOk(x, st, st, L, bd), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)) && U32.is_le(307, Hp.Cx.im(x)), SX.sx.Room(os, Cg.Cg.ctx.arity(ctx), rs_caller, nregs, 1n+nr), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs) && I.ImgOK.agree(x, m0, Lg.St.cells(st)), U32.is_le(307, Hp.Cx.im(x)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) && Nat.is_le(mra, nregs), I.ImgOK.agree(x, m0, Lg.St.cells(st)), K.bool.and_i(SE.ExprPre(x, meta, nregs, ctx, 1n+nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs), Nat.is_le(mra, nregs), hep2, hmra), hag0), h307), sx3.room.a1(os, ar, rs_caller, nregs, nr, hroom)), hmem), hvm))
  +hdf = K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr) && Bool.not(K.Has(SS.OwnItems.regs(os), nr)), Bool.not(K.Has(SS.EnvItems.regs(es), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) && Nat.is_lt(nr, 1n+nr), Bool.not(K.Has(SS.OwnItems.regs(os), nr)), K.bool.and_i(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), Nat.is_lt(nr, 1n+nr), hfirst, sx3.lt_s(nr)), K.bool.not_f(K.Has(SS.OwnItems.regs(os), nr), sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr, nr, hin, SE.se.nat_le_refl(nr)))), K.bool.not_f(K.Has(SS.EnvItems.regs(es), nr), sx3.env_nohas(es, x, meta, ar, nr, st, L, nr, SE.se.nat_le_refl(nr), hfirst, henv)))
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), a), SS.LiveVarsOk(es, a, 0n), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), SE.ExprNamesOk(Hp.Cx.ks(x), a), K.bool.and_i(SX.sx.Pre(x, meta, nregs, m0, ctx, 1n+nr, mra, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd), SE.DstFresh(Cg.Cg.ctx.arity(ctx), 1n+nr, nr, es, os), hpre, hdf), hna), hla)

def sx3.fr.weak1(+st: Cr.Cir.State, +st2: Cr.Cir.State, +nr: Nat, +ws: List<&2, Nat>,
  +h: {SS.FrameBelow(st, st2, 1n+nr, ws) == True{} : Bool}
) -> {SS.FrameBelow(st, st2, nr, ws) == True{} : Bool}:
  SE.se.op.frame_below_trans(st, st, st2, nr, 1n+nr, Nil{}, ws, ws, sx3.le_s(nr),
    K.bool.and_i(SE.se.subset_below(Nil{}, nr, ws), SE.se.subset_below(ws, nr, ws), {==}, sx3.sub.refl(ws, nr)),
    SE.se.frame_below.refl(st, nr, Nil{}), h)

def sx3.NtOkR3(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool
) -> Type:
  @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+es:List<&2, SS.EnvItem> -> @+os:List<&2, SS.OwnItem> ->
  @+p_args:List<&2, El.Arg> -> @+rs_caller:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> ->
  @+bd:SS.Bound -> @+loop_in:Bool ->
  {SS.EnvItems.regs(es) == env : List<&2, Nat>} ->
  {SS.OwnItems.regs(os) == owned : List<&2, Nat>} ->
  {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool} ->
  SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, e), bd) ->
  SS.ERoom(L, e, bd) ->
  SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) ->
  SX.sx.Kit(3n, x, meta, extra, m0, ctx) ->
  SS.Exec(x, bd, R.Funcs(extra), s, st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cf, loop_in,
      st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2))

def sx3.leafr3.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  op: SX.sx.Kit(3n, x, meta, extra, m0, ctx),
  kk: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, e), bd),
  her: SS.ERoom(L, e, bd),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  h: sx3.NtOkR3(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), owned, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2)):
  (ko, kp) = kk
  +ar = Cg.Cg.ctx.arity(ctx)
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hdf = SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpar = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
    SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  %ho : SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, ar, s, Cg.Cg.ret_val(ar, _, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2))
  SE.se.finish_val(True{}, cf, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), nr, dst, s, ul,
    loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd,
    SE.se.nat_lt_via(dst, nr, nregs, SX.sx.df.lt(ar, nr, dst, es, os, hdf), hnrle),
    SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    hnrle, hpar,
    SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SX.sx.df.ne(ar, nr, dst, es, os, hdf), SX.sx.df.os(ar, nr, dst, es, os, hdf),
    SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko),
    SX.sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
    SX.sx.vm.mp(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    SX.sx.vm.rm(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    SX.sx.vm.ic(x, meta, st, SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)),
    h(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, hroot, op))

def sx3.leafr3.t1(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  pk: SX.sx.Kit(3n, x, meta, extra, m0, ctx) & SX.sx.Kit(Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, e), bd),
  her: SS.ERoom(L, e, bd),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  h: sx3.NtOkR3(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), owned, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2)):
  (op, k2) = pk
  sx3.leafr3.t2(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
    op, SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, k2), he, ho, hpre, tb, her, hroot, h)

def sx3.leafr3.t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +cf: Bool, +ul: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  k: SX.sx.Kit(Nat.add(3n, Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))), x, meta, extra, m0, ctx),
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), SX.sx.Tgt(es, e), bd),
  her: SS.ERoom(L, e, bd),
  hroot: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  h: sx3.NtOkR3(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cf, Cg.Cg.ctx.arity(ctx), s, Cg.Cg.ret_val(Cg.Cg.ctx.arity(ctx), owned, dst)), st,
       st2 => SE.ExprPost(True{}, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx),
         nr, dst, cf, ul, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, e), bd, st2)):
  sx3.leafr3.t1(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
    SX.sx.kit.split(3n, Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx, k), he, ho, hpre, tb, her, hroot, h)

def sx3.leafr3(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, tail: Bool,
  +e: Bk.Term, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx),
  h: sx3.NtOkR3(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, e, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.Out{s, mr, dp, cf, ue, ul, hnt})):
  match tail:
    case False{}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        h(st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre, tb, her, hroot, kit(3n))
    case True{}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        sx3.leafr3.t(x, meta, extra, nregs, m0, ctx, env, owned, nr, e, dst, s, mr, cf, ul, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          kit(Nat.add(3n, Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)))), he, ho, hpre, tb, her, hroot, h)

# =============================================================================
# Small facts (Nat, Bool, register lists)
# =============================================================================


def sx3.tget(m: Maybe<&2, Bk.Term>) -> Bk.Term:
  match m:
    case Some{v}:
      v
    case None{}:
      Bk.Term.Rfl{}

def sx3.sc.inv2(c: Bool, +k: List<&2, Word(8n)>, +n: Bk.Term, +u: Bk.Term, +sn: Bk.Term,
  +hcq: {Sd.Name.is_eq(k, Mc.Img.name.succ()) && Mc.Img.is_unit(u) == c : Bool},
  +hn: {Mc.Img.maybe_if(Bk.Term, c, _ => Some{n}, _ => None{}) == Some{sn} : Maybe<&2, Bk.Term>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}:
  match c:
    case False{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case True{}:
      +en : {n == sn : Bk.Term} = Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, m => sx3.tget(m), Some{n}, Some{sn}, hn)
      +ek = SE.se.name_eq_ok(k, Mc.Img.name.succ(), K.bool.and_l(Sd.Name.is_eq(k, Mc.Img.name.succ()), Mc.Img.is_unit(u), hcq))
      +eu = sx3.unit_ok(u, K.bool.and_r(Sd.Name.is_eq(k, Mc.Img.name.succ()), Mc.Img.is_unit(u), hcq))
      %ek : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}
      %en : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}
      %eu : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, n, _}} : Bk.Term}
      {==}

def sx3.sc.inv.q2(+k: List<&2, Word(8n)>, +q2: Bk.Quan, +n: Bk.Term, +u: Bk.Term, +sn: Bk.Term,
  +hn: {Cg.Cg.as_succ(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, n, u}}) == Some{sn} : Maybe<&2, Bk.Term>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}:
  match q2:
    case Bk.Quan.Q0{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Quan.Q2{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q2, n, u}} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Quan.Q1{}:
      sx3.sc.inv2(Sd.Name.is_eq(k, Mc.Img.name.succ()) && Mc.Img.is_unit(u), k, n, u, sn, {==}, hn)

def sx3.sc.inv.b(+k: List<&2, Word(8n)>, +b: Bk.Term, +sn: Bk.Term,
  +hn: {Cg.Cg.as_succ(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}) == Some{sn} : Maybe<&2, Bk.Term>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}:
  match b:
    case Bk.Term.Var{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Ref{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Ann{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Typ{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Min{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.All{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Lam{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.App{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Tup{+q2, +n, +u}:
      sx3.sc.inv.q2(k, q2, n, u, sn, hn)
    case Bk.Term.Prj{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Enu{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Lab{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Efq{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Rfl{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))

def sx3.sc.inv.a(+a: Bk.Term, +b: Bk.Term, +sn: Bk.Term,
  +hn: {Cg.Cg.as_succ(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{sn} : Maybe<&2, Bk.Term>}
) -> {Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}:
  match a:
    case Bk.Term.Var{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Ref{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Ann{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Let{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Typ{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Min{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.All{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Lam{_, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.App{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Sig{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Tup{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Prj{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Enu{_}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Lab{+k}:
      sx3.sc.inv.b(k, b, sn, hn)
    case Bk.Term.Mat{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Efq{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Eql{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Rfl{}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Term.Rwt{_, _, _}:
      Empty.absurd({Bk.Term.Tup{Bk.Quan.Q1{}, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))

# a term that Cg.as_succ splits is a Succ cell
def sx3.sc.inv(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +sn: Bk.Term,
  +hn: {Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}) == Some{sn} : Maybe<&2, Bk.Term>}
) -> {Bk.Term.Tup{q, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      Empty.absurd({Bk.Term.Tup{q, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Quan.Q2{}:
      Empty.absurd({Bk.Term.Tup{q, a, b} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}, (%hn : K.maybe.T(Bk.Term, _); Unit{}))
    case Bk.Quan.Q1{}:
      sx3.sc.inv.a(a, b, sn, hn)

# =============================================================================
# Succ cells: one child into nr, then se.op.make_succ
# =============================================================================

# the semantic facts of a succ cell's child
def sx3.sems.c(+ds: List<&2, Bk.Def>, +Tn: Bk.Term, +vn: Bk.Term, +bd: SS.Bound, s0: Pr.Steps0(ds, Tn, vn), tb: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd)
) -> SS.Steps0B(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd):
  (+k, hk) = s0
  SE.se.steps0.of_steps(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd,
    (k, SE.se.steps.tup_b(k, ds, Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}, {==},
      SE.se.steps.tup_a(k, ds, Bk.Quan.Q1{}, Tn, vn, Bk.Term.Lab{Pg.Program.name.unit()}, {==}, hk))), tb)

def sx3.SemS(+ds: List<&2, Bk.Def>, +Tn: Bk.Term, +bd: SS.Bound) -> Type:
  SS.TermBound(ds, Tn, bd) & (SS.Eval.stuck(ds, Tn) -> SS.Eval.stuck(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}})) &
    (@+vn:Bk.Term -> {El.Eval.vals(ds, vn, False{}) == True{} : Bool} -> SS.Steps0B(ds, Tn, vn, bd) -> SS.Steps0B(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd))

def sx3.sems.d(+ds: List<&2, Bk.Def>, +Tn: Bk.Term, +bd: SS.Bound, tbs: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd) & SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd)) -> sx3.SemS(ds, Tn, bd):
  (tb1, tb2) = tbs
  (SE.se.tb.tup_a(ds, Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}, bd, {==}, SE.se.tb.tup_b(ds, Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}, bd, {==}, tb1)),
    (hs => SE.se.stuck.tup_b(ds, Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}, {==}, SE.se.stuck.tup_a(ds, Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}, {==}, hs)),
     +vn => +hvn => hsn => sx3.sems.c(ds, Tn, vn, bd, SE.se.steps0.to_steps(ds, Tn, vn, bd, hsn), tb2)))

def sx3.sems(+ds: List<&2, Bk.Def>, +Tn: Bk.Term, +bd: SS.Bound, tb: SS.TermBound(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd)) -> sx3.SemS(ds, Tn, bd):
  sx3.sems.d(ds, Tn, bd, SX.sx.tb.dup(ds, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, Tn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd, tb))

def sx3.op.dec(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m0, ctx)) -> SE.DecSS(extra):
  (_, o1) = o
  (d, _) = o1
  d

def sx3.sc.fl(cfn: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +sn: Bk.Term, +k: Nat,
  lift: SS.Eval.stuck(Hp.Cx.ds(x), SX.sx.Tgt(es, sn)) -> SS.Eval.stuck(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}))
) -> Bool.pick(Type, cfn,
    @st1:Cr.Cir.State ->
    {SS.SameFixed(st, st1) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)) == True{} : Bool} ->
    {Nat.is_eq(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), 0n) == False{} : Bool} ->
    SS.NonTailPost.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, sn), SS.BdShrink(bd, k), st1) ->
    SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfn, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st1), Unit):
  match cfn:
    case False{}:
      Unit{}
    case True{}:
      +st1 => +hfa => +hne0 => h =>
        (hfa, SX.sx.fail.nt1(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs,
          SX.sx.Tgt(es, sn), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st1, hne0, lift, PM.pm.ntp.of(U32.to_nat(Lg.St.reg(st1, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))), x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, sn), bd, k, st1, h)))

def sx3.sc.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +sn: Bk.Term, +cfn: Bool,
  +hep: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hfw: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) == True{} : Bool},
  +hfn: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr) == True{} : Bool},
  +hdl: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hn1: {Nat.is_le(1n+nr, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nr, os) == True{} : Bool},
  +hplen: {Nat.is_le(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)) == True{} : Bool},
  +hvm: {SX.sx.VmF(x, meta, st) == True{} : Bool},
  hmk: SE.MakeSS(extra), hmk2: SE.MakeSS(extra), hdc: SE.DecSS(extra),
  steps: @+vn:Bk.Term -> {El.Eval.vals(Hp.Cx.ds(x), vn, False{}) == True{} : Bool} -> SS.Steps0B(Hp.Cx.ds(x), SX.sx.Tgt(es, sn), vn, bd) -> SS.Steps0B(Hp.Cx.ds(x), SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, vn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd),
  +e: Bk.Term, her: SS.ERoom(L, e, bd), +hk2: N.Le(2n, Nat.mul(4n, Pg.Term.size(e))),
  +stA: Cr.Cir.State,
  +hfaA: {SS.SameFixed(st, stA) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(stA)) == True{} : Bool},
  ofA: SS.NonTailPost.of(0n, x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, cfn, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, sn), SS.BdShrink(bd, 2n), stA)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(nr)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(4294967295))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(nr)]), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(nr)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(nr)), Mc.M.c(13))), Mc.M.g(nr), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))))])), stA, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfn, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st2)):
  (+LA, p1) = ofA
  (+vn, p2) = p1
  (hbA_raw, p3) = p2
  (hsA, hkA) = p3
  +hbS : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}) && SS.MemOk(x, st, stA, LA, SS.BdShrink(bd, 2n)) == True{} : Bool} = hbA_raw
  +hmS = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}), SS.MemOk(x, st, stA, LA, SS.BdShrink(bd, 2n)), hbS)
  +hbA : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}) && SS.MemOk(x, st, stA, LA, bd) == True{} : Bool} = K.bool.and_i(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}), SS.MemOk(x, st, stA, LA, bd), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}), SS.MemOk(x, st, stA, LA, SS.BdShrink(bd, 2n)), hbS), MM.mr.mem.wk(x, st, stA, LA, bd, 2n, hmS))
  +hcA = K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vn, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hFB = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []), SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vn, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)))
  +hvn = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), El.Eval.vals(Hp.Cx.ds(x), vn, False{}), K.bool.and_l(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}), SS.MemOk(x, st, stA, LA, bd), hbA))
  +hmemA = K.bool.and_r(SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, []) && SS.FrameBelow(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}) && El.Eval.vals(Hp.Cx.ds(x), vn, False{}), SS.MemOk(x, st, stA, LA, bd), hbA)
  +F1 = sx3.fr.weak1(st, stA, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, hFB)
  +hin = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr), hos)
  +hnwA = sx3.has_ge(SS.OwnItems.regs(os), Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nr, hin, SE.se.nat_le_refl(nr))
  +EA = sx3.fr.roots(Cg.Cg.ctx.arity(ctx), nr, nr, st, stA, os, p_args, rs_caller, F1, hfn, hfn, hos, hnwA, hplen)
  +hh : {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(stA, os, p_args, rs_caller)}, sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SX.sx.Roots(stA, os, p_args, rs_caller), SX.sx.Roots(st, os, p_args, rs_caller), EA) :
      {SS.CgH(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, _}, sp, fs, []) == True{} : Bool};
    hcA
  +RZ = SE.se.frame_below.reg(st, stA, 1n+nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)), hFB,
    sx3.lt_first(Cg.Cg.ctx.arity(ctx), 1n+nr, SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, 1n+nr, hfn, sx3.le_s(nr))),
    sx3.has_low(Cg.Cg.ctx.arity(ctx), nr, Cg.Cg.ctx.arity(ctx), sx3.lt_first(Cg.Cg.ctx.arity(ctx), nr, hfn), sx3.lt4(Cg.Cg.ctx.arity(ctx))))
  +hz : {U32.is_zero(Lg.St.reg(stA, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(stA, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx))), RZ) : {U32.is_zero(_) == True{} : Bool};
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +F2 = SE.se.op.frame_below_trans(st, stA, stA, nr, nr, Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, Nil{}, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, SE.se.nat_le_refl(nr),
    K.bool.and_i(SE.se.subset_below(Con{nr, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}), SE.se.subset_below(Nil{}, nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}),
      sx3.sub.hi(nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, Con{dst, SS.Scratch(Cg.Cg.ctx.arity(ctx))}, sx3.ge_refl(nr), sx3.sub.cons(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr, SS.Scratch(Cg.Cg.ctx.arity(ctx)), dst, sx3.sub.refl(SS.Scratch(Cg.Cg.ctx.arity(ctx)), nr))), {==}),
    F1, SE.se.frame_below.refl(stA, nr, Nil{}))
  +hh0 = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  SE.se.exec.wk(x, bd, R.Funcs(extra), Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(nr)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(4294967295))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(nr)]), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(nr)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(nr)), Mc.M.c(13))), Mc.M.g(nr), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))))])), stA,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in, stA, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st2),
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfn, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st2),
    +st2 => q => sx3.rebase(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), va1 => vb1 => va1, cfn, stA, st2, LA, F2, hmemA, hfaA, EA,
      (+st3 => +h => SE.se.kept.trans(x, meta, nregs, st, stA, st3, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, hh0, hkA, h)), q),
    SE.se.op.make_succ(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, nr, dst, vn, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), loop_in, stA, LA, os, p_args, rs_caller, sp, fs, bd,
      K.bool.and_i(Nat.is_lt(dst, nr) && Nat.is_le(nr, nr), Nat.is_lt(nr, nregs), K.bool.and_i(Nat.is_lt(dst, nr), Nat.is_le(nr, nr), hdl, SE.se.nat_le_refl(nr)), SE.se.nat_lt_of_succ_le(nr, nregs, hn1)),
      hfw, hz, hvn, hh, steps(vn, hvn, MM.mr.s0.wk(Hp.Cx.ds(x), SX.sx.Tgt(es, sn), vn, bd, 2n, hsA)), SE.se.mem_ok_self(x, st, stA, LA, bd, hmemA),
      OPS3.ops3.img.root(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, Mc.I.lab(Mc.N.unit()), Bk.Term.Lab{Pg.Program.name.unit()}, hcA, K.bool.and_r(U32.is_eq(Hp.Fd(2n, Lg.St.cells(stA), Mc.I.lab(Mc.N.unit())), Mc.N.unit()), SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(stA), Mc.I.lab(Mc.N.unit()), Bk.Term.Lab{Pg.Program.name.unit()}), OPS3.ops3.fx0(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(stA), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(stA), OPS3.ops3.fix_imgok(x, meta, nregs, stA, SE.se.mk.room(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, hcA))))), {==}),
      OPS3.ops3.img.root(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, Mc.I.lab(Mc.N.succ()), Bk.Term.Lab{Mc.Img.name.succ()}, hcA, K.bool.and_r(U32.is_eq(Hp.Fd(2n, Lg.St.cells(stA), Mc.I.lab(Mc.N.succ())), Mc.N.succ()), SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(stA), Mc.I.lab(Mc.N.succ()), Bk.Term.Lab{Mc.Img.name.succ()}), OPS3.ops3.fx13(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(stA), OPS3.ops3.imgok_fixed(x, meta, Lg.St.cells(stA), OPS3.ops3.fix_imgok(x, meta, nregs, stA, SE.se.mk.room(x, meta, nregs, stA, LA, Con{Hp.Rt{Lg.St.reg(stA, nr), 0n, vn}, SX.sx.Roots(st, os, p_args, rs_caller)}, sp, fs, hcA))))), {==}),
      hmk, hmk2, hdc, XR.xr.bd_room.mem(x, st, stA, L, LA, e, bd, 2n, her, hk2, hmS),
      SX.sx.vm.mp(x, meta, stA, SX.sx.vm.frame(x, meta, st, stA, hfaA, hvm)), SX.sx.vm.rm(x, meta, stA, SX.sx.vm.frame(x, meta, st, stA, hfaA, hvm)), SX.sx.vm.ic(x, meta, stA, SX.sx.vm.frame(x, meta, st, stA, hfaA, hvm))))

def sx3.sc.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +sn: Bk.Term, +dst: Nat,
  +ss: Cr.Cir.Stmt, +mrn: Nat, +dpn: U32, +cfn: Bool, +uen: Bool, +uln: Bool, +hntn: Bool,
  +hma: {Nat.is_le(1n+nr, mrn) == True{} : Bool},
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +he: {SS.EnvItems.regs(es) == env : List<&2, Nat>},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) && SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}) && SS.LiveVarsOk(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, 0n) == True{} : Bool},
  sem: sx3.SemS(Hp.Cx.ds(x), SX.sx.Tgt(es, sn), bd),
  hr2: SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta) & SE.se.EnvRooted(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta),
  ops: SX.sx.Kit(3n, x, meta, extra, m0, ctx),
  iha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, sn, nr, Cg.Cg.Out{ss, mrn, dpn, cfn, uen, uln, hntn}),
  her: SS.ERoom(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfn, Cg.Cg.ctx.arity(ctx), ss, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(nr)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(4294967295))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(nr)]), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(nr)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(nr)), Mc.M.c(13))), Mc.M.g(nr), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))))]))), st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfn, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st2)):
  (tbn, sp1) = sem
  (lift, steps) = sp1
  (hrA, hrI) = hr2
  (o1, r1) = ops
  (o2, r2) = r1
  (o3, _) = r2
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hmr = SX.sx.pp.mr(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hdf = SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, hpre)
  +hnm = SX.sx.pe.names(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, hpre)
  +nX = K.bool.and_r(SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Lab{Mc.Img.name.succ()}), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}), hnm)
  +na = K.bool.and_l(SE.ExprNamesOk(Hp.Cx.ks(x), sn), SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Lab{Pg.Program.name.unit()}), nX)
  +lX = K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Lab{Mc.Img.name.succ()}, 0n), SS.LiveVarsOk(es, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}, 0n), sx3.lvo.tup(es, Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}, 0n, {==}, SX.sx.pe.lvo(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, hpre)))
  +lY = sx3.lvo.tup(es, Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}, 0n, {==}, lX)
  +la = K.bool.and_l(SS.LiveVarsOk(es, sn, 0n), SS.LiveVarsOk(es, Bk.Term.Lab{Pg.Program.name.unit()}, 0n), lY)
  +hfn = SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hnrle = SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hmrn = SE.se.nat_max_le_l(mrn, 1n+dst, nregs, hmr)
  +hn1 = SE.se.nat_le_trans(1n+nr, mrn, nregs, hma, hmrn)
  +hfw = K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hdl = K.bool.and_r(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst), Nat.is_lt(dst, nr), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr), Bool.not(K.Has(SS.OwnItems.regs(os), dst)), K.bool.and_l(Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Bool.not(K.Has(SS.OwnItems.regs(os), dst)), Bool.not(K.Has(SS.EnvItems.regs(es), dst)), hdf)))
  +hvm = SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hos = SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hplen = sx3.plen(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args, SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +hpreA = sx3.preA1(x, meta, extra, nregs, m0, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, mrn, sn,
    hep, SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.room(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(mrn, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
    na, la, hn1, hmrn, hvm, hrA)
  +hkS = XR.xr.sz.succ(sn, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Lab{Pg.Program.name.unit()})
  XR.xr.eroom.dup3(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, bd, her, SS.Exec(x, bd, R.Funcs(extra), Cg.Cg.seq_if(cfn, Cg.Cg.ctx.arity(ctx), ss, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(nr)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(4294967295))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(nr)]), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(nr)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(nr)), Mc.M.c(13))), Mc.M.g(nr), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))))]))), st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfn, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st2)), herA1 => herA2 => herK =>
  XR.xr.seq.gs(cfn, x, meta, extra, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), 1n+nr, nr, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, sn), bd, 2n, ss, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(nr)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(4294967295))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(nr)]), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(nr)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(nr)), Mc.M.c(13))), Mc.M.g(nr), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))))])),
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, cfn, loop_in, st, os, p_args, rs_caller, sp, fs, SX.sx.Tgt(es, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}), bd, st2), SE.se.nat_le_trans(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nr, nregs, hfn, hnrle),
    iha(st, L, es, os, p_args, rs_caller, sp, fs, SS.BdShrink(bd, 2n), loop_in, Unit{}, he, ho,
      sx3.pre4.shrink(x, meta, nregs, m0, ctx, 1n+nr, mrn, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, 2n, nr, sn, hpreA, PM.pm.eroom.child(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, sn, bd, 2n, herA1, hkS)),
      MM.mr.tb.shrink(Hp.Cx.ds(x), SX.sx.Tgt(es, sn), bd, 2n, tbn), PM.pm.eroom.child(L, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, sn, bd, 2n, herA2, hkS), hrI),
    +stA => +hfaA => ofA => sx3.sc.k(x, meta, extra, nregs, m0, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, sn, cfn,
      hep, hfw, hfn, hdl, hn1, hos, hplen, hvm,
      sx3.op.make(x, meta, extra, m0, ctx, o1), sx3.op.make(x, meta, extra, m0, ctx, o2), sx3.op.dec(x, meta, extra, m0, ctx, o3),
      steps, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, herK, XR.xr.sz.n2(Nat.mul(4n, Pg.Term.size(sn)), Nat.mul(4n, Pg.Term.size(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}})), hkS), stA, hfaA, ofA),
    sx3.sc.fl(cfn, x, meta, nregs, ctx, nr, dst, loop_in, st, es, os, p_args, rs_caller, sp, fs, bd, sn, 2n, lift)))

def sx3.sc.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +sn: Bk.Term, +dst: Nat,
  +ss: Cr.Cir.Stmt, +mrn: Nat, +dpn: U32, +cfn: Bool, +uen: Bool, +uln: Bool, +hntn: Bool,
  +hma: {Nat.is_le(1n+nr, mrn) == True{} : Bool},
  iha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, sn, nr, Cg.Cg.Out{ss, mrn, dpn, cfn, uen, uln, hntn})
) -> sx3.NtOkR3(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, dst, Cg.Cg.seq_if(cfn, Cg.Cg.ctx.arity(ctx), ss, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(nr)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(4294967295))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(nr)]), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(nr)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(nr)), Mc.M.c(13))), Mc.M.g(nr), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))))]))), Cg.Cg.nat_max(mrn, 1n+dst), cfn):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => hroot => ops =>
    sx3.sc.go(x, meta, extra, nregs, m0, ctx, env, owned, nr, sn, dst, ss, mrn, dpn, cfn, uen, uln, hntn, hma, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in, he, ho, hpre,
      sx3.sems(Hp.Cx.ds(x), SX.sx.Tgt(es, sn), bd, tb), SX.sx.er.dup(es, st, SX.sx.Roots(st, os, p_args, rs_caller), x, meta, hroot), ops, iha, her)

def sx3.sc.c(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +sn: Bk.Term, +dst: Nat, +f: Nat,
  on: Cg.Cg.Out,
  ha: SX.sx.ExprOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, sn, nr, on),
  hma: MR.sxm.MrE(1n+nr, Some{on}),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, dst, Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)):
  match on ha hma:
    case Cg.Cg.Out{+ss, +mrn, +dpn, +cfn, +uen, +uln, +hntn} ha hma:
      sx3.leafr3(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, dst, Cg.Cg.seq_if(cfn, Cg.Cg.ctx.arity(ctx), ss, Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(nr)), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(4294967295))), Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(nr)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(nr)]), Mc.M.do([Mc.M.make(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(nr)), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(nr)), Mc.M.c(13))), Mc.M.g(nr), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(Mc.F.data()))), Mc.M.shl(Mc.M.fv(Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)))), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx))))]))), Cg.Cg.nat_max(mrn, 1n+dst), dpn, cfn, False{}, False{}, hntn, kit,
        sx3.sc.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, sn, dst, ss, mrn, dpn, cfn, uen, uln, hntn, hma, ha))

def sx3.sc.a(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +sn: Bk.Term, +dst: Nat, +f: Nat,
  ma: Maybe<&2, Cg.Cg.Out>,
  ha: SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, 1n+nr, False{}, sn, nr, ma),
  hma: MR.sxm.MrE(1n+nr, ma),
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, dst, Cg.Cg.bind_out(ma, on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on))):
  match ma ha hma:
    case None{} _ _:
      Unit{}
    case Some{on} ha hma:
      sx3.sc.c(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, sn, dst, f, on, ha, hma, kit)


def sx3.succ(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), +sn: Bk.Term,
  +hn: {Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}) == Some{sn} : Maybe<&2, Bk.Term>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                  Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on))):
  %Equal.sym(Bk.Term, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.succ()}, Bk.Term.Tup{Bk.Quan.Q1{}, sn, Bk.Term.Lab{Pg.Program.name.unit()}}}, sx3.sc.inv(q, a, b, sn, hn)) : SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, _, dst,
       Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                  Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)))
  sx3.sc.a(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, sn, dst, f, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})),
    rec1(env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr}),
    MR.sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr}), kit)

def sx3.plain(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      sx3.plain.a(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Quan.Q1{}, a, b, dst, f, {==}, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})),
        rec1(env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}),
        MR.sxm.main(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}), rec2, kit)
    case Bk.Quan.Q2{}:
      sx3.plain.a(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Quan.Q2{}, a, b, dst, f, {==}, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})),
        rec1(env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}),
        MR.sxm.main(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}), rec2, kit)

# =============================================================================
# Dispatch along Cg.expr's Tup branches
# =============================================================================

def sx3.t4(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), mn: Maybe<&2, Bk.Term>, +hm: {Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}) == mn : Maybe<&2, Bk.Term>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.ebr.maybe(Bk.Term, mn,
              sn =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                  Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)),
              _ => Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))))):
  match mn:
    case Some{+sn}:
      sx3.succ(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit, sn, hm)
    case None{}:
      sx3.plain(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit)

def sx3.t3(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), mc: Maybe<&2, Cg.Cg.ConParts>, +hm: {Cg.Cg.as_con(Bk.Term.Tup{q, a, b}) == mc : Maybe<&2, Cg.Cg.ConParts>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.ebr.maybe(Cg.Cg.ConParts, mc,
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
                    Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))):
  match mc:
    case Some{+cp}:
      sx3.con(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit, cp, hm)
    case None{}:
      sx3.t4(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), {==})

def sx3.t2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), ms: Maybe<&2, U32>, +hm: {Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}) == ms : Maybe<&2, U32>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.ebr.maybe(U32, ms,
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
                    Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))))))):
  match ms:
    case Some{+sc}:
      sx3.static(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit, sc, hm)
    case None{}:
      sx3.t3(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}), {==})

def sx3.t1(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), mf: Maybe<&2, Cr.Cir.Cell>, +hm: {Mc.Img.fold(Bk.Term.Tup{q, a, b}) == mf : Maybe<&2, Cr.Cir.Cell>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.ebr.maybe(Cr.Cir.Cell, mf,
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
  match mf:
    case Some{+cell}:
      sx3.fold(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst, cell, hm, kit)
    case None{}:
      sx3.t2(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit, Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}), {==})

def sx3.case.tup(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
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
  sx3.t1(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, q, a, b, dst, f, rec1, rec2, kit, Mc.Img.fold(Bk.Term.Tup{q, a, b}), {==})
