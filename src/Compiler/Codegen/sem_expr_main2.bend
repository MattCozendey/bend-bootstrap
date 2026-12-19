# compiler: leaf cases of sx.main (copies for sem_expr_main.bend's Section 8)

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
import ./sem_expr_main.bend as SX
import ./sem_post_mono.bend as PM
import ../Machine/prims/impl.bend as PrI
import ./sem_vm.bend as VM
import ./sem_img_root.bend as SIR
import ./sem_expr_ops3.bend as Ops3

def sx2.op.make(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m0, ctx)) -> SE.MakeSS(extra):
  (_, o1) = o
  (_, o2) = o1
  (m, _) = o2
  m

def sx2.op.mc(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m0, ctx)) -> SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m0, ctx):
  (_, o1) = o
  (_, o2) = o1
  o2

def sx2.op.ctx(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx,
  o: SX.sx.Op(x, meta, extra, m0, ctx)) -> SS.CtxOk(x, meta, extra, m0, ctx):
  (_, o1) = o
  (_, o2) = o1
  (_, c) = o2
  c

# =============================================================================
# args_nil
# =============================================================================

def sx2.args_nil.q(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hpe: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Nil{}, False{}, loop_in,
       st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st):
  +ar = Cg.Cg.ctx.arity(ctx)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hz = SE.se.u32_to_nat_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)),
    SX.sx.ep.st0(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  +RR = SX.sx.Roots(st, os, p_args, rs_caller)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hmem = SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hb : {Nat.is_eq(0n, 0n) && SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []) &&
      SS.FrameBelow(st, st, nr, SS.Scratch(ar)) && SS.MemOk(x, st, st, L, bd) == True{} : Bool} =
    K.bool.and_i(Nat.is_eq(0n, 0n) && SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []) && SS.FrameBelow(st, st, nr, SS.Scratch(ar)),
      SS.MemOk(x, st, st, L, bd),
      K.bool.and_i(Nat.is_eq(0n, 0n) && SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []), SS.FrameBelow(st, st, nr, SS.Scratch(ar)),
        K.bool.and_i(Nat.is_eq(0n, 0n), SS.CgH(x, meta, nregs, st, L, RR, sp, fs, []), {==}, hcgh),
        SE.se.frame_below.refl(st, nr, SS.Scratch(ar))),
      hmem)
  +hfa : {SS.SameFixed(st, st) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) == True{} : Bool} =
    K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)),
      SE.se.same_fixed.refl(st), SE.se.op.img_agree_refl(x, Lg.St.cells(st)))
  of : SX.sx.ArgsPost.of(U32.to_nat(Lg.St.reg(st, Cg.Cg.r.st(ar))), x, meta, nregs, SE.se.ctx.self_k(ctx), ar, nr, Nil{},
      False{}, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st) =
    %Equal.sym(Nat, U32.to_nat(Lg.St.reg(st, Cg.Cg.r.st(ar))), 0n, hz) :
      SX.sx.ArgsPost.of(_, x, meta, nregs, SE.se.ctx.self_k(ctx), ar, nr, Nil{},
        False{}, loop_in, st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st)
    (L, (Nil{}, (hb, (Unit{}, SE.se.kept.refl(st, RR)))))
  (hfa, of)

def sx2.case.args_nil(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat
) -> SX.sx.MArgsOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Nil{}, Some{Cg.Cg.ArgsOut{Mc.M.nop(), Nil{}, nr, nr, 0, False{}, False{}}}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => hroot =>
    SE.se.exec.nop(x, bd, R.Funcs(extra), st,
      st2 => SX.sx.ArgsPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, Nil{}, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, SS.EnvItems.terms(es), Nil{}, bd, st2),
      sx2.args_nil.q(x, meta, extra, nregs, m0, ctx, nr, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
        SX.sx.pa.pre(x, meta, nregs, m0, ctx, nr, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, Nil{}, hpre)))

# the VM facts that se.op.ret_eval / rfl / lab ask, from sx.Pre
def sx2.vm_facts(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) == True{} : Bool}
) -> {VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, Lg.St.cells(st)) && Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}:
  SX.sx.pp.vm(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, h)

# =============================================================================
# lab
# =============================================================================

def sx2.lab.s(+ctx: Cg.Cg.Ctx, +lk: List<&2, Word(8n)>, +dst: Nat) -> Cr.Cir.Stmt:
  Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16),
    Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))),
    Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)), Mc.M.c(0)))

def sx2.lab.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat, +lk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  mc: SE.MakeSS(extra) & SS.CtxOk(x, meta, extra, m0, ctx),
  +hpre: {SX.sx.Pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), Bk.Term.Lab{lk}) && SS.LiveVarsOk(es, Bk.Term.Lab{lk}, 0n) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd),
  her: SS.ERoom(L, Bk.Term.Lab{lk}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), sx2.lab.s(ctx, lk, dst), st,
       st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)):
  (mk, c) = mc
  +mr = Cg.Cg.nat_max(nr, 1n+dst)
  +M = Lg.St.cells(st)
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Lab{lk}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hvm = sx2.vm_facts(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hvm1 = K.bool.and_l(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, M), Hp.ImgOK.cg(x, M), hvm)
  SE.se.op.lab(x, meta, extra, nregs, ctx, nr, dst, lk, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
    hep,
    SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Lab{lk}, hpre),
    SX.sx.pe.names(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Lab{lk}, hpre),
    SE.se.op.ctx_ok_frame(x, meta, extra, m0, M, ctx,
      SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      c),
    tb,
    SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
    mk, PM.pm.bd_room(x, 1n, L, Bk.Term.Lab{lk}, bd, {==}, her),
    K.bool.and_l(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, M), hvm1),
    K.bool.and_r(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, M), hvm1),
    K.bool.and_r(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, M), Hp.ImgOK.cg(x, M), hvm))

def sx2.lab.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +lk: List<&2, Word(8n)>, +dst: Nat
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Lab{lk}, dst,
       sx2.lab.s(ctx, lk, dst), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => op =>
    sx2.lab.go(x, meta, extra, nregs, m0, ctx, nr, lk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
      sx2.op.mc(x, meta, extra, m0, ctx, op), hpre, tb, her)

def sx2.case.lab(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +lk: List<&2, Word(8n)>, +dst: Nat, kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Lab{lk}, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
         Cg.Cg.Out{Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16),
           Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))),
           Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)), Mc.M.c(0))),
           Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})):
  SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Lab{lk}, dst,
    sx2.lab.s(ctx, lk, dst), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
    kit, sx2.lab.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, lk, dst))

# =============================================================================
# rfl
# =============================================================================

def sx2.rfl.s(+dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0))

def sx2.rfl.nt(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +dst: Nat
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Rfl{}, dst,
       sx2.rfl.s(dst), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => op =>
    +mr = Cg.Cg.nat_max(nr, 1n+dst)
    +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Rfl{}, hpre)
    +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
    +M = Lg.St.cells(st)
    +hvm = sx2.vm_facts(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
    +hvm1 = K.bool.and_l(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, M), Hp.ImgOK.cg(x, M), hvm)
    SE.se.op.rfl(x, meta, extra, nregs, ctx, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
      hep,
      SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Rfl{}, hpre),
      tb,
      SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      sx2.op.make(x, meta, extra, m0, ctx, op), PM.pm.bd_room(x, 1n, L, Bk.Term.Rfl{}, bd, {==}, her),
      K.bool.and_l(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, M), hvm1),
      K.bool.and_r(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, M), hvm1),
      K.bool.and_r(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, M), Hp.ImgOK.cg(x, M), hvm))

def sx2.case.rfl(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +dst: Nat, kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Rfl{}, dst,
       Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
         Cg.Cg.Out{Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)),
           Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}})):
  SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Rfl{}, dst,
    sx2.rfl.s(dst), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
    kit, sx2.rfl.nt(x, meta, extra, nregs, m0, ctx, env, owned, nr, dst))

# =============================================================================
# ref
# =============================================================================

def sx2.Closed(v: Bk.Term) -> Bool:
  SIR.sir.Closed(v)

def sx2.closed.of_cv(v: Bk.Term, +h: {Cg.Cg.is_closed_val(v) == True{} : Bool}) -> {sx2.Closed(v) == True{} : Bool}:
  match v:
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.App{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{q, _, _}:
      match q:
        case Bk.Quan.Q0{}:
          h
        case Bk.Quan.Q1{}:
          h
        case Bk.Quan.Q2{}:
          h
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, _, _}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{_, _, _}:
      h

# BRIDGE: an image cell that reads as a closed term (SS.ImgOK.at, from the context) is a static root
def sx2.img.root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, v) == True{} : Bool},
  +hcl: {sx2.Closed(v) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, c, v, hh, hat, hcl)

def sx2.ctx.consts(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, ctx: Cg.Cg.Ctx,
  h: SS.CtxOk(x, meta, extra, m, ctx)) -> SS.ConstsOk(x, meta, m, Cg.Cg.ctx.consts(ctx)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +s2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (_, p1) = h
      (_, p2) = p1
      (_, p3) = p2
      (_, p4) = p3
      (_, p5) = p4
      (_, p6) = p5
      (_, p7) = p6
      (co, _) = p7
      co

def sx2.ctx.rc(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, ctx: Cg.Cg.Ctx,
  h: SS.CtxOk(x, meta, extra, m, ctx)) -> SS.RefCellsOk(x, meta, m, Cg.Cg.ctx.ref_cells(ctx)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +s2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (_, p1) = h
      (_, p2) = p1
      (_, p3) = p2
      (_, p4) = p3
      (_, p5) = p4
      (_, p6) = p5
      (r, _) = p6
      r

def sx2.subst_cv(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +h: {Cg.Cg.is_closed_val(t) == True{} : Bool}) ->
  {El.Term.subst(t, e, d) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.bool.ff({El.Term.subst(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, e, d) == Bk.Term.Tup{Bk.Quan.Q0{}, a, b} : Bk.Term}, h)
        case Bk.Quan.Q1{}:
          +ha = sx2.subst_cv(a, e, d, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          +hb = sx2.subst_cv(b, e, d, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          %Equal.sym(Bk.Term, El.Term.subst(a, e, d), a, ha) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, El.Term.subst(b, e, d)} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, v => Bk.Term.Tup{Bk.Quan.Q1{}, a, v}, El.Term.subst(b, e, d), b, hb)
        case Bk.Quan.Q2{}:
          +ha = sx2.subst_cv(a, e, d, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          +hb = sx2.subst_cv(b, e, d, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          %Equal.sym(Bk.Term, El.Term.subst(a, e, d), a, ha) : {Bk.Term.Tup{Bk.Quan.Q2{}, _, El.Term.subst(b, e, d)} == Bk.Term.Tup{Bk.Quan.Q2{}, a, b} : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, v => Bk.Term.Tup{Bk.Quan.Q2{}, a, v}, El.Term.subst(b, e, d), b, hb)
    case Bk.Term.Var{i}:
      K.bool.ff({El.Term.subst(Bk.Term.Var{i}, e, d) == Bk.Term.Var{i} : Bk.Term}, h)
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.Ann{x, y}, e, d) == Bk.Term.Ann{x, y} : Bk.Term}, h)
    case Bk.Term.Let{q, v, f}:
      K.bool.ff({El.Term.subst(Bk.Term.Let{q, v, f}, e, d) == Bk.Term.Let{q, v, f} : Bk.Term}, h)
    case Bk.Term.Typ{x}:
      K.bool.ff({El.Term.subst(Bk.Term.Typ{x}, e, d) == Bk.Term.Typ{x} : Bk.Term}, h)
    case Bk.Term.Min{x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.Min{x, y}, e, d) == Bk.Term.Min{x, y} : Bk.Term}, h)
    case Bk.Term.All{q, x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.All{q, x, y}, e, d) == Bk.Term.All{q, x, y} : Bk.Term}, h)
    case Bk.Term.Lam{q, f}:
      K.bool.ff({El.Term.subst(Bk.Term.Lam{q, f}, e, d) == Bk.Term.Lam{q, f} : Bk.Term}, h)
    case Bk.Term.App{q, f, x}:
      K.bool.ff({El.Term.subst(Bk.Term.App{q, f, x}, e, d) == Bk.Term.App{q, f, x} : Bk.Term}, h)
    case Bk.Term.Sig{q, x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.Sig{q, x, y}, e, d) == Bk.Term.Sig{q, x, y} : Bk.Term}, h)
    case Bk.Term.Prj{x}:
      K.bool.ff({El.Term.subst(Bk.Term.Prj{x}, e, d) == Bk.Term.Prj{x} : Bk.Term}, h)
    case Bk.Term.Mat{k, g, m}:
      K.bool.ff({El.Term.subst(Bk.Term.Mat{k, g, m}, e, d) == Bk.Term.Mat{k, g, m} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Term.subst(Bk.Term.Efq{}, e, d) == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{x, y, z}:
      K.bool.ff({El.Term.subst(Bk.Term.Eql{x, y, z}, e, d) == Bk.Term.Eql{x, y, z} : Bk.Term}, h)
    case Bk.Term.Rwt{e0, p, f}:
      K.bool.ff({El.Term.subst(Bk.Term.Rwt{e0, p, f}, e, d) == Bk.Term.Rwt{e0, p, f} : Bk.Term}, h)

def sx2.walk_cv(+v: Bk.Term, +h: {Cg.Cg.is_closed_val(v) == True{} : Bool}) ->
  {El.Eval.walk(v, Nil{}, Nil{}) == Some{Some{v}} : Maybe<Maybe<Bk.Term>>}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, u => Some{Some{u}},
        El.Term.subst(Bk.Term.Tup{q, a, b}, Nil{}, 0n), Bk.Term.Tup{q, a, b},
        sx2.subst_cv(Bk.Term.Tup{q, a, b}, Nil{}, 0n, h))
    case Bk.Term.Var{i}:
      K.bool.ff({El.Eval.walk(Bk.Term.Var{i}, Nil{}, Nil{}) == Some{Some{Bk.Term.Var{i}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Ref{k}:
      K.bool.ff({El.Eval.walk(Bk.Term.Ref{k}, Nil{}, Nil{}) == Some{Some{Bk.Term.Ref{k}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Ann{x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.Ann{x, y}, Nil{}, Nil{}) == Some{Some{Bk.Term.Ann{x, y}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Let{q, x, f}:
      K.bool.ff({El.Eval.walk(Bk.Term.Let{q, x, f}, Nil{}, Nil{}) == Some{Some{Bk.Term.Let{q, x, f}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Typ{x}:
      K.bool.ff({El.Eval.walk(Bk.Term.Typ{x}, Nil{}, Nil{}) == Some{Some{Bk.Term.Typ{x}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Min{x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.Min{x, y}, Nil{}, Nil{}) == Some{Some{Bk.Term.Min{x, y}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.All{q, x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.All{q, x, y}, Nil{}, Nil{}) == Some{Some{Bk.Term.All{q, x, y}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Lam{q, f}:
      K.bool.ff({El.Eval.walk(Bk.Term.Lam{q, f}, Nil{}, Nil{}) == Some{Some{Bk.Term.Lam{q, f}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.App{q, f, x}:
      K.bool.ff({El.Eval.walk(Bk.Term.App{q, f, x}, Nil{}, Nil{}) == Some{Some{Bk.Term.App{q, f, x}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Sig{q, x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.Sig{q, x, y}, Nil{}, Nil{}) == Some{Some{Bk.Term.Sig{q, x, y}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Prj{x}:
      K.bool.ff({El.Eval.walk(Bk.Term.Prj{x}, Nil{}, Nil{}) == Some{Some{Bk.Term.Prj{x}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Mat{k, g, m}:
      K.bool.ff({El.Eval.walk(Bk.Term.Mat{k, g, m}, Nil{}, Nil{}) == Some{Some{Bk.Term.Mat{k, g, m}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Eval.walk(Bk.Term.Efq{}, Nil{}, Nil{}) == Some{Some{Bk.Term.Efq{}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Eql{x, y, z}:
      K.bool.ff({El.Eval.walk(Bk.Term.Eql{x, y, z}, Nil{}, Nil{}) == Some{Some{Bk.Term.Eql{x, y, z}}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Rwt{e0, p, f}:
      K.bool.ff({El.Eval.walk(Bk.Term.Rwt{e0, p, f}, Nil{}, Nil{}) == Some{Some{Bk.Term.Rwt{e0, p, f}}} : Maybe<Maybe<Bk.Term>>}, h)

def sx2.walk_tt(+v: Bk.Term, +h: {Cg.Cg.takes_term(v) == True{} : Bool}) ->
  {El.Eval.walk(v, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match v:
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Var{i}:
      K.bool.ff({El.Eval.walk(Bk.Term.Var{i}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Ref{k}:
      K.bool.ff({El.Eval.walk(Bk.Term.Ref{k}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Ann{x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.Ann{x, y}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Let{q, x, f}:
      K.bool.ff({El.Eval.walk(Bk.Term.Let{q, x, f}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Typ{x}:
      K.bool.ff({El.Eval.walk(Bk.Term.Typ{x}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Min{x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.Min{x, y}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.All{q, x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.All{q, x, y}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.App{q, f, x}:
      K.bool.ff({El.Eval.walk(Bk.Term.App{q, f, x}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Sig{q, x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.Sig{q, x, y}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Tup{q, x, y}:
      K.bool.ff({El.Eval.walk(Bk.Term.Tup{q, x, y}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Enu{ks}:
      K.bool.ff({El.Eval.walk(Bk.Term.Enu{ks}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Lab{k}:
      K.bool.ff({El.Eval.walk(Bk.Term.Lab{k}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Eql{x, y, z}:
      K.bool.ff({El.Eval.walk(Bk.Term.Eql{x, y, z}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Rfl{}:
      K.bool.ff({El.Eval.walk(Bk.Term.Rfl{}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Bk.Term.Rwt{e0, p, f}:
      K.bool.ff({El.Eval.walk(Bk.Term.Rwt{e0, p, f}, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)

def sx2.ctx.both(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, ctx: Cg.Cg.Ctx,
  h: SS.CtxOk(x, meta, extra, m, ctx)) -> SS.RefCellsOk(x, meta, m, Cg.Cg.ctx.ref_cells(ctx)) & SS.ConstsOk(x, meta, m, Cg.Cg.ctx.consts(ctx)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +s2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (_, p1) = h
      (_, p2) = p1
      (_, p3) = p2
      (_, p4) = p3
      (_, p5) = p4
      (_, p6) = p5
      (r, p7) = p6
      (co, _) = p7
      (r, co)

# the facts every leaf of the ref case reads from sx.Pre
def sx2.Hp(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +m0: Cr.Cir.Cells, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +dst: Nat, +e: Bk.Term
) -> Bool:
  SX.sx.Pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) &&
    SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) &&
    SE.ExprNamesOk(Hp.Cx.ks(x), e) && SS.LiveVarsOk(es, e, 0n)

# --- constant (consts trie >= 2): set dst to its STATIC cell ---

def sx2.ref.c.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +v: Bk.Term, +hdb: PrI.e.DefBody(Hp.Cx.ds(x), rk, v),
  +hb: {Cg.Cg.is_closed_val(v) && SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), v) &&
    El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool},
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk))), st,
       st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  +ds = Hp.Cx.ds(x)
  +cat = Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk)
  +mr = Cg.Cg.nat_max(nr, 1n+dst)
  +A1 = Cg.Cg.is_closed_val(v)
  +A2 = SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), cat, v)
  +A3 = El.Eval.vals(ds, v, False{})
  +hcv = K.bool.and_l(A1, A2, K.bool.and_l(A1 && A2, A3, hb))
  +hat = K.bool.and_r(A1, A2, K.bool.and_l(A1 && A2, A3, hb))
  +hv = K.bool.and_r(A1 && A2, A3, hb)
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hr = sx2.img.root(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, cat, v, hcgh, hat, sx2.closed.of_cv(v, hcv))
  +M = Lg.St.cells(st)
  +himg = K.bool.and_i(Hp.V.img(x, M, cat) && SS.V.held.at(x, meta, st, cat, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), M, cat), x, st, L), A3, hr, hv)
  SE.se.op.static_root(x, meta, extra, nregs, ctx, nr, dst, cat, Bk.Term.Ref{rk}, v, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
    hep,
    SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre),
    himg,
    SE.se.steps0.of_1(ds, Bk.Term.Ref{rk}, v, bd,
      SE.se.steps1.of_step(ds, Bk.Term.Ref{rk}, v, bd, PrI.e.call0.step(ds, rk, v, v, hdb, sx2.walk_cv(v, hcv)), tb)),
    SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))

def sx2.ref.c.go2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  cok: SS.ConstsOk.of(True{}, U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1), x, meta, Lg.St.cells(st), rk,
    Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk)),
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk))), st,
       st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  (v, p) = cok
  (hdef, +hb) = p
  PrI.e.has_def_elim(Hp.Cx.ds(x), rk, v,
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk))), st,
      st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)),
    hdef,
    +hdb => sx2.ref.c.fin(x, meta, extra, nregs, m0, ctx, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
      v, hdb, hb, hpre, tb))

def sx2.ref.c.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hc: {U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2) == True{} : Bool},
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd),
  hc0: SS.CtxOk(x, meta, extra, m0, ctx)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk))), st,
       st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  +cat = Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk)
  +mr = Cg.Cg.nat_max(nr, 1n+dst)
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre)
  co = sx2.ctx.consts(x, meta, extra, Lg.St.cells(st), ctx,
    SE.se.op.ctx_ok_frame(x, meta, extra, m0, Lg.St.cells(st), ctx,
      SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      hc0))
  sx2.ref.c.go2(x, meta, extra, nregs, m0, ctx, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
    (%hc : SS.ConstsOk.of(_, U32.is_eq(cat, 1), x, meta, Lg.St.cells(st), rk, cat); co(rk)), hpre, tb)

def sx2.ref.nt_c(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +hc: {U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2) == True{} : Bool}
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Ref{rk}, dst,
       Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => op =>
    sx2.ref.c.go(x, meta, extra, nregs, m0, ctx, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
      hc, hpre, tb, sx2.op.ctx(x, meta, extra, m0, ctx, op))

# --- a def that takes terms (consts trie = 1): set dst to its Ref cell ---

def sx2.ref.t.fin(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  iv: Pr.IsVal(Hp.Cx.ds(x), Bk.Term.Ref{rk}),
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), Bk.Term.Ref{rk}) == True{} : Bool},
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), st,
       st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  (_, +hv) = iv
  +ds = Hp.Cx.ds(x)
  +rat = Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk)
  +mr = Cg.Cg.nat_max(nr, 1n+dst)
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hr = sx2.img.root(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, rat, Bk.Term.Ref{rk}, hcgh, hat, {==})
  +M = Lg.St.cells(st)
  +himg = K.bool.and_i(Hp.V.img(x, M, rat) && SS.V.held.at(x, meta, st, rat, 0n, Bk.Term.Ref{rk}) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), M, rat), x, st, L), El.Eval.vals(ds, Bk.Term.Ref{rk}, False{}), hr, hv)
  SE.se.op.static_root(x, meta, extra, nregs, ctx, nr, dst, rat, Bk.Term.Ref{rk}, Bk.Term.Ref{rk}, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
    hep,
    SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre),
    himg,
    SE.se.steps0.refl(ds, Bk.Term.Ref{rk}, bd, tb),
    SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe))

def sx2.ref.t.iv(+x: Hp.Cx, +rk: List<&2, Word(8n)>, +v: Bk.Term, +hdb: PrI.e.DefBody(Hp.Cx.ds(x), rk, v),
  +htk: {Cg.Cg.takes_term(v) == True{} : Bool}) -> Pr.IsVal(Hp.Cx.ds(x), Bk.Term.Ref{rk}):
  PrI.e.val.ref_waits(Hp.Cx.ds(x), rk, v, hdb, sx2.walk_tt(v, htk))

def sx2.ref.t.go2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  cok: SS.ConstsOk.of(False{}, True{}, x, meta, Lg.St.cells(st), rk, Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk)),
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), Bk.Term.Ref{rk}) == True{} : Bool},
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd)
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), st,
       st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  (v, p) = cok
  (hdef, +htk) = p
  PrI.e.has_def_elim(Hp.Cx.ds(x), rk, v,
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), st,
      st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)),
    hdef,
    +hdb => sx2.ref.t.fin(x, meta, extra, nregs, m0, ctx, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
      sx2.ref.t.iv(x, rk, v, hdb, htk), hat, hpre, tb))

def sx2.ref.t.go3(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hc: {U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2) == False{} : Bool},
  +ht: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1) == True{} : Bool},
  +hne: {U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0) == True{} : Bool},
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd),
  both: SS.RefCellsOk(x, meta, Lg.St.cells(st), Cg.Cg.ctx.ref_cells(ctx)) & SS.ConstsOk(x, meta, Lg.St.cells(st), Cg.Cg.ctx.consts(ctx))
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), st,
       st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
         st, os, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  (rcf, co) = both
  +cat = Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk)
  sx2.ref.t.go2(x, meta, extra, nregs, m0, ctx, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
    (%hc : SS.ConstsOk.of(_, True{}, x, meta, Lg.St.cells(st), rk, cat);
      (%ht : SS.ConstsOk.of(U32.is_ge(cat, 2), _, x, meta, Lg.St.cells(st), rk, cat); co(rk))),
    rcf(rk, hne), hpre, tb)

def sx2.ref.nt_t(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +hc: {U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2) == False{} : Bool},
  +ht: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1) == True{} : Bool},
  +hne: {U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0) == True{} : Bool}
) -> SX.sx.NtOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, Bk.Term.Ref{rk}, dst,
       Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), False{}):
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => her => op =>
    sx2.ref.t.go3(x, meta, extra, nregs, m0, ctx, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
      hc, ht, hne, hpre, tb,
      sx2.ctx.both(x, meta, extra, Lg.St.cells(st), ctx,
        SE.se.op.ctx_ok_frame(x, meta, extra, m0, Lg.St.cells(st), ctx,
          SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
            SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre)),
          SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
            SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre)),
          sx2.op.ctx(x, meta, extra, m0, ctx, op))))

def sx2.ref.t(
  b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +rk: List<&2, Word(8n)>, +dst: Nat,
  +hb: {U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0) == b : Bool},
  +hc: {U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2) == False{} : Bool},
  +ht: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1) == True{} : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ref{rk}, dst,
       Mc.Img.maybe_if(Cg.Cg.Out, b,
         _ => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
           Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
         _ => None{})):
  match b:
    case False{}:
      Unit{}
    case True{}:
      SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ref{rk}, dst,
        Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
        kit, sx2.ref.nt_t(x, meta, extra, nregs, m0, ctx, env, owned, nr, rk, dst, hc, ht, hb))

# --- a def that is neither (consts trie = 0): set dst to its Ref cell, then return it to be run ---

def sx2.cells_set(st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Lg.St.cells(Lg.St.set(st, r, v)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the ret_eval part, at st1 = st with dst set to the Ref cell
def sx2.ref.f.ret(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +self_k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +nr: Nat, +dst: Nat, +rat: U32, +rk: List<&2, Word(8n)>, +loop_in: Bool,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hnrle: {Nat.is_le(nr, nregs) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nr, os) == True{} : Bool},
  +hpar_len: {Nat.is_eq(List.length(&2, El.Arg, p_args), ar) == True{} : Bool},
  +har_nr: {Nat.is_le(Cg.Cg.r.first(ar), nr) == True{} : Bool},
  +hd1: {Nat.is_le(Cg.Cg.r.first(ar), dst) == True{} : Bool},
  +hd2: {Nat.is_lt(dst, nr) == True{} : Bool},
  +hdst_os: {K.Has(SS.OwnItems.regs(os), dst) == False{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
    sp, fs, []) == True{} : Bool},
  +hi3: {Hp.V.img(x, Lg.St.cells(st), rat) && SS.V.held.at(x, meta, st, rat, 0n, Bk.Term.Ref{rk}) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), rat), x, st, L) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd),
  hdo: SE.DecSSs(List.length(&2, SS.OwnItem, os), extra),
  hdp: SE.DecSSs(ar, extra),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}
) -> SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst)]), st,
       st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  +u : Bk.Term = Bk.Term.Ref{rk}
  +F = R.Funcs(extra)
  +R0 = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +st1 = Lg.St.set(st, dst, rat)
  +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, st, L, R0, sp, fs, hh)
  +hlt : {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool} =
    SE.se.nat_lt_via(dst, nr, Lg.St.nregs(st), hd2, SE.se.nat_le_trans(nr, nregs, Lg.St.nregs(st), hnrle, hnregs))
  +erd : {Lg.St.reg(st1, dst) == rat : U32} = SE.se.tr.st_set_reg_hit(st, dst, rat, hlt)
  +hc0 = SE.se.cgh_static_root(x, meta, nregs, st, L, R0, sp, fs, [], rat, 0n, u, hh, hi3)
  +hc1 = SE.se.tr.cgh_set(x, meta, nregs, st, dst, rat, L, Con{Hp.Rt{rat, 0n, u}, R0}, sp, fs, [], hc0)
  +hc2 : {SS.CgH(x, meta, nregs, st1, L, Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, u}, R0}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(st1, dst), rat, erd) :
      {SS.CgH(x, meta, nregs, st1, L, Con{Hp.Rt{_, 0n, u}, R0}, sp, fs, []) == True{} : Bool}; hc1)
  +hfb1 = SE.se.frame_below.set(st, dst, rat, nr, Con{dst, SS.Scratch(ar)},
    K.bool.or_l(Nat.is_eq(dst, dst), K.Has(SS.Scratch(ar), dst), K.nat.is_eq_refl(dst)))
  +har_le_nr : {Nat.is_le(ar, nr) == True{} : Bool} =
    SE.se.nat_le_trans(ar, Cg.Cg.r.first(ar), nr, SE.se.nat_le_add_l(7n, ar), har_nr)
  +epar_eq = K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar, hpar_len)
  +ep01 : {SS.ParamRts(st1, p_args) == SS.ParamRts(st, p_args) : List<&2, Hp.Rt>} =
    SE.se.param_rts.frame.go(p_args, 0n, st, st1, nr, Con{dst, SS.Scratch(ar)}, hfb1,
      (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar_eq) : {Nat.is_le(_, nr) == True{} : Bool}; har_le_nr),
      SE.se.disj_range_of_dst(ar, dst, List.length(&2, El.Arg, p_args), 0n,
        (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar_eq) : {Nat.is_le(_, ar) == True{} : Bool}; SE.se.nat_le_refl(ar)),
        hd1))
  +hin_os = K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nr), hos)
  +eo01 : {SS.OwnItems.rts(st1, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>} =
    SE.se.own_rts.frame(os, st, st1, ar, nr, Con{dst, SS.Scratch(ar)}, hfb1, hin_os,
      SE.se.disj_list_of_dst(SS.OwnItems.regs(os), ar, nr, dst, hin_os, hdst_os))
  +hh1b : {SS.CgH(x, meta, nregs, st1, L,
    Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, u},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st1, os), List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool} =
    %Equal.sym(List<&2, Hp.Rt>, SS.OwnItems.rts(st1, os), SS.OwnItems.rts(st, os), eo01) : {SS.CgH(x, meta, nregs, st1, L,
      Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, u},
        List.append(&2, Hp.Rt, _, List.append(&2, Hp.Rt, SS.ParamRts(st1, p_args), rs_caller))}, sp, fs, []) == True{} : Bool}
    %Equal.sym(List<&2, Hp.Rt>, SS.ParamRts(st1, p_args), SS.ParamRts(st, p_args), ep01) : {SS.CgH(x, meta, nregs, st1, L,
      Con{Hp.Rt{Lg.St.reg(st1, dst), 0n, u},
        List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, _, rs_caller))}, sp, fs, []) == True{} : Bool}
    hc2
  +hm01 = SE.se.tr.memok_set_r(x, st, st, dst, rat, L, bd, hmem)
  +hsf = SE.se.tr.same_fixed_set_r(st, st, dst, rat, SE.se.same_fixed.refl(st))
  +hag = SE.se.tr.img_agree_set_r(x, Lg.St.cells(st), st, dst, rat, SE.se.op.img_agree_refl(x, Lg.St.cells(st)))
  +hfa1 = K.bool.and_i(SS.SameFixed(st, st1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st1)), hsf, hag)
  Q : Cr.Cir.State -> Type = st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, False{}, loop_in, st, p_args, rs_caller, sp, fs, u, bd, st2)
  ex1 : SS.Exec(x, bd, F, Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst), st1,
      st2 => SS.Exec(x, bd, F, Mc.M.nop(), st2, Q)) =
    SE.se.exec.wk(x, bd, F, Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst), st1,
      st2 => SS.TailPost(x, meta, nregs, self_k, ar, qm, False{}, loop_in, st1, p_args, rs_caller, sp, fs, u, bd, st2),
      st2 => SS.Exec(x, bd, F, Mc.M.nop(), st2, Q),
      +st2 => tp2 => SE.se.exec.nop(x, bd, F, st2, Q,
        SE.se.finish_val.tail_compose(x, meta, nregs, self_k, ar, qm, False{}, loop_in, st, st1, L,
          p_args, rs_caller, sp, fs, u, bd, hfa1, SE.se.kept.set(st, dst, rat, rs_caller), SE.se.rts.app_r(SS.ParamRts(st, p_args), rs_caller, x, meta, st, SE.se.rts.app_r(SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), x, meta, st, SE.se.cgh.rts(x, meta, nregs, st, L, R0, sp, fs, [], hh))), hm01, ep01, st2, tp2)),
      SE.se.op.ret_eval(x, meta, extra, nregs, self_k, ar, qm, False{}, loop_in, dst, u, u, st1, L, os, p_args, rs_caller, sp, fs, bd,
        SE.se.nat_lt_via(dst, nr, nregs, hd2, hnrle),
        SE.se.nat_le_trans(Cg.Cg.r.first(ar), nr, nregs, har_nr, hnrle),
        hpar_len,
        SE.se.owned_ok.weaken(ar, nr, nregs, os, hnrle, hos),
        hh1b,
        Inl{SE.se.steps0.refl(Hp.Cx.ds(x), u, bd, tb)},
        SE.se.mem_ok_self(x, st, st1, L, bd, hm01),
        hdo, hdp, mp,
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(Lg.St.set(st, dst, rat)), Lg.St.cells(st), sx2.cells_set(st, dst, rat)) : VM.RefMetaOk(x, meta, _); rm),
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(Lg.St.set(st, dst, rat)), Lg.St.cells(st), sx2.cells_set(st, dst, rat)) : {Hp.ImgOK.cg(x, _) == True{} : Bool}; hic)))
  SE.se.exec.seq(x, bd, F, Mc.M.set(dst, Mc.M.c(rat)), Mc.M.do([Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst)]), st, Q,
    SE.se.exec.set(x, bd, F, dst, Mc.M.c(rat), st, rat,
      s1 => SS.Exec(x, bd, F, Mc.M.do([Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst)]), s1, Q),
      {==}, hlt,
      SE.se.exec.seq(x, bd, F, Cg.Cg.ret_eval(ar, SS.OwnItems.regs(os), dst), Mc.M.nop(), st1, Q, ex1)))

def sx2.ref.f.go2(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hne: {U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0) == True{} : Bool},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd),
  op: SX.sx.Op(x, meta, extra, m0, ctx),
  kk: SX.sx.Kit(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx) & SX.sx.Kit(Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx)
) -> SS.Exec(x, bd, R.Funcs(extra),
       Mc.M.do([Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)]), st,
       st2 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), False{}, loop_in,
         st, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  (ko, kp) = kk
  +ar = Cg.Cg.ctx.arity(ctx)
  +rat = Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk)
  +mr = Cg.Cg.nat_max(nr, 1n+dst)
  +M = Lg.St.cells(st)
  +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre)
  +hep = SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hdf = SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}, hpre)
  +hcgh = SX.sx.ep.cgh(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep)
  +hpar = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n),
    SX.sx.ep.params(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep))
  rcf : SS.RefCellsOk(x, meta, M, Cg.Cg.ctx.ref_cells(ctx)) = sx2.ctx.rc(x, meta, extra, M, ctx,
    SE.se.op.ctx_ok_frame(x, meta, extra, m0, M, ctx,
      SX.sx.pp.im(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      SX.sx.pp.agree(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
      sx2.op.ctx(x, meta, extra, m0, ctx, op)))
  +hi3 = sx2.img.root(x, meta, nregs, st, L, SX.sx.Roots(st, os, p_args, rs_caller), sp, fs, rat, Bk.Term.Ref{rk}, hcgh,
    rcf(rk, hne), {==})
  +hvm = sx2.vm_facts(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe)
  +hvm1 = K.bool.and_l(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, M), Hp.ImgOK.cg(x, M), hvm)
  %ho : SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.ret_eval(ar, _, dst)]), st,
       st2 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), False{}, loop_in,
         st, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2))
  sx2.ref.f.ret(x, meta, extra, nregs, SE.se.ctx.self_k(ctx), ar, SE.se.ctx.qmask(ctx), nr, dst, rat, rk, loop_in,
    st, L, os, p_args, rs_caller, sp, fs, bd,
    SX.sx.ep.nrle(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SX.sx.ep.owned(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    hpar,
    SX.sx.ep.first(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hep),
    SX.sx.df.ne(ar, nr, dst, es, os, hdf), SX.sx.df.lt(ar, nr, dst, es, os, hdf), SX.sx.df.os(ar, nr, dst, es, os, hdf),
    hcgh, hi3,
    SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe),
    tb,
    SX.sx.kit.decs(List.length(&2, SS.OwnItem, os), x, meta, extra, m0, ctx, ko),
    SX.sx.kit.decs(ar, x, meta, extra, m0, ctx, kp),
    K.bool.and_l(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, M), hvm1),
    K.bool.and_r(VM.MetaPrimOkB(x, meta), VM.RefMetaOkB(x, meta, M), hvm1),
    K.bool.and_r(VM.MetaPrimOkB(x, meta) && VM.RefMetaOkB(x, meta, M), Hp.ImgOK.cg(x, M), hvm))

def sx2.ref.f.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>,
  +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +loop_in: Bool,
  +hne: {U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0) == True{} : Bool},
  +ho: {SS.OwnItems.regs(os) == owned : List<&2, Nat>},
  +hpre: {sx2.Hp(x, meta, nregs, m0, ctx, nr, Cg.Cg.nat_max(nr, 1n+dst), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, Bk.Term.Ref{rk}) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Ref{rk}, bd),
  k: SX.sx.Kit(1n+Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx)), x, meta, extra, m0, ctx)
) -> SS.Exec(x, bd, R.Funcs(extra),
       Mc.M.do([Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)]), st,
       st2 => SS.TailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), False{}, loop_in,
         st, p_args, rs_caller, sp, fs, Bk.Term.Ref{rk}, bd, st2)):
  (op, k2) = k
  sx2.ref.f.go2(x, meta, extra, nregs, m0, ctx, owned, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
    hne, ho, hpre, tb, op,
    SX.sx.kit.split(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx), x, meta, extra, m0, ctx, k2))

# the tail branch of a Ref of a def that is neither a constant nor takes terms
def sx2.ref.f(
  b: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  +hb: {U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0) == b : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, True{}, Bk.Term.Ref{rk}, dst,
       Mc.Img.maybe_if(Cg.Cg.Out, b,
         _ =>
           +s = Mc.M.do([
             Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))),
             Cg.Cg.ret_eval(Cg.Cg.ctx.arity(ctx), owned, dst)])
           Some{Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
         _ => None{})):
  match b:
    case False{}:
      Unit{}
    case True{}:
      +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => hfr => +he => +ho => +hpre => tb => her => hroot =>
        sx2.ref.f.go(x, meta, extra, nregs, m0, ctx, owned, nr, rk, dst, st, L, es, os, p_args, rs_caller, sp, fs, bd, loop_in,
          hb, ho, hpre, tb, kit(1n+Nat.add(List.length(&2, SS.OwnItem, os), Cg.Cg.ctx.arity(ctx))))

def sx2.ref.tail(
  tail: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +rk: List<&2, Word(8n)>, +dst: Nat,
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ref{rk}, dst,
       Cg.Cg.expr.ref.tail(tail, Cg.Cg.ctx.arity(ctx), owned, Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), dst, nr)):
  match tail:
    case False{}:
      Unit{}
    case True{}:
      sx2.ref.f(U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0), x, meta, extra, nregs, m0, ctx, env, owned, nr, rk, dst,
        {==}, kit)

def sx2.ref.go(
  is_c: Bool, is_t: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +rk: List<&2, Word(8n)>, +dst: Nat,
  +hc: {U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2) == is_c : Bool},
  +ht: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1) == is_t : Bool},
  kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ref{rk}, dst,
       Cg.Cg.expr.ref.const(is_c, is_t, Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), tail, ctx, owned, rk, dst, nr)):
  match is_c is_t:
    case True{} _:
      SX.sx.leaf(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ref{rk}, dst,
        Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{},
        kit, sx2.ref.nt_c(x, meta, extra, nregs, m0, ctx, env, owned, nr, rk, dst, hc))
    case False{} True{}:
      sx2.ref.t(U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0), x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, rk, dst,
        {==}, hc, ht, kit)
    case False{} False{}:
      sx2.ref.tail(tail, x, meta, extra, nregs, m0, ctx, env, owned, nr, rk, dst, kit)

def sx2.case.ref(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, +tail: Bool, +rk: List<&2, Word(8n)>, +dst: Nat, kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Ref{rk}, dst,
       Cg.Cg.expr.ref.const(U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2),
         U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1), Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk),
         tail, ctx, owned, rk, dst, nr)):
  sx2.ref.go(U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2), U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1),
    x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, rk, dst, {==}, {==}, kit)
