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
import ./sem_expr_main.bend as SX
import ./sem_expr_ops3.bend as OPS3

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
  +st => +L => +es => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in => +he => +ho => +hpre => tb => op =>
    +mr = Cg.Cg.nat_max(nr, 1n+dst)
    +hpe = SX.sx.pe.pre(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre)
    SE.se.op.expr_fold(x, meta, extra, nregs, ctx, nr, dst, e, SS.EnvItems.terms(es), f0, f1, f2, f3, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
      SX.sx.pp.ep(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), SX.sx.pe.dst(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, dst, e, hpre), hfold, tb, SX.sx.pp.mem(x, meta, nregs, m0, ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpe), sx3.op.make(x, meta, extra, m0, ctx, op), SX.sx.bd_room(x, 1n, st, L, bd))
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
  ?TODO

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
  ?TODO

def sx3.succ(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx), +sn: Bk.Term,
  +hn: {Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}) == Some{sn} : Maybe<&2, Bk.Term>}
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                  Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on))):
  ?TODO

def sx3.plain(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +m0: Cr.Cir.Cells,
  +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat, +f: Nat, rec1: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), rec2: SX.sx.Rec(f, x, meta, extra, nregs, m0, ctx), kit: @+n:Nat -> SX.sx.Kit(n, x, meta, extra, m0, ctx)
) -> SX.sx.MOk(x, meta, extra, nregs, m0, ctx, env, owned, nr, tail, Bk.Term.Tup{q, a, b}, dst,
       Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))):
  ?TODO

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
