# compiler: a def body that uses the self loop has a self ref cell
# ================================================================
#
# Cg.tree and Cg.expr set uses_loop only in Cg.ref_call.self, whose is_self test
# includes U32.is_ne(Mc.Img.trie.find(rc, sk), 0). Every other Out either has
# uses_loop False, takes it from one sub-Out, or ORs two. So each Out that the
# compilers give has Bool.not(uses_loop) || sbh.B(ctx).

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ./impl.bend as C
import ./proof.bend as P

# The invariant
# -------------

def sbh.B(ctx: C.Cg.Ctx) -> Bool:
  match ctx:
    case C.Cg.Ctx{sk, _, _, _, _, _, _, rc, _, _, _, _}:
      U32.is_ne(Mc.Img.trie.find(rc, sk), 0)

def sbh.OM(w: Bool, m: Maybe<&2, C.Cg.Out>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{C.Cg.Out{_, _, _, _, _, ul, _}}:
      {Bool.not(ul) || w == True{} : Bool}

def sbh.OA(w: Bool, m: Maybe<&2, C.Cg.ArmsOut>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{C.Cg.ArmsOut{_, _, _, _, _, ul, _}}:
      {Bool.not(ul) || w == True{} : Bool}

def sbh.TOk(w: Bool, task: C.Cg.TTask, res: C.Cg.TRes) -> Data:
  match task:
    case C.Cg.TTask.nat_arms{_}:
      sbh.OA(w, C.Cg.tres.arms(res))
    case C.Cg.TTask.tree{_}:
      sbh.OM(w, C.Cg.tres.out(res))
    case C.Cg.TTask.mat_chain{_, _, _, _, _, _}:
      sbh.OM(w, C.Cg.tres.out(res))
    case C.Cg.TTask.bind{_, _, _}:
      sbh.OM(w, C.Cg.tres.out(res))
    case C.Cg.TTask.prj{_, _}:
      sbh.OM(w, C.Cg.tres.out(res))

# Generic steps
# -------------

def sbh.ior(a: Bool, +c: Bool, +w: Bool,
  +ha: {Bool.not(a) || w == True{} : Bool}, +hc: {Bool.not(c) || w == True{} : Bool}
) -> {Bool.not(a || c) || w == True{} : Bool}:
  match a:
    case True{}:
      ha
    case False{}:
      hc

def sbh.fv(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +s: Cr.Cir.Stmt, +mr: Nat, +dp: U32,
  +cf: Bool, +ue: Bool, +hnt: Bool, +w: Bool
) -> sbh.OM(w, C.Cg.finish_val(tail, k, owned, dst, C.Cg.Out{s, mr, dp, cf, ue, False{}, hnt})):
  match tail:
    case True{}:
      {==}
    case False{}:
      {==}

def sbh.mif(c: Bool, -t: Unit -> Maybe<&2, C.Cg.Out>, -e: Unit -> Maybe<&2, C.Cg.Out>, +w: Bool,
  +ht: sbh.OM(w, t(Unit{})), +he: sbh.OM(w, e(Unit{}))
) -> sbh.OM(w, Mc.Img.maybe_if(C.Cg.Out, c, t, e)):
  match c:
    case True{}:
      ht
    case False{}:
      he

def sbh.live(c: Bool, -t: Unit -> Maybe<&2, C.Cg.Out>, +w: Bool, +ht: sbh.OM(w, t(Unit{}))
) -> sbh.OM(w, C.Cg.ebr.live(c, t)):
  match c:
    case True{}:
      ht
    case False{}:
      Unit{}

def sbh.tbool(c: Bool, -t: Unit -> Maybe<&2, C.Cg.Out>, -e: Unit -> Maybe<&2, C.Cg.Out>, +w: Bool,
  +ht: sbh.OM(w, t(Unit{})), +he: sbh.OM(w, e(Unit{}))
) -> sbh.OM(w, C.Cg.tbr.bool(c, t, e)):
  match c:
    case True{}:
      ht
    case False{}:
      he

# Expression steps
# ----------------

def sbh.var(m: Maybe<&2, Nat>, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +w: Bool
) -> sbh.OM(w, C.Cg.expr.var(m, tail, k, owned, dst, nr)):
  match m:
    case None{}:
      Unit{}
    case Some{+r}:
      sbh.fv(tail, k, owned, dst, Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), C.Cg.nat_max(nr, 1n+dst), 0,
        False{}, False{}, False{}, w)

def sbh.ref.tail(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +dst: Nat, +nr: Nat, +w: Bool
) -> sbh.OM(w, C.Cg.expr.ref.tail(tail, k, owned, rat, dst, nr)):
  match tail:
    case True{}:
      sbh.mif(U32.is_ne(rat, 0),
        _ => Some{C.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), C.Cg.ret_eval(k, owned, dst)]),
          C.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{}, w, {==}, Unit{})
    case False{}:
      Unit{}

def sbh.ref.const(is_c: Bool, is_t: Bool, +cat: U32, +tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>,
  +rk: List<&2, Word(8n)>, +dst: Nat, +nr: Nat, +w: Bool
) -> sbh.OM(w, C.Cg.expr.ref.const(is_c, is_t, cat, tail, ctx, owned, rk, dst, nr)):
  match is_c is_t:
    case True{} _:
      sbh.fv(tail, C.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(cat)), C.Cg.nat_max(nr, 1n+dst), 0,
        False{}, False{}, False{}, w)
    case False{} True{}:
      +rat = Mc.Img.trie.find(C.Cg.ctx.ref_cells(ctx), rk)
      sbh.mif(U32.is_ne(rat, 0),
        _ => C.Cg.finish_val(tail, C.Cg.ctx.arity(ctx), owned, dst,
          C.Cg.Out{Mc.M.set(dst, Mc.M.c(rat)), C.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
        _ => None{}, w,
        sbh.fv(tail, C.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(rat)), C.Cg.nat_max(nr, 1n+dst), 0,
          False{}, False{}, False{}, w),
        Unit{})
    case False{} False{}:
      sbh.ref.tail(tail, C.Cg.ctx.arity(ctx), owned, Mc.Img.trie.find(C.Cg.ctx.ref_cells(ctx), rk), dst, nr, w)

def sbh.join_let(+tail: Bool, +k: Nat, +q: Bk.Quan, +rv: Nat, +owned: List<&2, Nat>, ov: C.Cg.Out, ob: C.Cg.Out,
  +w: Bool, +hb: sbh.OM(w, Some{ob})
) -> sbh.OM(w, C.Cg.out.join_let(tail, k, q, rv, owned, ov, ob)):
  match ov:
    case C.Cg.Out{_, _, _, _, _, _, hntv}:
      match hntv:
        case True{}:
          match ob:
            case C.Cg.Out{_, _, _, _, _, _, _}:
              Unit{}
        case False{}:
          match ob:
            case C.Cg.Out{_, _, _, _, _, _, _}:
              hb

def sbh.let_step(+tail: Bool, +k: Nat, +q: Bk.Quan, +rv: Nat, +owned: List<&2, Nat>,
  mv: Maybe<&2, C.Cg.Out>, mb: Maybe<&2, C.Cg.Out>, +w: Bool, +hb: sbh.OM(w, mb)
) -> sbh.OM(w, C.Cg.bind_out(mv, ov => C.Cg.bind_out(mb, ob => C.Cg.out.join_let(tail, k, q, rv, owned, ov, ob)))):
  match mv mb:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{ov} Some{ob}:
      sbh.join_let(tail, k, q, rv, owned, ov, ob, w, hb)

def sbh.join_con(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rh: Nat, +rt: Nat, +dst: Nat,
  oh: C.Cg.Out, ot: C.Cg.Out, +w: Bool
) -> sbh.OM(w, C.Cg.out.join_con(tail, k, owned, rh, rt, dst, oh, ot)):
  match tail oh ot:
    case True{} C.Cg.Out{_, _, _, _, _, _, _} C.Cg.Out{_, _, _, _, _, _, _}:
      {==}
    case False{} C.Cg.Out{_, _, _, _, _, _, _} C.Cg.Out{_, _, _, _, _, _, _}:
      {==}

def sbh.con_step(+tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat,
  mh: Maybe<&2, C.Cg.Out>, mt: Maybe<&2, C.Cg.Out>, +w: Bool
) -> sbh.OM(w, C.Cg.bind_out(mh, oh => C.Cg.bind_out(mt, ot => C.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot)))):
  match mh mt:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oh} Some{ot}:
      sbh.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot, w)

def sbh.join_succ(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rn: Nat, +dst: Nat, on: C.Cg.Out, +w: Bool
) -> sbh.OM(w, C.Cg.out.join_succ(tail, k, owned, rn, dst, on)):
  match tail on:
    case True{} C.Cg.Out{_, _, _, _, _, _, _}:
      {==}
    case False{} C.Cg.Out{_, _, _, _, _, _, _}:
      {==}

def sbh.succ_step(+tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, mn: Maybe<&2, C.Cg.Out>, +w: Bool
) -> sbh.OM(w, C.Cg.bind_out(mn, on => C.Cg.out.join_succ(tail, k, owned, nr, dst, on))):
  match mn:
    case None{}:
      Unit{}
    case Some{on}:
      sbh.join_succ(tail, k, owned, nr, dst, on, w)

def sbh.join_tup(tail: Bool, +k: Nat, +qv: U32, +owned: List<&2, Nat>, +ra: Nat, +rb: Nat, +dst: Nat,
  oa: C.Cg.Out, ob: C.Cg.Out, +w: Bool
) -> sbh.OM(w, C.Cg.out.join_tup(tail, k, qv, owned, ra, rb, dst, oa, ob)):
  match tail oa ob:
    case True{} C.Cg.Out{_, _, _, _, _, _, _} C.Cg.Out{_, _, _, _, _, _, _}:
      {==}
    case False{} C.Cg.Out{_, _, _, _, _, _, _} C.Cg.Out{_, _, _, _, _, _, _}:
      {==}

def sbh.tup_step(+tail: Bool, +k: Nat, +qv: U32, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat,
  ma: Maybe<&2, C.Cg.Out>, mb: Maybe<&2, C.Cg.Out>, +w: Bool
) -> sbh.OM(w, C.Cg.bind_out(ma, oa => C.Cg.bind_out(mb, ob => C.Cg.out.join_tup(tail, k, qv, owned, nr, 1n+nr, dst, oa, ob)))):
  match ma mb:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oa} Some{ob}:
      sbh.join_tup(tail, k, qv, owned, nr, 1n+nr, dst, oa, ob, w)

def sbh.fold(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, cell: Cr.Cir.Cell, +w: Bool
) -> sbh.OM(w, C.Cg.expr_fold(tail, k, owned, dst, nr, cell)):
  match tail cell:
    case True{} Cr.Cir.Cell{_, _, _, _}:
      {==}
    case False{} Cr.Cir.Cell{_, _, _, _}:
      {==}

def sbh.tup.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +dst: Nat,
  mfold: Maybe<&2, Cr.Cir.Cell>, msing: Maybe<&2, U32>, mcon: Maybe<&2, C.Cg.ConParts>, msucc: Maybe<&2, Bk.Term>, +w: Bool
) -> sbh.OM(w,
  C.Cg.ebr.maybe(Cr.Cir.Cell, mfold,
    cell => C.Cg.expr_fold(tail, C.Cg.ctx.arity(ctx), owned, dst, nr, cell),
    _ => C.Cg.ebr.maybe(U32, msing,
      sc => C.Cg.finish_val(tail, C.Cg.ctx.arity(ctx), owned, dst,
        C.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), C.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
      _ => C.Cg.ebr.maybe(C.Cg.ConParts, mcon,
        cp => C.Cg.tbr.con_parts(cp, ch => ct =>
          C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, ch, nr})), oh =>
            C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
              C.Cg.out.join_con(tail, C.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))),
        _ => C.Cg.ebr.maybe(Bk.Term, msucc,
          sn => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, sn, nr})), on =>
            C.Cg.out.join_succ(tail, C.Cg.ctx.arity(ctx), owned, nr, dst, on)),
          _ => C.Cg.ebr.live(El.Quan.live(q), _ =>
            C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr})), oa =>
              C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                C.Cg.out.join_tup(tail, C.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))))):
  match mfold msing mcon msucc:
    case Some{cell} _ _ _:
      sbh.fold(tail, C.Cg.ctx.arity(ctx), owned, dst, nr, cell, w)
    case None{} Some{+sc} _ _:
      sbh.fv(tail, C.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(sc)), C.Cg.nat_max(nr, 1n+dst), 0,
        False{}, False{}, False{}, w)
    case None{} None{} Some{C.Cg.ConParts{+ch, +ct}} _:
      sbh.con_step(tail, C.Cg.ctx.arity(ctx), owned, dst, nr,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, ch, nr})),
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, ct, 1n+nr})), w)
    case None{} None{} None{} Some{+sn}:
      sbh.succ_step(tail, C.Cg.ctx.arity(ctx), owned, dst, nr,
        C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, sn, nr})), w)
    case None{} None{} None{} None{}:
      +k = C.Cg.ctx.arity(ctx)
      sbh.live(El.Quan.live(q),
        _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr})), oa =>
          C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
            C.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))),
        w,
        sbh.tup_step(tail, k, Mc.Img.quan(q), owned, dst, nr,
          C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 2n+nr, C.Cg.ETask.expr{False{}, a, nr})),
          C.Cg.eres.out(C.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, C.Cg.ETask.expr{False{}, b, 1n+nr})), w))

# Ref calls: the one place that sets uses_loop
# --------------------------------------------

def sbh.bstmt(m: Maybe<&2, Cr.Cir.Stmt>, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, +w: Bool
) -> sbh.OM(w, C.Cg.bind_stmt(m, s => C.Cg.finish_val(tail, k, owned, dst,
      C.Cg.Out{s, C.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}))):
  match m:
    case None{}:
      Unit{}
    case Some{+s}:
      sbh.fv(tail, k, owned, dst, s, C.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, w)

def sbh.direct(tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +rat: U32,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool, +w: Bool
) -> sbh.OM(w, C.Cg.ref_call.direct(tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt)):
  match tail:
    case True{}:
      {==}
    case False{}:
      {==}

def sbh.fallback(tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +cat: U32,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat, +w: Bool
) -> sbh.OM(w, C.Cg.ref_call.fallback(tail, k, owned, rat, cat, args, rs, dst, nr)):
  match tail:
    case True{}:
      sbh.mif(C.Cg.args_all_live(args) && U32.is_ne(rat, 0) &&
        Nat.is_eq(List.length(&2, C.Cg.Arg, args), 1n) && U32.is_eq(cat, 1),
        _ => Some{C.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), C.Cg.build_apps_regs(args, rs, dst), C.Cg.ret_eval(k, owned, dst)]),
          C.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{}, w, {==}, Unit{})
    case False{}:
      Unit{}

def sbh.other(can_direct: Bool, +tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +rat: U32, +cat: U32,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool, +w: Bool
) -> sbh.OM(w, C.Cg.ref_call.other(can_direct, tail, ctx, owned, rat, cat, args, rs, dst, nr, cid, cdp, cpure, chnt)):
  match can_direct:
    case True{}:
      sbh.direct(tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt, w)
    case False{}:
      sbh.fallback(tail, C.Cg.ctx.arity(ctx), owned, rat, cat, args, rs, dst, nr, w)

def sbh.prim.other(+tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +nargs: Nat, +aqm: U32, +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie, +w: Bool
) -> sbh.OM(w,
  C.Cg.ref_call.other(
    U32.is_ne(C.Cg.info.id(Mc.Img.trie.find(cg, hk)), 0) && Nat.is_eq(nargs, C.Cg.info.arity(Mc.Img.trie.find(cg, hk))) &&
      U32.is_eq(aqm, C.Cg.info.qmask(Mc.Img.trie.find(cg, hk))) && U32.is_lt(C.Cg.info.depth(Mc.Img.trie.find(cg, hk)), 10) &&
      U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail,
    tail, ctx, owned, Mc.Img.trie.find(rc, hk), Mc.Img.trie.find(consts, hk), args, rs, dst, nr,
    C.Cg.info.id(Mc.Img.trie.find(cg, hk)), C.Cg.info.depth(Mc.Img.trie.find(cg, hk)),
    C.Cg.info.pure(Mc.Img.trie.find(cg, hk)), C.Cg.info.has_nt(Mc.Img.trie.find(cg, hk)))):
  +cinfo = Mc.Img.trie.find(cg, hk)
  sbh.other(
    U32.is_ne(C.Cg.info.id(cinfo), 0) && Nat.is_eq(nargs, C.Cg.info.arity(cinfo)) &&
      U32.is_eq(aqm, C.Cg.info.qmask(cinfo)) && U32.is_lt(C.Cg.info.depth(cinfo), 10) &&
      U32.is_ne(Mc.Img.trie.find(rc, hk), 0) && tail,
    tail, ctx, owned, Mc.Img.trie.find(rc, hk), Mc.Img.trie.find(consts, hk), args, rs, dst, nr,
    C.Cg.info.id(cinfo), C.Cg.info.depth(cinfo), C.Cg.info.pure(cinfo), C.Cg.info.has_nt(cinfo), w)

def sbh.prim(ctx: C.Cg.Ctx, is_p1: Bool, is_p2: Bool, rs: List<&2, Nat>,
  +tail: Bool, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +pid: U32, +nargs: Nat, +aqm: U32, +args: List<&2, C.Cg.Arg>, +dst: Nat, +nr: Nat, +w: Bool
) -> sbh.OM(w, C.Cg.ref_call.prim(is_p1, is_p2, rs, tail, ctx, owned, hk, pid, nargs, aqm, args, dst, nr)):
  match ctx is_p1 is_p2 rs:
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody} True{} _ Con{+r0, _}:
      sbh.bstmt(C.Cg.emit_prim1(C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg, cbody}, owned, pid, r0, dst),
        tail, kar, owned, dst, nr, w)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody} False{} True{} Con{+r0, Con{+r1, _}}:
      sbh.bstmt(C.Cg.emit_prim2(C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg, cbody}, owned, pid, r0, r1, dst),
        tail, kar, owned, dst, nr, w)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody} True{} True{} Nil{}:
      sbh.prim.other(tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg, cbody}, owned, hk, nargs, aqm, args, Nil{}, dst, nr, rc, consts, cg, w)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody} True{} False{} Nil{}:
      sbh.prim.other(tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg, cbody}, owned, hk, nargs, aqm, args, Nil{}, dst, nr, rc, consts, cg, w)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody} False{} True{} Nil{}:
      sbh.prim.other(tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg, cbody}, owned, hk, nargs, aqm, args, Nil{}, dst, nr, rc, consts, cg, w)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody} False{} True{} Con{+r0, Nil{}}:
      sbh.prim.other(tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg, cbody}, owned, hk, nargs, aqm, args, Con{r0, Nil{}}, dst, nr, rc, consts, cg, w)
    case C.Cg.Ctx{+sk, +sat, +sm, +kar, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody} False{} False{} +rs_all:
      sbh.prim.other(tail, C.Cg.Ctx{sk, sat, sm, kar, sqm, ids, refs, rc, meta, consts, cg, cbody}, owned, hk, nargs, aqm, args, rs_all, dst, nr, rc, consts, cg, w)

def sbh.self(is_self: Bool, +tail: Bool, +ctx: C.Cg.Ctx, +sk: List<&2, Word(8n)>, +sqm: U32, +rc: Mc.Img.Trie,
  +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +nargs: Nat, +aqm: U32, +args: List<&2, C.Cg.Arg>,
  +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +eself: {is_self == (tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(nargs, C.Cg.ctx.arity(ctx)) && U32.is_eq(aqm, sqm) && U32.is_ne(Mc.Img.trie.find(rc, sk), 0)) : Bool}
) -> sbh.OM(U32.is_ne(Mc.Img.trie.find(rc, sk), 0), C.Cg.ref_call.self(is_self, tail, ctx, owned, hk, nargs, aqm, args, rs, dst, nr)):
  match is_self:
    case True{}:
      +pre = tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(nargs, C.Cg.ctx.arity(ctx)) && U32.is_eq(aqm, sqm)
      P.and.r(pre, U32.is_ne(Mc.Img.trie.find(rc, sk), 0),
        Equal.sym(Bool, True{}, pre && U32.is_ne(Mc.Img.trie.find(rc, sk), 0), eself))
    case False{}:
      +mval = Mc.Img.trie.find(C.Cg.ctx.meta(ctx), hk)
      +pid = U32.and(mval, 255)
      +is_p1 = U32.is_ne(pid, 0) && U32.is_le(pid, 11) && Nat.is_eq(nargs, 1n) && U32.is_eq(aqm, 1)
      +is_p2 = U32.is_ge(pid, 12) && Nat.is_eq(nargs, 2n) && U32.is_eq(aqm, 3)
      sbh.prim(ctx, is_p1, is_p2, rs, tail, owned, hk, pid, nargs, aqm, args, dst, nr, U32.is_ne(Mc.Img.trie.find(rc, sk), 0))

def sbh.ref_call(+tail: Bool, ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +args: List<&2, C.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat
) -> sbh.OM(sbh.B(ctx), C.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr)):
  match ctx:
    case C.Cg.Ctx{+sk, +sat, +sm, +k, +sqm, +ids, +refs, +rc, +meta, +consts, +cg, +cbody}:
      +nargs = List.length(&2, C.Cg.Arg, args)
      +aqm = C.Cg.args_qmask(args, 0n, 0)
      +is_self = tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(nargs, k) && U32.is_eq(aqm, sqm) &&
        U32.is_ne(Mc.Img.trie.find(rc, sk), 0)
      sbh.self(is_self, tail, C.Cg.Ctx{sk, sat, sm, k, sqm, ids, refs, rc, meta, consts, cg, cbody}, sk, sqm, rc,
        owned, hk, nargs, aqm, args, rs, dst, nr, {==})

def sbh.then(+k: Nat, ao: C.Cg.ArgsOut, mo: Maybe<&2, C.Cg.Out>, +w: Bool, +h: sbh.OM(w, mo)
) -> sbh.OM(w, C.Cg.args_out.then(k, ao, mo)):
  match ao mo:
    case C.Cg.ArgsOut{_, _, _, _, _, _, _} Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      h
    case C.Cg.ArgsOut{_, _, _, _, _, _, _} None{}:
      Unit{}

def sbh.ref_args_bind(+tail: Bool, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +args: List<&2, C.Cg.Arg>, +dst: Nat, mao: Maybe<&2, C.Cg.ArgsOut>
) -> sbh.OM(sbh.B(ctx), C.Cg.bind_args(mao, ao => C.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao))):
  match mao:
    case None{}:
      Unit{}
    case Some{C.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}}:
      sbh.then(C.Cg.ctx.arity(ctx), C.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
        C.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2), sbh.B(ctx),
        sbh.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2))

def sbh.gen_args_bind(+k: Nat, +owned: List<&2, Nat>, +args: List<&2, C.Cg.Arg>, +dst: Nat, +nr: Nat,
  mao: Maybe<&2, C.Cg.ArgsOut>, +w: Bool
) -> sbh.OM(w, C.Cg.bind_args(mao, ao => C.Cg.ebr.gen_args(k, owned, nr, args, dst, ao))):
  match mao:
    case None{}:
      Unit{}
    case Some{C.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}}:
      +s = Mc.M.do([Mc.M.set(dst, Mc.M.g(nr)), C.Cg.build_apps_regs(args, rs, dst), C.Cg.ret_eval(k, owned, dst)])
      sbh.mif(C.Cg.args_all_live(args) && Nat.is_eq(List.length(&2, C.Cg.Arg, args), 1n),
        _ => C.Cg.args_out.then(k, C.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
          Some{C.Cg.Out{s, C.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}}),
        _ => None{}, w, {==}, Unit{})

def sbh.seq_pair(+k: Nat, oh: C.Cg.Out, oa: C.Cg.Out, +w: Bool, +h: sbh.OM(w, Some{oa})
) -> sbh.OM(w, C.Cg.out.seq_pair(k, oh, oa)):
  match oh oa:
    case C.Cg.Out{_, _, _, _, _, _, _} C.Cg.Out{_, _, _, _, _, _, _}:
      h

def sbh.seq_pair_bind(+k: Nat, mh: Maybe<&2, C.Cg.Out>, ma: Maybe<&2, C.Cg.Out>, +w: Bool, +hma: sbh.OM(w, ma)
) -> sbh.OM(w, C.Cg.bind_out(mh, oh => C.Cg.bind_out(ma, oa => C.Cg.out.seq_pair(k, oh, oa)))):
  match mh ma:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oh} Some{oa}:
      sbh.seq_pair(k, oh, oa, w, hma)

def sbh.app.gen(+f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +dst: Nat, +head: Bk.Term, +args: List<&2, C.Cg.Arg>
) -> sbh.OM(sbh.B(ctx),
  C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr})), oh =>
    C.Cg.bind_out(C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})),
      ao => C.Cg.ebr.gen_args(C.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
      C.Cg.out.seq_pair(C.Cg.ctx.arity(ctx), oh, oa)))):
  +k = C.Cg.ctx.arity(ctx)
  +mao = C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args}))
  sbh.seq_pair_bind(k,
    C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr})),
    C.Cg.bind_args(mao, ao => C.Cg.ebr.gen_args(k, owned, nr, args, dst, ao)), sbh.B(ctx),
    sbh.gen_args_bind(k, owned, args, dst, nr, mao, sbh.B(ctx)))

def sbh.app.go(+f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +dst: Nat, sp: C.Cg.Spine, tail: Bool
) -> sbh.OM(sbh.B(ctx),
  C.Cg.ebr.spine(sp, tail,
    hk_n => +args => C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})),
      ao => C.Cg.ebr.ref_args(tail, ctx, owned, hk_n, args, dst, ao)),
    head => +args => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, head, nr})), oh =>
      C.Cg.bind_out(C.Cg.bind_args(C.Cg.eres.args(C.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, C.Cg.ETask.args{args})),
        ao => C.Cg.ebr.gen_args(C.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa =>
        C.Cg.out.seq_pair(C.Cg.ctx.arity(ctx), oh, oa))))):
  match sp tail:
    case C.Cg.Spine{Bk.Term.Ref{+hk_n}, +args} True{}:
      sbh.ref_args_bind(True{}, ctx, owned, hk_n, args, dst, C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})))
    case C.Cg.Spine{Bk.Term.Ref{+hk_n}, +args} False{}:
      sbh.ref_args_bind(False{}, ctx, owned, hk_n, args, dst, C.Cg.eres.args(C.Cg.expr(f, ctx, env, owned, nr, C.Cg.ETask.args{args})))
    case C.Cg.Spine{Bk.Term.Var{+x}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Var{x}, args)
    case C.Cg.Spine{Bk.Term.Ann{+x, +y}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Ann{x, y}, args)
    case C.Cg.Spine{Bk.Term.Let{+q, +v, +b}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Let{q, v, b}, args)
    case C.Cg.Spine{Bk.Term.Typ{+x}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Typ{x}, args)
    case C.Cg.Spine{Bk.Term.Min{+x, +y}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Min{x, y}, args)
    case C.Cg.Spine{Bk.Term.All{+q, +x, +y}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.All{q, x, y}, args)
    case C.Cg.Spine{Bk.Term.Lam{+q, +b}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Lam{q, b}, args)
    case C.Cg.Spine{Bk.Term.App{+q, +g, +x}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.App{q, g, x}, args)
    case C.Cg.Spine{Bk.Term.Sig{+q, +x, +y}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Sig{q, x, y}, args)
    case C.Cg.Spine{Bk.Term.Tup{+q, +x, +y}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Tup{q, x, y}, args)
    case C.Cg.Spine{Bk.Term.Prj{+h}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Prj{h}, args)
    case C.Cg.Spine{Bk.Term.Enu{+xs}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Enu{xs}, args)
    case C.Cg.Spine{Bk.Term.Lab{+k}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Lab{k}, args)
    case C.Cg.Spine{Bk.Term.Mat{+k, +h, +m}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Mat{k, h, m}, args)
    case C.Cg.Spine{Bk.Term.Efq{}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Efq{}, args)
    case C.Cg.Spine{Bk.Term.Eql{+x, +y, +z}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Eql{x, y, z}, args)
    case C.Cg.Spine{Bk.Term.Rfl{}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Rfl{}, args)
    case C.Cg.Spine{Bk.Term.Rwt{+e, +p, +b}, +args} True{}:
      sbh.app.gen(f, ctx, env, owned, nr, dst, Bk.Term.Rwt{e, p, b}, args)
    case C.Cg.Spine{Bk.Term.Var{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Ann{_, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Let{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Typ{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Min{_, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.All{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Lam{_, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.App{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Sig{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Tup{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Prj{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Enu{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Lab{_}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Mat{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Efq{}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Eql{_, _, _}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Rfl{}, _} False{}:
      Unit{}
    case C.Cg.Spine{Bk.Term.Rwt{_, _, _}, _} False{}:
      Unit{}

# The expression compiler
# -----------------------

def sbh.expr(fuel: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat,
  +tail: Bool, e: Bk.Term, +dst: Nat
) -> sbh.OM(sbh.B(ctx), C.Cg.eres.out(C.Cg.expr(fuel, ctx, env, owned, nr, C.Cg.ETask.expr{tail, e, dst}))):
  match fuel e:
    case 0n _:
      Unit{}
    case 1n++f Bk.Term.Var{+i}:
      sbh.var(C.Cg.env.get(env, i), tail, C.Cg.ctx.arity(ctx), owned, dst, nr, sbh.B(ctx))
    case 1n++f Bk.Term.Lab{+lk}:
      +lid = Mc.Img.trie.find(C.Cg.ctx.ids(ctx), lk)
      sbh.fv(tail, C.Cg.ctx.arity(ctx), owned, dst,
        Bool.pick(Cr.Cir.Stmt, U32.is_le(lid, 16), Mc.M.set(dst, Mc.M.c(Mc.I.lab(lid))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(lid), Mc.M.c(0))),
        C.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, sbh.B(ctx))
    case 1n++f Bk.Term.Ref{+rk}:
      +cat = Mc.Img.trie.find(C.Cg.ctx.consts(ctx), rk)
      sbh.ref.const(U32.is_ge(cat, 2), U32.is_eq(cat, 1), cat, tail, ctx, owned, rk, dst, nr, sbh.B(ctx))
    case 1n++f Bk.Term.Rfl{}:
      sbh.fv(tail, C.Cg.ctx.arity(ctx), owned, dst,
        Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)),
        C.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, sbh.B(ctx))
    case 1n++f Bk.Term.Ann{+x, _}:
      sbh.expr(f, ctx, env, owned, nr, tail, x, dst)
    case 1n++f Bk.Term.Let{+q, +v, +body}:
      +k = C.Cg.ctx.arity(ctx)
      sbh.live(El.Quan.live(q),
        _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})), ov =>
          C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, C.Cg.ETask.expr{tail, body, dst})), ob =>
            C.Cg.out.join_let(tail, k, q, nr, owned, ov, ob))),
        sbh.B(ctx),
        sbh.let_step(tail, k, q, nr, owned,
          C.Cg.eres.out(C.Cg.expr(f, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})),
          C.Cg.eres.out(C.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, C.Cg.ETask.expr{tail, body, dst})),
          sbh.B(ctx), sbh.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, tail, body, dst)))
    case 1n++f Bk.Term.Tup{+q, +a, +b}:
      +e2 : Bk.Term = Bk.Term.Tup{q, a, b}
      sbh.tup.go(f, ctx, env, owned, nr, tail, q, a, b, dst,
        Mc.Img.fold(e2), C.Cg.static_singleton(e2), C.Cg.as_con(e2), C.Cg.as_succ(e2), sbh.B(ctx))
    case 1n++f Bk.Term.App{+aq, +af, +ax}:
      sbh.app.go(f, ctx, env, owned, nr, dst, C.Cg.spine(Bk.Term.App{aq, af, ax}), tail)
    case 1n++f Bk.Term.Typ{_}:
      Unit{}
    case 1n++f Bk.Term.Min{_, _}:
      Unit{}
    case 1n++f Bk.Term.All{_, _, _}:
      Unit{}
    case 1n++f Bk.Term.Lam{_, _}:
      Unit{}
    case 1n++f Bk.Term.Sig{_, _, _}:
      Unit{}
    case 1n++f Bk.Term.Prj{_}:
      Unit{}
    case 1n++f Bk.Term.Enu{_}:
      Unit{}
    case 1n++f Bk.Term.Mat{_, _, _}:
      Unit{}
    case 1n++f Bk.Term.Efq{}:
      Unit{}
    case 1n++f Bk.Term.Eql{_, _, _}:
      Unit{}
    case 1n++f Bk.Term.Rwt{_, _, _}:
      Unit{}

# Case-tree steps
# ---------------

def sbh.arms_cons(m1: Maybe<&2, C.Cg.Out>, m2: Maybe<&2, C.Cg.ArmsOut>, +w: Bool,
  +h1: sbh.OM(w, m1), +h2: sbh.OA(w, m2)
) -> sbh.OA(w, C.Cg.arms_out.cons(m1, m2)):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, +ul1, _}} Some{C.Cg.ArmsOut{_, _, _, _, _, +ul2, _}}:
      sbh.ior(ul1, ul2, w, h1, h2)

def sbh.mat_chain.step(+rlid: Nat, +aid: U32, mh: Maybe<&2, C.Cg.Out>, mm: Maybe<&2, C.Cg.Out>, +w: Bool,
  +hmh: sbh.OM(w, mh), +hmm: sbh.OM(w, mm)
) -> sbh.OM(w, C.Cg.bind_out(mh, oh => C.Cg.bind_out(mm, om => C.Cg.out.if_eq(rlid, aid, oh, om)))):
  match mh mm:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, +ulh, _}} Some{C.Cg.Out{_, _, _, _, _, +ulm, _}}:
      sbh.ior(ulh, ulm, w, hmh, hmm)

def sbh.bind_cell.step(+k: Nat, +q: Bk.Quan, +r: Nat, +owned: List<&2, Nat>, m: Maybe<&2, C.Cg.Out>, +w: Bool, +h: sbh.OM(w, m)
) -> sbh.OM(w, C.Cg.bind_out(m, o => C.Cg.out.bind_cell(k, q, r, owned, o))):
  match m:
    case None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      h

def sbh.bind_nat.step(+k: Nat, +r: Nat, +sub: U32, +rn: Nat, +nr: Nat, m: Maybe<&2, C.Cg.Out>, +w: Bool, +h: sbh.OM(w, m)
) -> sbh.OM(w, C.Cg.bind_out(m, o => C.Cg.out.bind_nat(k, r, sub, rn, nr, o))):
  match m:
    case None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      h

def sbh.bind_unit.step(+ru: Nat, +nr: Nat, m: Maybe<&2, C.Cg.Out>, +w: Bool, +h: sbh.OM(w, m)
) -> sbh.OM(w, C.Cg.bind_out(m, o => C.Cg.out.bind_unit(ru, nr, o))):
  match m:
    case None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      h

def sbh.bind_con_tail.step(+k: Nat, +q: Bk.Quan, +owned: List<&2, Nat>, +rt: Nat, +rn: Nat, +nr: Nat,
  m: Maybe<&2, C.Cg.Out>, +w: Bool, +h: sbh.OM(w, m)
) -> sbh.OM(w, C.Cg.bind_out(m, o => C.Cg.out.bind_con_tail(k, q, owned, rt, rn, nr, o))):
  match m:
    case None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      h

def sbh.bind_word.step(+k: Nat, +r: Nat, +sh: U32, +rn: Nat, +nr: Nat, m: Maybe<&2, C.Cg.Out>, +w: Bool, +h: sbh.OM(w, m)
) -> sbh.OM(w, C.Cg.bind_out(m, o => C.Cg.out.bind_word(k, r, sh, rn, nr, o))):
  match m:
    case None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      h

def sbh.nat_sw.step(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, ma: Maybe<&2, C.Cg.ArmsOut>, mo: Maybe<&2, C.Cg.Out>, +w: Bool,
  +ha: sbh.OA(w, ma), +ho: sbh.OM(w, mo)
) -> sbh.OM(w, C.Cg.bind_arms(ma, ao => C.Cg.bind_out(mo, or => C.Cg.out.nat_sw(ctx, owned, r, ao, or)))):
  match ma mo:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{C.Cg.ArmsOut{_, _, _, _, _, +ula, _}} Some{C.Cg.Out{_, _, _, _, _, +ulr, _}}:
      sbh.ior(ula, ulr, w, ha, ho)

def sbh.mat_cell.step(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +mid: U32, mh: Maybe<&2, C.Cg.Out>, mm: Maybe<&2, C.Cg.Out>, +w: Bool,
  +hmh: sbh.OM(w, mh), +hmm: sbh.OM(w, mm)
) -> sbh.OM(w, C.Cg.bind_out(mh, oh => C.Cg.bind_out(mm, om => C.Cg.out.mat_cell(ctx, owned, r, mid, oh, om)))):
  match mh mm:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, +ulh, _}} Some{C.Cg.Out{_, _, _, _, _, +ulm, _}}:
      sbh.ior(ulh, ulm, w, hmh, hmm)

def sbh.seq_bounded(+k: Nat, oa: C.Cg.Out, ob: C.Cg.Out, +w: Bool, +hb: sbh.OM(w, Some{ob})
) -> sbh.OM(w, C.Cg.out.seq_bounded(k, oa, ob)):
  match oa:
    case C.Cg.Out{_, _, _, _, _, _, hnta}:
      match hnta:
        case True{}:
          match ob:
            case C.Cg.Out{_, _, _, _, _, _, _}:
              Unit{}
        case False{}:
          match ob:
            case C.Cg.Out{_, _, _, _, _, _, _}:
              hb

def sbh.seq_bounded.step(+k: Nat, ma: Maybe<&2, C.Cg.Out>, mb: Maybe<&2, C.Cg.Out>, +w: Bool, +hb: sbh.OM(w, mb)
) -> sbh.OM(w, C.Cg.bind_out(ma, oa => C.Cg.bind_out(mb, ob => C.Cg.out.seq_bounded(k, oa, ob)))):
  match ma mb:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oa} Some{ob}:
      sbh.seq_bounded(k, oa, ob, w, hb)

def sbh.tup_mat_tag(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, otup: C.Cg.Out, oc: C.Cg.Out, +w: Bool,
  +ht: sbh.OM(w, Some{otup}), +hc: sbh.OM(w, Some{oc})
) -> sbh.OM(w, C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))):
  match otup oc:
    case C.Cg.Out{_, _, _, _, _, +ult, _} C.Cg.Out{_, _, _, _, _, +ulc, _}:
      sbh.ior(ulc, ult, w, hc, ht)

def sbh.prj_con.step(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, mt: Maybe<&2, C.Cg.Out>, mc: Maybe<&2, C.Cg.Out>, +w: Bool,
  +hmt: sbh.OM(w, mt), +hmc: sbh.OM(w, mc)
) -> sbh.OM(w, C.Cg.bind_out(mt, otup =>
    +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
    C.Cg.bind_out(mc, oc => C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), ot)))):
  match mt mc:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{otup} Some{oc}:
      sbh.tup_mat_tag(ctx, owned, r, nr, otup, oc, w, hmt, hmc)

def sbh.word_tag(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, otup: C.Cg.Out, on: C.Cg.Out, oc: C.Cg.Out, +w: Bool,
  +ht: sbh.OM(w, Some{otup}), +hn: sbh.OM(w, Some{on}), +hc: sbh.OM(w, Some{oc})
) -> sbh.OM(w, C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
    C.Cg.out.if_tag(r, Mc.T.word(), ow, C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))):
  match otup on oc:
    case C.Cg.Out{_, _, _, _, _, +ult, _} C.Cg.Out{_, _, _, _, _, +uln, _} C.Cg.Out{_, _, _, _, _, +ulc, _}:
      sbh.ior(uln || ulc, ult, w, sbh.ior(uln, ulc, w, hn, hc), ht)

def sbh.prj_word.step2(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat,
  mt: Maybe<&2, C.Cg.Out>, mn: Maybe<&2, C.Cg.Out>, mc: Maybe<&2, C.Cg.Out>, +w: Bool,
  +hmt: sbh.OM(w, mt), +hmn: sbh.OM(w, mn), +hmc: sbh.OM(w, mc)
) -> sbh.OM(w, C.Cg.bind_out(mt, otup =>
    +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
    C.Cg.bind_out(mn, on =>
      C.Cg.bind_out(mc, oc =>
        C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow => C.Cg.out.if_tag(r, Mc.T.word(), ow, ot)))))):
  match mt mn mc:
    case None{} _ _:
      Unit{}
    case Some{_} None{} _:
      Unit{}
    case Some{_} Some{_} None{}:
      Unit{}
    case Some{otup} Some{on} Some{oc}:
      sbh.word_tag(ctx, owned, r, nr, otup, on, oc, w, hmt, hmn, hmc)

def sbh.prj_tup.step(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, mt: Maybe<&2, C.Cg.Out>, +w: Bool, +hmt: sbh.OM(w, mt)
) -> sbh.OM(w, C.Cg.bind_out(mt, otup => Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)})):
  match mt:
    case None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      hmt

def sbh.prj_plain.step(+ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, mb: Maybe<&2, C.Cg.Out>, +w: Bool, +hmb: sbh.OM(w, mb)
) -> sbh.OM(w, C.Cg.bind_out(mb, ob => C.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))):
  match mb:
    case None{}:
      Unit{}
    case Some{C.Cg.Out{_, _, _, _, _, _, _}}:
      hmb

# Case-tree helpers
# -----------------

def sbh.nm.arms(m: Maybe<&2, C.Cg.NatMatch>) -> List<&2, Bk.Term>:
  match m:
    case None{}:
      Nil{}
    case Some{C.Cg.NatMatch{arms, _, _}}:
      arms

def sbh.nm.rest(m: Maybe<&2, C.Cg.NatMatch>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{C.Cg.NatMatch{_, rest, _}}:
      rest

def sbh.nm.cnt(m: Maybe<&2, C.Cg.NatMatch>) -> U32:
  match m:
    case None{}:
      0
    case Some{C.Cg.NatMatch{_, _, cnt}}:
      cnt

def sbh.mats.arms(ms: C.Cg.Mats) -> List<&2, C.Cg.MatArm>:
  match ms:
    case C.Cg.Mats{arms, _}:
      arms

def sbh.mats.miss(ms: C.Cg.Mats) -> Bk.Term:
  match ms:
    case C.Cg.Mats{_, miss}:
      miss

def sbh.maybe_term(m: Maybe<&2, Bk.Term>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{t}:
      t

def sbh.maybe_prj_body(m: Maybe<&2, Bk.Term>) -> Bk.Term:
  match m:
    case Some{Bk.Term.Prj{b}}:
      b
    case _:
      Bk.Term.Rfl{}

def sbh.env_or_zero(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{r}:
      r

def sbh.scrut.head(scruts: List<&2, C.Cg.Scrut>) -> C.Cg.Scrut:
  match scruts:
    case Nil{}:
      C.Cg.Scrut.unit{}
    case Con{s, _}:
      s

def sbh.scrut.tail(scruts: List<&2, C.Cg.Scrut>) -> List<&2, C.Cg.Scrut>:
  match scruts:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def sbh.prj_con_word.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +arms: List<&2, C.Cg.MatArm>, +miss: Bk.Term,
  mc: Maybe<&2, Bk.Term>, mwn: Maybe<&2, Bk.Term>, mwc: Maybe<&2, Bk.Term>, +w: Bool,
  +hmt1: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss}))),
  +hmt2: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss}))),
  +hmt0: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss}))),
  +hcon: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{sbh.maybe_term(mc)}))),
  +hwn: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{sbh.maybe_term(mwn)}))),
  +hwc: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{sbh.maybe_prj_body(mwc)})))
) -> sbh.OM(w,
  C.Cg.tbr.con_word(mc, mwn, mwc,
    bcon => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
      +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
      C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})),
        oc => C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), ot))),
    bnil => bcon2 => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
      +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
      C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})), on =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})), oc =>
          C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow => C.Cg.out.if_tag(r, Mc.T.word(), ow, ot))))),
    _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
      Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))):
  match mc mwn mwc:
    case Some{+bcon} _ _:
      sbh.prj_con.step(ctx, owned, r, nr,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})),
        w, hmt1, hcon)
    case None{} Some{+bnil} Some{Bk.Term.Prj{+bcon2}}:
      sbh.prj_word.step2(ctx, owned, r, nr,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})),
        w, hmt2, hwn, hwc)
    case None{} None{} _:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} None{}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Var{_}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Ref{_}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Ann{_, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Let{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Typ{_}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Min{_, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.All{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Lam{_, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.App{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Sig{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Tup{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Enu{_}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Lab{_}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Mat{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Efq{}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Eql{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Rfl{}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)
    case None{} Some{_} Some{Bk.Term.Rwt{_, _, _}}:
      sbh.prj_tup.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), w, hmt0)

def sbh.prj_cell.is_mat(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, body: Bk.Term, ms: C.Cg.Mats, +w: Bool,
  +ems: {C.Cg.collect_mats(body, C.Cg.ctx.ids(ctx)) == ms : C.Cg.Mats},
  +hmt1: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, sbh.mats.arms(ms), sbh.mats.miss(ms)}))),
  +hmt2: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, sbh.mats.arms(ms), sbh.mats.miss(ms)}))),
  +hmt0: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, sbh.mats.arms(ms), sbh.mats.miss(ms)}))),
  +hcon: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{sbh.maybe_term(C.Cg.find_arm(sbh.mats.arms(ms), Mc.N.con()))}))),
  +hwn: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{sbh.maybe_term(C.Cg.find_arm(sbh.mats.arms(ms), Mc.N.wnil()))}))),
  +hwc: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{sbh.maybe_prj_body(C.Cg.find_arm(sbh.mats.arms(ms), Mc.N.wcon()))}))),
  +hplain: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{body})))
) -> sbh.OM(w,
  C.Cg.tbr.is_mat(body,
    _ => C.Cg.tbr.mats(C.Cg.collect_mats(body, C.Cg.ctx.ids(ctx)), +arms => +miss =>
      C.Cg.tbr.con_word(C.Cg.find_arm(arms, Mc.N.con()), C.Cg.find_arm(arms, Mc.N.wnil()), C.Cg.find_arm(arms, Mc.N.wcon()),
        bcon => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
          +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
          C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})),
            oc => C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), ot))),
        bnil => bcon2 => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
          +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
          C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})), on =>
            C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})), oc =>
              C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow => C.Cg.out.if_tag(r, Mc.T.word(), ow, ot))))),
        _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
          Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))),
    _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{body})), ob =>
      C.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob)))):
  match body ms:
    case Bk.Term.Mat{+mk, +mh, +mm} C.Cg.Mats{+arms, +miss}:
      %Equal.sym(C.Cg.Mats, C.Cg.collect_mats(Bk.Term.Mat{mk, mh, mm}, C.Cg.ctx.ids(ctx)), C.Cg.Mats{arms, miss}, ems) :
        sbh.OM(w, C.Cg.tbr.mats(_, +a2 => +m2 =>
          C.Cg.tbr.con_word(C.Cg.find_arm(a2, Mc.N.con()), C.Cg.find_arm(a2, Mc.N.wnil()), C.Cg.find_arm(a2, Mc.N.wcon()),
            bcon => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, a2, m2})), otup =>
              +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
              C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})),
                oc => C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), ot))),
            bnil => bcon2 => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, a2, m2})), otup =>
              +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
              C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})), on =>
                C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})), oc =>
                  C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow => C.Cg.out.if_tag(r, Mc.T.word(), ow, ot))))),
            _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, a2, m2})), otup =>
              Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))))
      sbh.prj_con_word.go(f, ctx, env, scruts, owned, next_p, nr, r, arms, miss,
        C.Cg.find_arm(arms, Mc.N.con()), C.Cg.find_arm(arms, Mc.N.wnil()), C.Cg.find_arm(arms, Mc.N.wcon()),
        w, hmt1, hmt2, hmt0, hcon, hwn, hwc)
    case Bk.Term.Var{+x} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Var{x}})), w, hplain)
    case Bk.Term.Ref{+x} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Ref{x}})), w, hplain)
    case Bk.Term.Ann{+x, +y} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Ann{x, y}})), w, hplain)
    case Bk.Term.Let{+q, +v, +b} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Let{q, v, b}})), w, hplain)
    case Bk.Term.Typ{+x} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Typ{x}})), w, hplain)
    case Bk.Term.Min{+x, +y} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Min{x, y}})), w, hplain)
    case Bk.Term.All{+q, +x, +y} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.All{q, x, y}})), w, hplain)
    case Bk.Term.Lam{+q, +b} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Lam{q, b}})), w, hplain)
    case Bk.Term.App{+q, +g, +x} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.App{q, g, x}})), w, hplain)
    case Bk.Term.Sig{+q, +x, +y} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Sig{q, x, y}})), w, hplain)
    case Bk.Term.Tup{+q, +x, +y} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Tup{q, x, y}})), w, hplain)
    case Bk.Term.Prj{+h} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Prj{h}})), w, hplain)
    case Bk.Term.Enu{+xs} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Enu{xs}})), w, hplain)
    case Bk.Term.Lab{+k} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Lab{k}})), w, hplain)
    case Bk.Term.Efq{} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Efq{}})), w, hplain)
    case Bk.Term.Eql{+x, +y, +z} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Eql{x, y, z}})), w, hplain)
    case Bk.Term.Rfl{} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Rfl{}})), w, hplain)
    case Bk.Term.Rwt{+e, +p, +b} _:
      sbh.prj_plain.step(ctx, owned, r, nr, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Rwt{e, p, b}})), w, hplain)

def sbh.prj_cell.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  mnat: Maybe<&2, C.Cg.NatMatch>, +w: Bool,
  +hnarms: sbh.OA(w, C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{sbh.nm.arms(mnat)}))),
  +hnrest: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, sbh.nm.cnt(mnat)}, C.Cg.push_units(U32.to_nat(sbh.nm.cnt(mnat)), scruts)}, owned, next_p, nr, C.Cg.TTask.tree{sbh.nm.rest(mnat)}))),
  +hother: sbh.OM(w,
    C.Cg.tbr.is_mat(body,
      _ => C.Cg.tbr.mats(C.Cg.collect_mats(body, C.Cg.ctx.ids(ctx)), +arms => +miss =>
        C.Cg.tbr.con_word(C.Cg.find_arm(arms, Mc.N.con()), C.Cg.find_arm(arms, Mc.N.wnil()), C.Cg.find_arm(arms, Mc.N.wcon()),
          bcon => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
            +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
            C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})),
              oc => C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), ot))),
          bnil => bcon2 => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
            +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
            C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})), on =>
              C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})), oc =>
                C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow => C.Cg.out.if_tag(r, Mc.T.word(), ow, ot))))),
          _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
            Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))),
      _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{body})), ob =>
        C.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))))
) -> sbh.OM(w,
  C.Cg.tbr.nat(mnat,
    nm => C.Cg.tbr.nat_match(nm, arms => rest => +cnt =>
      C.Cg.bind_arms(C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{arms})), ao =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, cnt}, C.Cg.push_units(U32.to_nat(cnt), scruts)},
          owned, next_p, nr, C.Cg.TTask.tree{rest})), or => C.Cg.out.nat_sw(ctx, owned, r, ao, or)))),
    _ => C.Cg.tbr.is_mat(body,
      _ => C.Cg.tbr.mats(C.Cg.collect_mats(body, C.Cg.ctx.ids(ctx)), +arms => +miss =>
        C.Cg.tbr.con_word(C.Cg.find_arm(arms, Mc.N.con()), C.Cg.find_arm(arms, Mc.N.wnil()), C.Cg.find_arm(arms, Mc.N.wcon()),
          bcon => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
            +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
            C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})),
              oc => C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), ot))),
          bnil => bcon2 => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
            +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
            C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})), on =>
              C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})), oc =>
                C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow => C.Cg.out.if_tag(r, Mc.T.word(), ow, ot))))),
          _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
            Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))),
      _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{body})), ob =>
        C.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))))):
  match mnat:
    case None{}:
      hother
    case Some{C.Cg.NatMatch{+arms, +rest, +cnt}}:
      sbh.nat_sw.step(ctx, owned, r,
        C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{arms})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, cnt}, C.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, C.Cg.TTask.tree{rest})),
        w, hnarms, hnrest)

def sbh.lam_nil.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>,
  +next_p: Nat, +nr: Nat, +q: Bk.Quan, +body: Bk.Term, b: Bool, +w: Bool,
  +hrec: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{Bool.pick(Nat, b, next_p, 0n)}, body})))
) -> sbh.OM(w, C.Cg.tbr.bool(b, _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{next_p}, body})), _ => None{})):
  match b:
    case False{}:
      Unit{}
    case True{}:
      hrec

def sbh.prj_nil.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>,
  +next_p: Nat, +nr: Nat, +body: Bk.Term, b: Bool, +w: Bool,
  +hrec: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{Bool.pick(Nat, b, next_p, 0n)}, body})))
) -> sbh.OM(w, C.Cg.tbr.bool(b, _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{next_p}, body})), _ => None{})):
  match b:
    case False{}:
      Unit{}
    case True{}:
      hrec

def sbh.tree.lam.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +q: Bk.Quan, +body: Bk.Term, +w: Bool,
  +hnil: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{Bool.pick(Nat, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), next_p, 0n)}, body}))),
  +hcon: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, sbh.scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.bind{q, sbh.scrut.head(scruts), body})))
) -> sbh.OM(w, C.Cg.tres.out(C.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{Bk.Term.Lam{q, body}}))):
  match scruts:
    case Nil{}:
      sbh.lam_nil.go(f, ctx, env, owned, next_p, nr, q, body, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), w, hnil)
    case Con{+s, +rest}:
      sbh.tbool(El.Quan.live(q),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.bind{q, s, body})), _ => None{},
        w, hcon, Unit{})

def sbh.tree.prj.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +body: Bk.Term, +w: Bool,
  +hnil: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{Bool.pick(Nat, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), next_p, 0n)}, body}))),
  +hcon: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, sbh.scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.prj{sbh.scrut.head(scruts), body})))
) -> sbh.OM(w, C.Cg.tres.out(C.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{Bk.Term.Prj{body}}))):
  match scruts:
    case Nil{}:
      sbh.prj_nil.go(f, ctx, env, owned, next_p, nr, body, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), w, hnil)
    case Con{+s, +rest}:
      hcon

def sbh.tree.mat.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +w: Bool,
  +hh: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, sbh.scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.tree{h}))),
  +hm: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{m})))
) -> sbh.OM(w, C.Cg.tres.out(C.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}}))):
  match scruts:
    case Nil{}:
      Unit{}
    case Con{C.Cg.Scrut.unit{}, +rest}:
      sbh.tbool(U32.is_eq(Mc.Img.trie.find(C.Cg.ctx.ids(ctx), mk), Mc.N.unit()),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.tree{h})),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, rest}, owned, next_p, nr, C.Cg.TTask.tree{m})),
        w, hh, hm)
    case Con{C.Cg.Scrut.cell{+r}, +rest}:
      sbh.mat_cell.step(ctx, owned, r, Mc.Img.trie.find(C.Cg.ctx.ids(ctx), mk),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.tree{h})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, C.Cg.TTask.tree{m})),
        w, hh, hm)
    case Con{C.Cg.Scrut.nat_rem{_, _}, _}:
      {==}
    case Con{C.Cg.Scrut.con_tail{_}, _}:
      {==}
    case Con{C.Cg.Scrut.con_pair{_, _}, _}:
      {==}
    case Con{C.Cg.Scrut.word_tail{_, _}, _}:
      {==}
    case Con{C.Cg.Scrut.word_val{_, _}, _}:
      {==}

def sbh.env_var.go(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fn: Bk.Term, m: Maybe<&2, Nat>, +w: Bool,
  +hrec: sbh.OM(w, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{sbh.env_or_zero(m)}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn})))
) -> sbh.OM(w, C.Cg.tbr.env_var(m, rv => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn})))):
  match m:
    case None{}:
      Unit{}
    case Some{+rv}:
      hrec

def sbh.leaf_expr(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +leaf: Bk.Term
) -> sbh.OM(sbh.B(ctx),
  C.Cg.tbr.bool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, C.Cg.ctx.arity(ctx)),
    _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, leaf, nr})),
    _ => None{})):
  sbh.tbool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, C.Cg.ctx.arity(ctx)),
    _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, leaf, nr})), _ => None{},
    sbh.B(ctx), sbh.expr(128n, ctx, env, owned, 1n+nr, True{}, leaf, nr), Unit{})

def sbh.app_nonvar(
  +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hfn: sbh.OM(sbh.B(ctx), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})))
) -> sbh.OM(sbh.B(ctx),
  C.Cg.tbr.bool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, C.Cg.ctx.arity(ctx)),
    _ => C.Cg.tbr.bool(El.Quan.live(aq) && C.Cg.takes_term(fn),
      _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})), oa =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})), ob =>
          C.Cg.out.seq_bounded(C.Cg.ctx.arity(ctx), oa, ob))),
      _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))),
    _ => None{})):
  +k = C.Cg.ctx.arity(ctx)
  +w = sbh.B(ctx)
  sbh.tbool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, k),
    _ => C.Cg.tbr.bool(El.Quan.live(aq) && C.Cg.takes_term(fn),
      _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})), oa =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})), ob =>
          C.Cg.out.seq_bounded(k, oa, ob))),
      _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))),
    _ => None{}, w,
    sbh.tbool(El.Quan.live(aq) && C.Cg.takes_term(fn),
      _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})), oa =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})), ob =>
          C.Cg.out.seq_bounded(k, oa, ob))),
      _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})),
      w,
      sbh.seq_bounded.step(k,
        C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})),
        w, hfn),
      sbh.expr(128n, ctx, env, owned, 1n+nr, True{}, Bk.Term.App{aq, fn, arg}, nr)),
    Unit{})

# The case-tree compiler
# ----------------------

def sbh.tree(fuel: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, task: C.Cg.TTask
) -> sbh.TOk(sbh.B(ctx), task, C.Cg.tree(fuel, ctx, env, scruts, owned, next_p, nr, task)):
  match fuel task:
    case 0n C.Cg.TTask.nat_arms{_}:
      Unit{}
    case 0n C.Cg.TTask.tree{_}:
      Unit{}
    case 0n C.Cg.TTask.mat_chain{_, _, _, _, _, _}:
      Unit{}
    case 0n C.Cg.TTask.bind{_, _, _}:
      Unit{}
    case 0n C.Cg.TTask.prj{_, _}:
      Unit{}
    case 1n++f C.Cg.TTask.nat_arms{Nil{}}:
      {==}
    case 1n++f C.Cg.TTask.nat_arms{Con{+arm, +rest}}:
      sbh.arms_cons(
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{arm})),
        C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{rest})), sbh.B(ctx),
        sbh.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{arm}),
        sbh.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{rest}))
    case 1n++f C.Cg.TTask.mat_chain{+rlab, +rpay, _, _, Nil{}, +miss}:
      sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rlab}, Con{C.Cg.Scrut.cell{rpay}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{miss})
    case 1n++f C.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Con{C.Cg.MatArm{+aid, +body}, +rest}, +miss}:
      +is_skip = (U32.is_eq(sm, 1) && U32.is_eq(aid, Mc.N.con())) ||
        (U32.is_eq(sm, 2) && (U32.is_eq(aid, Mc.N.wnil()) || U32.is_eq(aid, Mc.N.wcon())))
      sbh.mat_chain.step(rlid, aid,
        C.Cg.tbr.bool(is_skip,
          _ => Some{C.Cg.Out{C.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}},
          _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{body}))),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})),
        sbh.B(ctx),
        sbh.tbool(is_skip,
          _ => Some{C.Cg.Out{C.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}},
          _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{body})),
          sbh.B(ctx), {==},
          sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{body})),
        sbh.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss}))
    case 1n++f C.Cg.TTask.bind{+q, C.Cg.Scrut.cell{+r}, +body}:
      sbh.bind_cell.step(C.Cg.ctx.arity(ctx), q, r, owned,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body})), sbh.B(ctx),
        sbh.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body}))
    case 1n++f C.Cg.TTask.bind{_, C.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      +k = C.Cg.ctx.arity(ctx)
      sbh.tbool(U32.is_zero(sub),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body})),
        _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})),
          o => C.Cg.out.bind_nat(k, r, sub, nr, nr, o)),
        sbh.B(ctx),
        sbh.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body}),
        sbh.bind_nat.step(k, r, sub, nr, nr,
          C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), sbh.B(ctx),
          sbh.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})))
    case 1n++f C.Cg.TTask.bind{_, C.Cg.Scrut.unit{}, +body}:
      sbh.bind_unit.step(nr, nr,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, C.Cg.TTask.tree{body})), sbh.B(ctx),
        sbh.tree(f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, C.Cg.TTask.tree{body}))
    case 1n++f C.Cg.TTask.bind{+q, C.Cg.Scrut.con_tail{+rt}, +body}:
      sbh.bind_con_tail.step(C.Cg.ctx.arity(ctx), q, owned, rt, nr, nr,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), sbh.B(ctx),
        sbh.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body}))
    case 1n++f C.Cg.TTask.bind{_, C.Cg.Scrut.word_val{+r, +sh}, +body}:
      sbh.bind_word.step(C.Cg.ctx.arity(ctx), r, sh, nr, nr,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), sbh.B(ctx),
        sbh.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body}))
    case 1n++f C.Cg.TTask.bind{_, C.Cg.Scrut.word_tail{_, _}, _}:
      {==}
    case 1n++f C.Cg.TTask.bind{_, C.Cg.Scrut.con_pair{_, _}, _}:
      {==}
    case 1n++f C.Cg.TTask.prj{C.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rh}, Con{C.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body})
    case 1n++f C.Cg.TTask.prj{C.Cg.Scrut.con_tail{+rt}, +body}:
      sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rt}, Con{C.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body})
    case 1n++f C.Cg.TTask.prj{C.Cg.Scrut.word_tail{+r, +sh}, +body}:
      sbh.tree(f, ctx, env, Con{C.Cg.Scrut.word_val{r, sh}, Con{C.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body})
    case 1n++f C.Cg.TTask.prj{C.Cg.Scrut.cell{+r}, +body}:
      +mnat = C.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{})
      +ms = C.Cg.collect_mats(body, C.Cg.ctx.ids(ctx))
      sbh.prj_cell.go(f, ctx, env, scruts, owned, next_p, nr, r, body, mnat, sbh.B(ctx),
        sbh.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{sbh.nm.arms(mnat)}),
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, sbh.nm.cnt(mnat)}, C.Cg.push_units(U32.to_nat(sbh.nm.cnt(mnat)), scruts)}, owned, next_p, nr, C.Cg.TTask.tree{sbh.nm.rest(mnat)}),
        sbh.prj_cell.is_mat(f, ctx, env, scruts, owned, next_p, nr, r, body, ms, sbh.B(ctx), {==},
          sbh.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, sbh.mats.arms(ms), sbh.mats.miss(ms)}),
          sbh.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, sbh.mats.arms(ms), sbh.mats.miss(ms)}),
          sbh.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, sbh.mats.arms(ms), sbh.mats.miss(ms)}),
          sbh.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{sbh.maybe_term(C.Cg.find_arm(sbh.mats.arms(ms), Mc.N.con()))}),
          sbh.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{sbh.maybe_term(C.Cg.find_arm(sbh.mats.arms(ms), Mc.N.wnil()))}),
          sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{sbh.maybe_prj_body(C.Cg.find_arm(sbh.mats.arms(ms), Mc.N.wcon()))}),
          sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{body})))
    case 1n++f C.Cg.TTask.prj{C.Cg.Scrut.nat_rem{_, _}, _}:
      {==}
    case 1n++f C.Cg.TTask.prj{C.Cg.Scrut.unit{}, _}:
      {==}
    case 1n++f C.Cg.TTask.prj{C.Cg.Scrut.word_val{_, _}, _}:
      {==}
    case 1n++f C.Cg.TTask.tree{Bk.Term.Lam{+q, +body}}:
      +b = Nat.is_lt(next_p, C.Cg.ctx.arity(ctx))
      sbh.tree.lam.go(f, ctx, env, scruts, owned, next_p, nr, q, body, sbh.B(ctx),
        sbh.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{Bool.pick(Nat, b, next_p, 0n)}, body}),
        sbh.tree(f, ctx, env, sbh.scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.bind{q, sbh.scrut.head(scruts), body}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.Prj{+body}}:
      +b = Nat.is_lt(next_p, C.Cg.ctx.arity(ctx))
      sbh.tree.prj.go(f, ctx, env, scruts, owned, next_p, nr, body, sbh.B(ctx),
        sbh.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{Bool.pick(Nat, b, next_p, 0n)}, body}),
        sbh.tree(f, ctx, env, sbh.scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.prj{sbh.scrut.head(scruts), body}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.Mat{+mk, +h, +m}}:
      sbh.tree.mat.go(f, ctx, env, scruts, owned, next_p, nr, mk, h, m, sbh.B(ctx),
        sbh.tree(f, ctx, env, sbh.scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.tree{h}),
        sbh.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{m}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.Efq{}}:
      sbh.tbool(Bool.not(List.is_empty(&2, C.Cg.Scrut, scruts)) || Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)),
        _ => Some{C.Cg.Out{C.Cg.stuck(C.Cg.ctx.arity(ctx), owned), nr, 0, True{}, False{}, False{}, False{}}},
        _ => None{}, sbh.B(ctx), {==}, Unit{})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Ann{+x, _}}:
      sbh.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{x})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Let{+q, +v, +body}}:
      +k = C.Cg.ctx.arity(ctx)
      sbh.live(El.Quan.live(q),
        _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})), ov =>
          C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), ob =>
            C.Cg.out.join_let(True{}, k, q, nr, owned, ov, ob))),
        sbh.B(ctx),
        sbh.let_step(True{}, k, q, nr, owned,
          C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})),
          C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})),
          sbh.B(ctx), sbh.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Var{+vi}}}:
      +k = C.Cg.ctx.arity(ctx)
      +m = C.Cg.env.get(env, vi)
      sbh.tbool(C.Cg.app_takes(fn),
        _ => C.Cg.tbr.bool(El.Quan.live(aq),
          _ => C.Cg.tbr.env_var(m, rv => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn}))),
          _ => None{}),
        _ => C.Cg.tbr.bool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, k),
          _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr})), _ => None{}),
        sbh.B(ctx),
        sbh.tbool(El.Quan.live(aq),
          _ => C.Cg.tbr.env_var(m, rv => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn}))),
          _ => None{}, sbh.B(ctx),
          sbh.env_var.go(f, ctx, env, scruts, owned, next_p, nr, fn, m, sbh.B(ctx),
            sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{sbh.env_or_zero(m)}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn})),
          Unit{}),
        sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ref{+x}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{x},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ann{+x, +y}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{x, y},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Let{+q, +v, +b}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{q, v, b},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Typ{+x}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{x},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Min{+x, +y}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{x, y},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.All{+q, +x, +y}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{q, x, y},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lam{+q, +b}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{q, b},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.App{+q, +g, +x}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{q, g, x},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Sig{+q, +x, +y}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{q, x, y},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Tup{+q, +x, +y}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{q, x, y},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Prj{+h}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{h},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Enu{+xs}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{xs},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lab{+k}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{k},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Mat{+k, +h, +m}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{k, h, m},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Efq{}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Eql{+x, +y, +z}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{x, y, z},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rfl{}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rwt{+e, +p, +b}}}:
      sbh.app_nonvar(f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{e, p, b},
        sbh.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}))
    case 1n++f C.Cg.TTask.tree{Bk.Term.Var{+x}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Var{x})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Ref{+x}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Ref{x})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Typ{+x}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Typ{x})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Min{+x, +y}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Min{x, y})
    case 1n++f C.Cg.TTask.tree{Bk.Term.All{+q, +x, +y}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.All{q, x, y})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Sig{+q, +x, +y}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Sig{q, x, y})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Tup{+q, +x, +y}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Tup{q, x, y})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Enu{+xs}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Enu{xs})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Lab{+k}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Lab{k})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Eql{+x, +y, +z}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Eql{x, y, z})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Rfl{}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Rfl{})
    case 1n++f C.Cg.TTask.tree{Bk.Term.Rwt{+e, +p, +b}}:
      sbh.leaf_expr(f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Rwt{e, p, b})
