# The Ann node of Cg.tree (stm.case.ann): Cg.tree compiles x of Ann{x, _} at the same node.
# The walk stops at an Ann (it is a leaf), so the child gets the Eval-forward premise Fwd:
# the call reaches spine(ys, Ann{x', T'}), which steps (Ann erasure) to spine(ys, x').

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
import ../Machine/canon/spec.bend as C
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/prims/spec.bend as Pr
import ../Machine/prims/impl.bend as PrI
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ./sem_tree.bend as ST
import ./sem_expr.bend as SE
import ./sem_expr_main.bend as SX
import ./sem_tree_eval.bend as STE
import ./sem_tree_g5s.bend as SG
import ./sem_tree_main.bend as STM

# =============================================================================
# 1. Bool and Nat facts
# =============================================================================

def tann.orf(b: Bool, +h: {b || False{} == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def tann.mul_le(+n: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(n, a), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      SE.se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, tann.mul_le(p, a, b, h))

# no params are left after a leaf of sig.go (Sg.leaf), so next_p is past the arity
def tann.leaf_le(np: Nat, pa: List<&2, El.Arg>, ar: Nat, +n: Nat,
  +hlen: {Nat.is_eq(List.length(&2, El.Arg, pa), ar) == True{} : Bool},
  +h: {SG.tg5.Sg.leaf(n, SS.ArgsDrop(np, pa)) || Nat.is_le(ar, np) == True{} : Bool}) ->
  {Nat.is_le(ar, np) == True{} : Bool}:
  match np pa:
    case 0n Nil{}:
      match ar:
        case 0n:
          {==}
        case 1n+a2:
          K.bool.ff({Nat.is_le(1n+a2, 0n) == True{} : Bool}, hlen)
    case 0n Con{+y, +rest}:
      h
    case 1n+p Nil{}:
      match ar:
        case 0n:
          {==}
        case 1n+a2:
          K.bool.ff({Nat.is_le(1n+a2, 1n+p) == True{} : Bool}, hlen)
    case 1n+p Con{+y, +rest}:
      match ar:
        case 0n:
          {==}
        case 1n+a2:
          tann.leaf_le(p, rest, a2, n, hlen, h)

# =============================================================================
# 2. The node facts of Ann{a, aT} give those of a
# =============================================================================

def tann.lv(es: List<&2, SS.EnvItem>, +a: Bk.Term, +aT: Bk.Term, +d: Nat,
  +h: {SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, d) == True{} : Bool}) -> {SS.LiveVarsOk(es, a, d) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, +live, _}, +rest}:
      K.bool.and_i(live || Bool.not(Cg.Cg.free_in(a, d)), SS.LiveVarsOk(rest, a, 1n+d),
        K.bool.and_l(live || Bool.not(Cg.Cg.free_in(a, d)), SS.LiveVarsOk(rest, Bk.Term.Ann{a, aT}, 1n+d), h),
        tann.lv(rest, a, aT, 1n+d, K.bool.and_r(live || Bool.not(Cg.Cg.free_in(a, d)), SS.LiveVarsOk(rest, Bk.Term.Ann{a, aT}, 1n+d), h)))

def tann.p4.go(+es: List<&2, SS.EnvItem>, +a: Bk.Term, +aT: Bk.Term, +vs: Bool, -e: Bool,
  +h: {(SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && vs) || False{} == True{} : Bool}) ->
  {(SS.LiveVarsOk(es, a, 0n) && vs) || e == True{} : Bool}:
  +hx = tann.orf(SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && vs, h)
  K.bool.or_l(SS.LiveVarsOk(es, a, 0n) && vs, e,
    K.bool.and_i(SS.LiveVarsOk(es, a, 0n), vs,
      tann.lv(es, a, aT, 0n, K.bool.and_l(SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n), vs, hx)),
      K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n), vs, hx)))

def tann.p4(+es: List<&2, SS.EnvItem>, +a: Bk.Term, +aT: Bk.Term, +vs: Bool, n: Nat,
  +h: {(SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && vs) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, n) == True{} : Bool}) ->
  {(SS.LiveVarsOk(es, a, 0n) && vs) || SG.tg5.Ef(a, n) == True{} : Bool}:
  match n:
    case 0n:
      tann.p4.go(es, a, aT, vs, SG.tg5.Ef(a, 0n), h)
    case 1n+s:
      tann.p4.go(es, a, aT, vs, SG.tg5.Ef(a, 1n+s), h)

def tann.p6(+a: Bk.Term, +aT: Bk.Term, n: Nat, +np: Nat, +pa: List<&2, El.Arg>, +ar: Nat,
  +hlen: {Nat.is_eq(List.length(&2, El.Arg, pa), ar) == True{} : Bool},
  +h: {SG.tg5.Sg(Bk.Term.Ann{a, aT}, n, SS.ArgsDrop(np, pa)) || Nat.is_le(ar, np) == True{} : Bool}) ->
  {SG.tg5.Sg(a, n, SS.ArgsDrop(np, pa)) || Nat.is_le(ar, np) == True{} : Bool}:
  match n:
    case 0n:
      K.bool.or_r(SG.tg5.Sg(a, 0n, SS.ArgsDrop(np, pa)), Nat.is_le(ar, np), tann.leaf_le(np, pa, ar, 0n, hlen, h))
    case 1n++s:
      K.bool.or_r(SG.tg5.Sg(a, 1n+s, SS.ArgsDrop(np, pa)), Nat.is_le(ar, np), tann.leaf_le(np, pa, ar, 1n+s, hlen, h))

def tann.hhd(+ss: List<&2, STM.STM.Sc>, +a: Bk.Term, +aT: Bk.Term, n: Nat,
  +h: {Bool.pick(Bool, False{}, STM.stm.BindOk(Bk.Term.Ann{a, aT}, ss), STM.stm.HeadOk(Bk.Term.Ann{a, aT}, ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, n) == True{} : Bool}) ->
  {Bool.pick(Bool, False{}, STM.stm.BindOk(a, ss), STM.stm.HeadOk(a, ss)) || SG.tg5.Ef(a, n) == True{} : Bool}:
  match n:
    case 0n:
      K.bool.or_l(STM.stm.AllLive(ss), SG.tg5.Ef(a, 0n), tann.orf(STM.stm.AllLive(ss), h))
    case 1n+s:
      K.bool.or_l(STM.stm.AllLive(ss), SG.tg5.Ef(a, 1n+s), tann.orf(STM.stm.AllLive(ss), h))

def tann.ef_ff(-G: Type, +a: Bk.Term, +aT: Bk.Term, n: Nat, +h: {SG.tg5.Ef(Bk.Term.Ann{a, aT}, n) == True{} : Bool}) -> G:
  match n:
    case 0n:
      K.bool.ff(G, h)
    case 1n+s:
      K.bool.ff(G, h)

def tann.eroom(+L: List<&2, U32>, +a: Bk.Term, +aT: Bk.Term, bd: SS.Bound,
  h: SS.ERoom(L, Bk.Term.Ann{a, aT}, bd)) -> SS.ERoom(L, a, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      +sa = Pg.Term.size(a)
      +sA = Pg.Term.size(Bk.Term.Ann{a, aT})
      SE.se.nat_le_trans(Nat.add(n, Nat.mul(4n, sa)), Nat.add(n, Nat.mul(4n, sA)), cap,
        SE.se.nat_le_add_both(n, n, Nat.mul(4n, sa), Nat.mul(4n, sA), SE.se.nat_le_refl(n),
          tann.mul_le(4n, sa, sA, SE.se.nat_le_succ_r(sa, Nat.add(sa, Pg.Term.size(aT)), SE.se.nat_le_add_r(sa, Pg.Term.size(aT))))), h)

def tann.hpo(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +t: Bk.Term,
  np: STM.STM.NP<x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, t>) ->
  {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) == True{} : Bool}:
  match np:
    case STM.STM.NP{STM.STM.PP{STM.STM.EP{_, _, _, _, _, +hpo, _, _, _}, _, _, _, _, _, _}, _, _, _, _, _, _}:
      hpo

def tann.pre(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +mr: Nat, +next_p: Nat,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +bd: SS.Bound, +a: Bk.Term, +aT: Bk.Term,
  +h: {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Ann{a, aT}) == True{} : Bool}) ->
  {STM.stm.Pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, a) == True{} : Bool}:
  +g6 = K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Ann{a, aT}) && (SG.tg5.Sg(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)), h)
  +h7 = K.bool.and_r(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Ann{a, aT}) && (SG.tg5.Sg(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)), h)
  +g5 = K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Ann{a, aT}), (SG.tg5.Sg(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), g6)
  +h6 = K.bool.and_r(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Ann{a, aT}), (SG.tg5.Sg(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), g6)
  +g4 = K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Ann{a, aT}), g5)
  +h5 = K.bool.and_r(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))), STM.stm.NamesOk(Hp.Cx.ks(x), Bk.Term.Ann{a, aT}), g5)
  +g3 = K.bool.and_l(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))), g4)
  +h4 = K.bool.and_r(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), ((SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(Bk.Term.Ann{a, aT}, List.length(&2, STM.STM.Sc, ss))), g4)
  +hpo = tann.hpo(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Ann{a, aT}, STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Ann{a, aT}, h))
  +hlen = K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo)
  K.bool.and_i(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, a, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(a, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), a) && (SG.tg5.Sg(a, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)), STM.stm.ScRt(ss, st, SX.sx.Roots(st, os, p_args, rs_caller)),
    K.bool.and_i(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, a, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(a, List.length(&2, STM.STM.Sc, ss))) && STM.stm.NamesOk(Hp.Cx.ks(x), a), (SG.tg5.Sg(a, List.length(&2, STM.STM.Sc, ss), SS.ArgsDrop(next_p, p_args)) || Nat.is_le(Cg.Cg.ctx.arity(ctx), next_p)),
      K.bool.and_i(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)) && ((SS.LiveVarsOk(es, a, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(a, List.length(&2, STM.STM.Sc, ss))), STM.stm.NamesOk(Hp.Cx.ks(x), a),
        K.bool.and_i(SX.sx.Pre(x, meta, nregs, Lg.St.cells(st), ctx, nr, mr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd) && STM.stm.ScsOk(x, meta, Cg.Cg.ctx.arity(ctx), nr, st, L, ss) && Nat.is_le(next_p, Cg.Cg.ctx.arity(ctx)), ((SS.LiveVarsOk(es, a, 0n) && STM.stm.ScVals(Hp.Cx.ds(x), ss)) || SG.tg5.Ef(a, List.length(&2, STM.STM.Sc, ss))), g3, tann.p4(es, a, aT, STM.stm.ScVals(Hp.Cx.ds(x), ss), List.length(&2, STM.STM.Sc, ss), h4)),
        h5),
      tann.p6(a, aT, List.length(&2, STM.STM.Sc, ss), next_p, p_args, Cg.Cg.ctx.arity(ctx), hlen, h6)),
    h7)

# =============================================================================
# 3. The walk premise: W or Fwd of the Ann node gives Fwd of a
# =============================================================================

def tann.call_rch1(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +pa: List<&2, El.Arg>, +U: Bk.Term,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, pa), True{}) == True{} : Bool},
  r1: Maybe<Maybe<Bk.Term>>,
  +er: {El.Eval.walk(sbody, Nil{}, pa) == r1 : Maybe<Maybe<Bk.Term>>},
  h: STM.stm.Rch1(ds, r1, Some{Some{U}})) -> Pr.Steps(ds, SS.CallTerm(sk, pa), U):
  match r1:
    case Some{m}:
      match m:
        case Some{+u1}:
          PrI.e.steps.step_then(ds, SS.CallTerm(sk, pa), u1, U,
            STE.ste.call_step(ds, sk, n, T, sbody, o, pa, u1, hg, hv, er), PrI.e.steps.of_steps(ds, u1, U, h))
        case None{}:
          Empty.absurd(Pr.Steps(ds, SS.CallTerm(sk, pa), U), h)
    case None{}:
      Empty.absurd(Pr.Steps(ds, SS.CallTerm(sk, pa), U), h)

def tann.call_rch(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +pa: List<&2, El.Arg>, +U: Bk.Term,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, pa), True{}) == True{} : Bool},
  hw: STM.stm.Rch(ds, El.Eval.walk(sbody, Nil{}, pa), Some{Some{U}})) -> Pr.Steps(ds, SS.CallTerm(sk, pa), U):
  match hw:
    case Inl{e}:
      (0n, STE.ste.call_step(ds, sk, n, T, sbody, o, pa, U, hg, hv,
        Equal.sym(Maybe<Maybe<Bk.Term>>, Some{Some{U}}, El.Eval.walk(sbody, Nil{}, pa), e)))
    case Inr{r}:
      tann.call_rch1(ds, sk, n, T, sbody, o, pa, U, hg, hv, El.Eval.walk(sbody, Nil{}, pa), {==}, r)

def tann.ann_step(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +pa: List<&2, El.Arg>, +ys: List<&2, El.Arg>,
  +a: Bk.Term, +aT: Bk.Term, +E: List<&2, Bk.Term>,
  h: Pr.Steps(ds, SS.CallTerm(sk, pa), El.Term.spine(ys, Bk.Term.Ann{El.Term.subst(a, E, 0n), El.Term.subst(aT, E, 0n)}))) ->
  Pr.Steps(ds, SS.CallTerm(sk, pa), El.Term.spine(ys, El.Term.subst(a, E, 0n))):
  +U = El.Term.spine(ys, Bk.Term.Ann{El.Term.subst(a, E, 0n), El.Term.subst(aT, E, 0n)})
  +V = El.Term.spine(ys, El.Term.subst(a, E, 0n))
  +hstep = SE.se.step.spine_head(ys, ds, Bk.Term.Ann{El.Term.subst(a, E, 0n), El.Term.subst(aT, E, 0n)},
    El.Term.subst(a, E, 0n), {==})
  PrI.e.steps.trans0(ds, SS.CallTerm(sk, pa), U, V, h, PrI.e.steps0.step_then(ds, U, V, V, hstep, PrI.e.steps0.refl(ds, V)))

def tann.fwd(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +a: Bk.Term, +aT: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  wf: Or(STM.stm.W(ds, Bk.Term.Ann{a, aT}, es, ss, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Ann{a, aT}, es, ss, next_p, p_args, sk))) ->
  STM.stm.Fwd(ds, a, es, ss, next_p, p_args, sk):
  match wf:
    case Inl{w}:
      tann.ann_step(ds, sk, p_args, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args)), a, aT, SS.EnvItems.terms(es),
        tann.call_rch(ds, sk, n, T, sbody, o, p_args,
          El.Term.spine(List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args)), Bk.Term.Ann{El.Term.subst(a, SS.EnvItems.terms(es), 0n), El.Term.subst(aT, SS.EnvItems.terms(es), 0n)}), hg, hv, w))
    case Inr{f}:
      tann.ann_step(ds, sk, p_args, List.append(&2, El.Arg, STM.stm.args(ss), SS.ArgsDrop(next_p, p_args)), a, aT, SS.EnvItems.terms(es), f)

def tann.w2l(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +a: Bk.Term, +aT: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  wf: Or(STM.stm.W(ds, Bk.Term.Ann{a, aT}, es, ss, next_p, p_args, sbody), STM.stm.Fwd(ds, Bk.Term.Ann{a, aT}, es, ss, next_p, p_args, sk)),
  +lv: {SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n) && STM.stm.ScVals(ds, ss) == True{} : Bool}) ->
  STM.stm.W2(ds, a, es, ss, next_p, p_args, sbody, sk):
  +vs = STM.stm.ScVals(ds, ss)
  Inl{(Inr{tann.fwd(ds, sk, n, T, sbody, o, a, aT, es, ss, next_p, p_args, hg, hv, wf)},
    K.bool.and_i(SS.LiveVarsOk(es, a, 0n), vs,
      tann.lv(es, a, aT, 0n, K.bool.and_l(SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n), vs, lv)),
      K.bool.and_r(SS.LiveVarsOk(es, Bk.Term.Ann{a, aT}, 0n), vs, lv)))}

def tann.w2(+ds: List<&2, Bk.Def>, +sk: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +sbody: Bk.Term,
  +o: Bool, +a: Bk.Term, +aT: Bk.Term, +es: List<&2, SS.EnvItem>, +ss: List<&2, STM.STM.Sc>, +next_p: Nat,
  +p_args: List<&2, El.Arg>,
  +hg: {El.Book.get(ds, sk) == Some{Bk.Def{n, T, sbody, o}} : Maybe<Bk.Def>},
  +hv: {El.Eval.vals(ds, SS.CallTerm(sk, p_args), True{}) == True{} : Bool},
  hw: STM.stm.W2(ds, Bk.Term.Ann{a, aT}, es, ss, next_p, p_args, sbody, sk)) ->
  STM.stm.W2(ds, a, es, ss, next_p, p_args, sbody, sk):
  match hw:
    case Inl{p}:
      (wf, lv) = p
      tann.w2l(ds, sk, n, T, sbody, o, a, aT, es, ss, next_p, p_args, hg, hv, wf, lv)
    case Inr{p}:
      (stk, ef) = p
      tann.ef_ff(STM.stm.W2(ds, a, es, ss, next_p, p_args, sbody, sk), a, aT, List.length(&2, STM.STM.Sc, ss), ef)

# =============================================================================
# 4. The case
# =============================================================================

def tann.sok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +a: Bk.Term, +aT: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  h: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a, s, mr, ul, False{})
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Ann{a, aT}, s, mr, ul, False{}):
  match fx:
    case STM.STM.Fx{+n, +T, +o, +hdef, _, _, _}:
      +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
      +he => +hs => +ho => +hpre => +hhd => hw2 => her => tb => hfr => herm =>
        +hpo = tann.hpo(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Ann{a, aT}, STM.stm.np(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Ann{a, aT}, hpre))
        +hv = STE.ste.ct_vals(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), p_args, SE.se.ctx.qmask(ctx),
          K.bool.and_r(Nat.is_eq(List.length(&2, El.Arg, p_args), Cg.Cg.ctx.arity(ctx)), SS.ArgsMatchMask(Hp.Cx.ds(x), p_args, SE.se.ctx.qmask(ctx), 0n), hpo))
        h(st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, loop_in, he, hs, ho,
          tann.pre(x, meta, nregs, ctx, nr, mr, next_p, loop_in, st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, a, aT, hpre),
          tann.hhd(ss, a, aT, List.length(&2, STM.STM.Sc, ss), hhd),
          tann.w2(Hp.Cx.ds(x), SE.se.ctx.self_k(ctx), n, T, sbody, o, a, aT, es, ss, next_p, p_args, hdef, hv, hw2),
          her, tb, hfr, tann.eroom(L, a, aT, bd, herm))

def tann.mok(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +a: Bk.Term, +aT: Bk.Term, m: Maybe<&2, Cg.Cg.Out>,
  h: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, a, False{}, m)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Bk.Term.Ann{a, aT}, False{}, m):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tann.sok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, a, aT, s, mr, ul, h)

def tann.case.ann(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +a: Bk.Term,
  +aT: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}})):
  match ih:
    case STM.STM.IH{+g}:
      tann.mok(x, meta, extra, nregs, ctx, sbody, fx, env, scruts, owned, next_p, nr, a, aT,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{a})),
        g(env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{a}))
