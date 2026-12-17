# compiler: Cg.tree case tree{Mat} at the top of a node (helper file of agent treeG2)
# ==================================================================================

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
import ./sem_tree_g5s.bend as SG
import ./sem_tree_main.bend as STM
import ./sem_tree_g2.bend as G2
import ./sem_tree_g3m.bend as G3M
import ./sem_expr_ops3.bend as O3
import ./sem_prims.bend as SP
import ../Machine/heap/view.bend as HpV
import ../Cir/simulation_numbers.bend as Z

# =============================================================================
# 1. Bail
# =============================================================================

def tg2m.bail(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +t: Bk.Term) ->
  STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, t, Cg.Cg.bail(ctx, owned), nr, False{}, False{}):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +e1 => +e2 => +e3 => +hp => +hhd => hw => hrt => htb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{}, st, L, es, ss, os, p_args,
      rs_caller, sp, fs, bd, t, e3, hp, her)

# =============================================================================
# 2. Unit scrutinee
# =============================================================================

def tg2m.unit_h(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == True{} : Bool},
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, s, mr, ul, False{})
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, s, mr, ul, False{}):
  ?TODO

def tg2m.unit_m(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +s: Cr.Cir.Stmt, +mr: Nat, +ul: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == False{} : Bool},
  hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, s, mr, ul, False{})
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, s, mr, ul, False{}):
  ?TODO

def tg2m.unit_hm(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, mh: Maybe<&2, Cg.Cg.Out>,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == True{} : Bool},
  hh: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, False{}, mh)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{}, mh):
  match mh:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg2m.unit_h(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hh)

def tg2m.unit_mm(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, mm: Maybe<&2, Cg.Cg.Out>,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == False{} : Bool},
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, False{}, mm)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{}, mm):
  match mm:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+s, +mr, _, _, _, +ul, _}}:
      tg2m.unit_m(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, s, mr, ul, hb, hm)

def tg2m.unit_b(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, b: Bool,
  +hb: {U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()) == b : Bool},
  mh: Maybe<&2, Cg.Cg.Out>, mm: Maybe<&2, Cg.Cg.Out>,
  hh: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, False{}, mh),
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, m, False{}, mm)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{}, Cg.Cg.tbr.bool(b, _ => mh, _ => mm)):
  match b:
    case True{}:
      tg2m.unit_hm(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, mh, hb, hh)
    case False{}:
      tg2m.unit_mm(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, mm, hb, hm)

# =============================================================================
# 3. Cell scrutinee
# =============================================================================

def tg2m.cell_s(+ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +mid: U32, +sh: Cr.Cir.Stmt, +sm: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.lab())),
    Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(mid)), sh, sm),
    Cg.Cg.bail(ctx, owned))

def tg2m.cell_sok(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +r: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +sh: Cr.Cir.Stmt, +mrh: Nat, +ulh: Bool, +sm: Cr.Cir.Stmt, +mrm: Nat, +ulm: Bool,
  hh: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, sh, mrh, ulh, False{}),
  hm: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, sm, mrm, ulm, False{})
) -> STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, tg2m.cell_s(ctx, owned, r, Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), sh, sm),
    Cg.Cg.nat_max(mrh, mrm), ulh || ulm, False{}):
  ?TODO

def tg2m.cell(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +env: List<&2, Nat>, +rest: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +r: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  mh: Maybe<&2, Cg.Cg.Out>, mm: Maybe<&2, Cg.Cg.Out>,
  hh: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, h, False{}, mh),
  hm: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, m, False{}, mm)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Bk.Term.Mat{mk, h, m}, False{},
    Cg.Cg.bind_out(mh, oh => Cg.Cg.bind_out(mm, om => Cg.Cg.out.mat_cell(ctx, owned, r, Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), oh, om)))):
  match mh mm:
    case Some{Cg.Cg.Out{+sh, +mrh, _, _, _, +ulh, _}} Some{Cg.Cg.Out{+sm, +mrm, _, _, _, +ulm, _}}:
      tg2m.cell_sok(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, r, mk, h, m, sh, mrh, ulh, sm, mrm, ulm, hh, hm)
    case None{} _:
      Unit{}
    case Some{Cg.Cg.Out{_, _, _, _, _, _, _}} None{}:
      Unit{}

# =============================================================================
# 4. The case
# =============================================================================

def tg2m.sc(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})):
  match scruts:
    case Nil{}:
      Unit{}
    case Con{Cg.Cg.Scrut.unit{}, +rest}:
      tg2m.unit_b(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, mk, h, m, U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk), Mc.N.unit()), {==},
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})), Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h}), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m}))
    case Con{Cg.Cg.Scrut.cell{+r}, +rest}:
      tg2m.cell(x, meta, extra, nregs, ctx, sbody, env, rest, owned, next_p, nr, fx, r, mk, h, m, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})), Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h}), G2.tg2.ihf(x, meta, extra, nregs, ctx, sbody, f, ih, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m}))
    case Con{Cg.Cg.Scrut.nat_rem{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.nat_rem{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m})
    case Con{Cg.Cg.Scrut.con_tail{+a}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_tail{a}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m})
    case Con{Cg.Cg.Scrut.con_pair{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.con_pair{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m})
    case Con{Cg.Cg.Scrut.word_tail{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_tail{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m})
    case Con{Cg.Cg.Scrut.word_val{+a, +b}, +rest}:
      tg2m.bail(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.word_val{a, b}, rest}, owned, next_p, nr, fx, Bk.Term.Mat{mk, h, m})

def tg2.case.mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +mk: List<&2, Word(8n)>,
  +h: Bk.Term,
  +m: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})):
  tg2m.sc(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, mk, h, m, ih)
