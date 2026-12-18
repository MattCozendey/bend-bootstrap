# Cg.tree, assembled: the fuel induction of sem_tree_main's stm.go, with each case
# taken from the helper file that proves it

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
import ./sem_expr_main2.bend as SX2
import ./sem_prims.bend as SP
import ./sem_tree_bail.bend as STB
import ./sem_tree_makeapp.bend as SMA
import ./sem_tree_main.bend as STM
import ./sem_tree_g1a.bend as G1A
import ./sem_tree_g1b.bend as G1B
import ./sem_tree_g2.bend as G2
import ./sem_tree_g3.bend as G3
import ./sem_tree_g3n.bend as G3N
import ./sem_tree_g3m.bend as G3M
import ./sem_tree_g3p.bend as G3P
import ./sem_tree_g4.bend as G4
import ./sem_tree_g5.bend as G5
import ./sem_tree_ann.bend as TANN
import ./sem_tree_g2m.bend as G2M
import ./sem_tree_let.bend as TL

def tgo.plain.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  m: Maybe<&2, Cg.Cg.Out>,
  hih: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
    owned, next_p, 2n+nr, body, False{}, m)
,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.bind_out(m, ob => Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      G3P.tg3p.plain.sem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, sb, mrb, dpb, cfb, ueb, ulb, hntb, hih, kb)

def tgo.plain(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
,
  kb: STM.STM.Kit<x, meta, extra, ctx>) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
      owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})), ob => Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))):
  match ih:
    case STM.STM.IH{fn}:
      tgo.plain.go(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
        owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})),
        fn(env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body}), kb)

def tgo.other(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih3: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> G3.tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, body, None{}):
  match body:
    case Bk.Term.Mat{+mk, +mh, +mm}:
      G3M.tg3m.mat(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, mk, mh, mm, ih, ih2, ih3, kb)
    case Bk.Term.Var{+z}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Var{z}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Ref{+z}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Ref{z}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Ann{+za, +zb}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Ann{za, zb}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Let{+za, +zb, +zc}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Let{za, zb, zc}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Typ{+za}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Typ{za}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Min{+za, +zb}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Min{za, zb}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.All{+za, +zb, +zc}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.All{za, zb, zc}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Lam{+za, +zb}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Lam{za, zb}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.App{+za, +zb, +zc}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.App{za, zb, zc}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Sig{+za, +zb, +zc}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Sig{za, zb, zc}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Tup{+za, +zb, +zc}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Tup{za, zb, zc}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Prj{+za}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Prj{za}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Enu{+za}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Enu{za}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Lab{+za}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Lab{za}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Efq{}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Efq{}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Eql{+za, +zb, +zc}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Eql{za, zb, zc}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Rfl{}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Rfl{}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case Bk.Term.Rwt{+za, +zb, +zc}:
      tgo.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Rwt{za, zb, zc}, ih, STM.stm.kl.kit(x, meta, extra, ctx, kb))

def tgo.split(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih3: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  m: Maybe<&2, Cg.Cg.NatMatch>,
  +hm: {Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}) == m : Maybe<&2, Cg.Cg.NatMatch>}
,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> G3.tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, body, m):
  match m:
    case Some{+nm}:
      G3N.tg3n.nat(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, ih, ih2, nm, hm, STM.stm.kl.kit(x, meta, extra, ctx, kb))
    case None{}:
      tgo.other(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, ih, ih2, ih3, kb)

# the case (same statement as STM.stm.case.prj_cell)
def tgo.case.prj_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih2: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>, ih3: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
,
  kb: STM.stm.KL(x, meta, extra, ctx)) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body})):
  tgo.split(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, ih, ih2, ih3, Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}), {==}, kb)

# the KL of a node and the supplies of its n+1 children, from the node's supply
def tgo.sp(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +f: Nat, +n: Nat,
  ks: STM.stm.Ks(x, meta, extra, ctx, 1n+f)) ->
  STM.stm.KL(x, meta, extra, ctx) & ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n+n):
  ST.st.pair_elim(ST.st.Copies(STM.stm.KL(x, meta, extra, ctx), 1n+n), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n+n),
    STM.stm.KL(x, meta, extra, ctx) & ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n+n),
    ks(1n+n), a => b =>
    (STM.stm.fst(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.KL(x, meta, extra, ctx), n), a), b))

def tgo.go(
  +fuel: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +task: Cg.Cg.TTask,
  ks: STM.stm.Ks(x, meta, extra, ctx, fuel)
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, task,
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
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 2n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}})), tgo.sp(x, meta, extra, ctx, f, 1n, ks), kl => c1 =>
        ST.st.pair_elim(STM.stm.Ks(x, meta, extra, ctx, f), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{Con{arm, rest}})), c1, k1 => c2 =>
          G2.tg2.case.nat_arms_cons(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, arm, rest, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, k1)}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c2))})))
    case 1n+f Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Nil{}, +miss}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Nil{}, miss})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G2.tg2.case.mat_chain_nil(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rlab, rpay, rlid, sm, miss, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Con{Cg.Cg.MatArm{+aid, +body}, +rest}, +miss}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 2n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss})), tgo.sp(x, meta, extra, ctx, f, 1n, ks), kl => c1 =>
        ST.st.pair_elim(STM.stm.Ks(x, meta, extra, ctx, f), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, Con{Cg.Cg.MatArm{aid, body}, rest}, miss})), c1, k1 => c2 =>
          G2.tg2.case.mat_chain_cons(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rlab, rpay, rlid, sm, aid, body, rest, miss, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, k1)}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c2))}, kl)))
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.cell{+r}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1A.tg1a.case.bind_cell(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 2n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body})), tgo.sp(x, meta, extra, ctx, f, 1n, ks), kl => c1 =>
        ST.st.pair_elim(STM.stm.Ks(x, meta, extra, ctx, f), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body})), c1, k1 => c2 =>
          G1A.tg1a.case.bind_nat_rem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sub, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, k1)}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c2))}, STM.stm.kl.kit(x, meta, extra, ctx, kl))))
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.unit{}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1A.tg1a.case.bind_unit(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.con_tail{+rt}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1A.tg1a.case.bind_con_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, rt, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.word_val{+r, +sh}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1A.tg1a.case.bind_word_val(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sh, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.word_tail{+r, +sh}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1A.tg1a.case.bind_word_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, r, sh, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1A.tg1a.case.bind_con_pair(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, rh, rt, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{rh, rt}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.prj_con_pair(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rh, rt, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{+rt}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{rt}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.prj_con_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, rt, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{+r, +sh}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{r, sh}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.prj_word_tail(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sh, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{+r}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 3n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body})), tgo.sp(x, meta, extra, ctx, f, 2n, ks), kl => c1 =>
        ST.st.pair_elim(STM.stm.Ks(x, meta, extra, ctx, f), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 2n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body})), c1, k1 => c2 =>
          ST.st.pair_elim(STM.stm.Ks(x, meta, extra, ctx, f), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body})), c2, k2 => c3 =>
            tgo.case.prj_cell(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, k1)}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, k2)}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c3))}, kl))))
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{r, sub}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.prj_nat_rem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sub, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.prj_unit(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{+r, +sh}, +body}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{r, sh}, body})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.prj_word_val(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, sh, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Lam{+q, +body}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lam{q, body}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.lam(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Prj{+body}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Prj{body}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.prj(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Mat{+mk, +h, +m}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 2n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})), tgo.sp(x, meta, extra, ctx, f, 1n, ks), kl => c1 =>
        ST.st.pair_elim(STM.stm.Ks(x, meta, extra, ctx, f), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}})), c1, k1 => c2 =>
          G2M.tg2.case.mat(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, mk, h, m, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, k1)}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c2))}, kl)))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Efq{}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Efq{}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G1B.tg1b.case.efq(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, STM.stm.kl.kit(x, meta, extra, ctx, kl)))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Ann{+a, +aT}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ann{a, aT}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TANN.tann.case.ann(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, a, aT, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Let{+q, +v, +body}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Let{q, v, body}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tlet.case.let(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, q, v, body, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Var{+vi}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Var{vi}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.app_var(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, vi, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ref{+zk}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Ref{zk}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Ref{zk}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{zk}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ann{+za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Ann{za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Ann{za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Let{+zq, +za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Let{zq, za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Let{zq, za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Typ{+za}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Typ{za}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Typ{za}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{za}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Min{+za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Min{za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Min{za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.All{+zq, +za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.All{zq, za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.All{zq, za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lam{+zq, +za}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Lam{zq, za}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Lam{zq, za}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{zq, za}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.App{+zq, +za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.App{zq, za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.App{zq, za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Sig{+zq, +za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Sig{zq, za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Sig{zq, za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Tup{+zq, +za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Tup{zq, za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Tup{zq, za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Prj{+za}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Prj{za}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Prj{za}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{za}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Enu{+zks}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Enu{zks}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Enu{zks}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{zks}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lab{+zk}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Lab{zk}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Lab{zk}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{zk}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Mat{+zk, +za, +zb}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Mat{zk, za, zb}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Mat{zk, za, zb}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{zk, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Efq{}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Efq{}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Efq{}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Eql{+za, +zb, +zc}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Eql{za, zb, zc}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Eql{za, zb, zc}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{za, zb, zc}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rfl{}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Rfl{}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Rfl{}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rwt{+za, +zb, +zc}}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Rwt{za, zb, zc}}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.App{aq, fn, Bk.Term.Rwt{za, zb, zc}}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        TL.tapp.case.app(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{za, zb, zc}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Var{+zi}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Var{zi}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Var{zi}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Var{zi}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Ref{+zk}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ref{zk}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Ref{zk}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Ref{zk}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Typ{+za}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Typ{za}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Typ{za}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Typ{za}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Min{+za, +zb}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Min{za, zb}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Min{za, zb}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Min{za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.All{+zq, +za, +zb}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.All{zq, za, zb}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.All{zq, za, zb}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.All{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Sig{+zq, +za, +zb}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Sig{zq, za, zb}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Sig{zq, za, zb}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Sig{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Tup{+zq, +za, +zb}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Tup{zq, za, zb}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Tup{zq, za, zb}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Tup{zq, za, zb}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Enu{+zks}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Enu{zks}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Enu{zks}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Enu{zks}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Lab{+zk}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lab{zk}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Lab{zk}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Lab{zk}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Eql{+za, +zb, +zc}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Eql{za, zb, zc}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Eql{za, zb, zc}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Eql{za, zb, zc}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Rfl{}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Rfl{}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Rfl{}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Rfl{}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))
    case 1n+f Cg.Cg.TTask.tree{Bk.Term.Rwt{+za, +zb, +zc}}:
      ST.st.pair_elim(STM.stm.KL(x, meta, extra, ctx), ST.st.Copies(STM.stm.Ks(x, meta, extra, ctx, f), 1n), STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Rwt{za, zb, zc}}, Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{Bk.Term.Rwt{za, zb, zc}})), tgo.sp(x, meta, extra, ctx, f, 0n, ks), kl => c1 =>
        G4.tg4.case.leaf(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, Bk.Term.Rwt{za, zb, zc}, {==}, STM.STM.IH{e2 => s2 => o2 => n2 => r2 => t2 => tgo.go(f, x, meta, extra, nregs, ctx, sbody, fx, e2, s2, o2, n2, r2, t2, ST.st.copies_one(STM.stm.Ks(x, meta, extra, ctx, f), c1))}, kl))

# the root
def tgo.top(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>,
  +body: Cr.Cir.Stmt, +mr: Nat, +dp: U32, +cf: Bool, +ue: Bool, +ul: Bool, +hnt: Bool,
  +htree: {Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Cg.Cg.TTask.tree{sbody})) ==
    Some{Cg.Cg.Out{body, mr, dp, cf, ue, ul, hnt}} : Maybe<&2, Cg.Cg.Out>},
  +hul: {Bool.not(ul) || SS.LoopRefOk(True{}, ctx) == True{} : Bool},
  +hsig: {Cg.Cg.sig.go(sbody, 0n, 0n, 0) == Cg.Cg.SigRes.ok{Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx)} : Cg.Cg.SigRes},
  ks: STM.stm.Ks(x, meta, extra, ctx, 128n)
) -> G5.tg5.BodyOk2(x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), SE.se.ctx.self_k(ctx),
      Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), ul, body):
  G5.tg5.top(x, meta, extra, ctx, sbody, fx, body, mr, dp, cf, ue, ul, hnt, htree, hul, hsig,
    tgo.go(128n, x, meta, extra, Cg.Cg.nat_max(mr, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx))), ctx, sbody, fx,
      Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), Cg.Cg.TTask.tree{sbody}, ks))
