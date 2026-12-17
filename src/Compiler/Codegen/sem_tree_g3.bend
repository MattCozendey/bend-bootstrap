# compiler: the tree theorem, case prj_cell (nat switch, Mat chains, plain projection)
# =================================================================================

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

# the prj_cell result, for a given peel_nat result m
def tg3.G(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  m: Maybe<&2, Cg.Cg.NatMatch>
) -> Type:
  STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.tres.out(
      Cg.Cg.TRes.one{Cg.Cg.tbr.nat(m,
        nm => Cg.Cg.tbr.nat_match(nm, arms => rest => +cnt =>
          Cg.Cg.bind_arms(Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{arms})), ao =>
            Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)},
              owned, next_p, nr, Cg.Cg.TTask.tree{rest})), or =>
              Cg.Cg.out.nat_sw(ctx, owned, r, ao, or)))),
        _ => Cg.Cg.tbr.is_mat(body,
          _ => Cg.Cg.tbr.mats(Cg.Cg.collect_mats(body, Cg.Cg.ctx.ids(ctx)), +arms => +miss =>
            +rlab = nr
            +rpay : Nat = 1n+nr
            +rlid : Nat = 2n+nr
            Cg.Cg.tbr.con_word(Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()),
              bcon =>
                +rh = nr
                +rt : Nat = 1n+nr
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                  Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, 1, arms, miss})), otup =>
                  +ot = Cg.Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)
                  Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{rh, rt}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                    oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, rh, rt, nr, oc), ot))),
              bnil => bcon2 =>
                +rbit = nr
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                  Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, 2, arms, miss})), otup =>
                  +ot = Cg.Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)
                  Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
                    Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rbit}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                      owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                      Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, rbit, nr, on, oc), ow =>
                        Cg.Cg.out.if_tag(r, Mc.T.word(), ow, ot))))),
              _ =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                  Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, 0, arms, miss})), otup =>
                  Some{Cg.Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)}))),
          _ =>
            +ra = nr
            +rb : Nat = 1n+nr
            Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{ra}, Con{Cg.Cg.Scrut.cell{rb}, scruts}},
              owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})), ob =>
              Cg.Cg.out.plain_prj(ctx, owned, r, ra, rb, nr, ob))))}))
