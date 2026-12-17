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

def tg3.nat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  +nm: Cg.Cg.NatMatch,
  +hm: {Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}) == Some{nm} : Maybe<&2, Cg.Cg.NatMatch>}
) -> tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, body, Some{nm}):
  ?TODO

def tg3.mat(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +mk: List<&2, Word(8n)>, +mh: Bk.Term, +mm: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, Bk.Term.Mat{mk, mh, mm}, None{}):
  ?TODO

# the plain projection, once the child's Out is known
def tg3.plain.sem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +sb: Cr.Cir.Stmt, +mrb: Nat, +dpb: U32, +cfb: Bool, +ueb: Bool, +ulb: Bool, +hntb: Bool,
  hih: STM.stm.SOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
    owned, next_p, 2n+nr, body, sb, mrb, ulb, False{})
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, Cg.Cg.Out{sb, mrb, dpb, cfb, ueb, ulb, hntb})):
  ?TODO

def tg3.plain.go(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  m: Maybe<&2, Cg.Cg.Out>,
  hih: STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
    owned, next_p, 2n+nr, body, False{}, m)
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.bind_out(m, ob => Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))):
  match m:
    case None{}:
      Unit{}
    case Some{Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}}:
      tg3.plain.sem(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, sb, mrb, dpb, cfb, ueb, ulb, hntb, hih)

def tg3.plain(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.MOk(x, meta, extra, nregs, ctx, sbody, env, Con{Cg.Cg.Scrut.cell{r}, scruts}, owned, next_p, nr, Bk.Term.Prj{body}, False{},
    Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
      owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})), ob => Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))):
  match ih:
    case STM.STM.IH{fn}:
      tg3.plain.go(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
        owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})),
        fn(env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body}))

def tg3.other(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, body, None{}):
  match body:
    case Bk.Term.Mat{+mk, +mh, +mm}:
      tg3.mat(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, mk, mh, mm, ih)
    case Bk.Term.Var{+z}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Var{z}, ih)
    case Bk.Term.Ref{+z}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Ref{z}, ih)
    case Bk.Term.Ann{+za, +zb}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Ann{za, zb}, ih)
    case Bk.Term.Let{+za, +zb, +zc}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Let{za, zb, zc}, ih)
    case Bk.Term.Typ{+za}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Typ{za}, ih)
    case Bk.Term.Min{+za, +zb}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Min{za, zb}, ih)
    case Bk.Term.All{+za, +zb, +zc}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.All{za, zb, zc}, ih)
    case Bk.Term.Lam{+za, +zb}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Lam{za, zb}, ih)
    case Bk.Term.App{+za, +zb, +zc}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.App{za, zb, zc}, ih)
    case Bk.Term.Sig{+za, +zb, +zc}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Sig{za, zb, zc}, ih)
    case Bk.Term.Tup{+za, +zb, +zc}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Tup{za, zb, zc}, ih)
    case Bk.Term.Prj{+za}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Prj{za}, ih)
    case Bk.Term.Enu{+za}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Enu{za}, ih)
    case Bk.Term.Lab{+za}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Lab{za}, ih)
    case Bk.Term.Efq{}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Efq{}, ih)
    case Bk.Term.Eql{+za, +zb, +zc}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Eql{za, zb, zc}, ih)
    case Bk.Term.Rfl{}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Rfl{}, ih)
    case Bk.Term.Rwt{+za, +zb, +zc}:
      tg3.plain(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, Bk.Term.Rwt{za, zb, zc}, ih)

def tg3.split(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>,
  m: Maybe<&2, Cg.Cg.NatMatch>,
  +hm: {Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}) == m : Maybe<&2, Cg.Cg.NatMatch>}
) -> tg3.G(x, meta, extra, nregs, ctx, sbody, f, env, scruts, owned, next_p, nr, r, body, m):
  match m:
    case Some{+nm}:
      tg3.nat(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, ih, nm, hm)
    case None{}:
      tg3.other(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, ih)

# the case (same statement as STM.stm.case.prj_cell)
def tg3.case.prj_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{r}, body})):
  tg3.split(x, meta, extra, nregs, ctx, sbody, fx, f, env, scruts, owned, next_p, nr, r, body, ih, Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}), {==})
