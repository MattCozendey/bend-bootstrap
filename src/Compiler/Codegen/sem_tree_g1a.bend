# tree helper treeG1a: Cg.tree's bind cases (copies of stm.case.* statements)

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
import ./sem_tree_main.bend as STM


def tg1a.case.bind_cell(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{r}, body})):
  ?TODO

def tg1a.case.bind_nat_rem(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sub: U32,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.nat_rem{r, sub}, body})):
  ?TODO

def tg1a.case.bind_unit(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.unit{}, body})):
  ?TODO

def tg1a.case.bind_con_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_tail{rt}, body})):
  ?TODO

def tg1a.case.bind_word_val(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_val{r, sh}, body})):
  ?TODO

def tg1a.case.bind_word_tail(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +r: Nat,
  +sh: U32,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.word_tail{r, sh}, body})):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => tb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{},
      st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, eown, hpre, her)

def tg1a.case.bind_con_pair(
  +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +sbody: Bk.Term,
  +fx: STM.STM.Fx<x, meta, extra, ctx, sbody>, +f: Nat,
  +env: List<&2, Nat>, +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +q: Bk.Quan,
  +rh: Nat,
  +rt: Nat,
  +body: Bk.Term,
  +ih: STM.STM.IH<x, meta, extra, nregs, ctx, sbody, f>
) -> STM.stm.TaskOk(x, meta, extra, nregs, ctx, sbody, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body},
    Cg.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.con_pair{rh, rt}, body})):
  +st => +L => +es => +ss => +os => +p_args => +rs_caller => +sp => +fs => +bd => +loop_in =>
  +eenv => +escr => +eown => +hpre => +hhd => hw => tb => hfr => her =>
    STM.stm.node_bail(x, meta, extra, nregs, ctx, sbody, fx, nr, nr, next_p, owned, loop_in, False{},
      st, L, es, ss, os, p_args, rs_caller, sp, fs, bd, Bk.Term.Lam{q, body}, eown, hpre, her)

# Lemmas
# ------

def tg1a.lvo_lam(es: List<&2, SS.EnvItem>, +q: Bk.Quan, +b: Bk.Term, +d: Nat) ->
  {SS.LiveVarsOk(es, Bk.Term.Lam{q, b}, d) == SS.LiveVarsOk(es, b, 1n+d) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{SS.EnvItem{_, live, _}, +rest}:
      Equal.cong(Bool, Bool, z => (live || Bool.not(Cg.Cg.free_in(b, 1n+d))) && z,
        SS.LiveVarsOk(rest, Bk.Term.Lam{q, b}, 1n+d), SS.LiveVarsOk(rest, b, 2n+d), tg1a.lvo_lam(rest, q, b, 1n+d))

def tg1a.mul_le(+n: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(n, a), Nat.mul(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      SE.se.nat_le_add_both(a, b, Nat.mul(p, a), Nat.mul(p, b), h, tg1a.mul_le(p, a, b, h))

# ERoom for a smaller term
def tg1a.eroom_le(+L: List<&2, U32>, +t: Bk.Term, +b: Bk.Term, bd: SS.Bound,
  +hs: {Nat.is_le(Pg.Term.size(b), Pg.Term.size(t)) == True{} : Bool},
  h: SS.ERoom(L, t, bd)) -> SS.ERoom(L, b, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      +n = List.length(&2, U32, L)
      SE.se.nat_le_trans(Nat.add(n, Nat.mul(4n, Pg.Term.size(b))), Nat.add(n, Nat.mul(4n, Pg.Term.size(t))), cap,
        SE.se.nat_le_add_both(n, n, Nat.mul(4n, Pg.Term.size(b)), Nat.mul(4n, Pg.Term.size(t)), SE.se.nat_le_refl(n),
          tg1a.mul_le(4n, Pg.Term.size(b), Pg.Term.size(t), hs)), h)

def tg1a.eroom_lam(+L: List<&2, U32>, +q: Bk.Quan, +b: Bk.Term, bd: SS.Bound,
  h: SS.ERoom(L, Bk.Term.Lam{q, b}, bd)) -> SS.ERoom(L, b, bd):
  tg1a.eroom_le(L, Bk.Term.Lam{q, b}, b, bd,
    SE.se.nat_le_succ_r(Pg.Term.size(b), Pg.Term.size(b), SE.se.nat_le_refl(Pg.Term.size(b))), h)

def tg1a.hd(xs: List<&2, Cg.Cg.Scrut>) -> Cg.Cg.Scrut:
  match xs:
    case Nil{}:
      Cg.Cg.Scrut.unit{}
    case Con{h, _}:
      h

def tg1a.tl(xs: List<&2, Cg.Cg.Scrut>) -> List<&2, Cg.Cg.Scrut>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def tg1a.is_nil(xs: List<&2, Cg.Cg.Scrut>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the scrutinee items of a node whose scrutinees are Con{s, scruts}
def tg1a.Sh(+ss: List<&2, STM.STM.Sc>, +s: Cg.Cg.Scrut, +scruts: List<&2, Cg.Cg.Scrut>) -> Type:
  &q2:Bk.Quan -> &v:Bk.Term -> &ss2:List<&2, STM.STM.Sc> ->
    {ss == Con{STM.STM.Sc{s, q2, v}, ss2} : List<&2, STM.STM.Sc>} & {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>}

def tg1a.sh(ss: List<&2, STM.STM.Sc>, +s: Cg.Cg.Scrut, +scruts: List<&2, Cg.Cg.Scrut>,
  +e: {STM.stm.scs(ss) == Con{s, scruts} : List<&2, Cg.Cg.Scrut>}) -> tg1a.Sh(ss, s, scruts):
  match ss:
    case Nil{}:
      K.bool.tf(tg1a.Sh(Nil{}, s, scruts),
        Equal.cong(List<&2, Cg.Cg.Scrut>, Bool, z => tg1a.is_nil(z), Nil{}, Con{s, scruts}, e))
    case Con{STM.STM.Sc{+s1, +q2, +v}, +ss2}:
      +e1 : {s1 == s : Cg.Cg.Scrut} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, Cg.Cg.Scrut, z => tg1a.hd(z), Con{s1, STM.stm.scs(ss2)}, Con{s, scruts}, e)
      +e2 : {STM.stm.scs(ss2) == scruts : List<&2, Cg.Cg.Scrut>} =
        Equal.cong(List<&2, Cg.Cg.Scrut>, List<&2, Cg.Cg.Scrut>, z => tg1a.tl(z), Con{s1, STM.stm.scs(ss2)}, Con{s, scruts}, e)
      +e3 = Equal.cong(Cg.Cg.Scrut, List<&2, STM.STM.Sc>, z => Con{STM.STM.Sc{z, q2, v}, ss2}, s1, s, e1)
      (q2, (v, (ss2, (e3, e2))))

def tg1a.bogus(+a: Nat) -> {a == 1n+a : Nat}:
  {==}
