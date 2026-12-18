# compiler: register bound of Cg.expr (the max register is at least the first free one)
# ==================================================================================
#
# sxm.main: when Cg.expr(fuel, ctx, env, owned, nr, task) gives an Out, its max_reg is at
# least nr; when it gives an ArgsOut, nr <= next_reg <= max_reg. By induction on fuel.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ./impl.bend as Cg

# Statements
# ----------

def sxm.MrE(+nr: Nat, m: Maybe<&2, Cg.Cg.Out>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.Out{_, +mr, _, _, _, _, _}}:
      {Nat.is_le(nr, mr) == True{} : Bool}

def sxm.MrA(+nr: Nat, m: Maybe<&2, Cg.Cg.ArgsOut>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{Cg.Cg.ArgsOut{_, _, +nr2, +mr, _, _, _}}:
      {Nat.is_le(nr, nr2) && Nat.is_le(nr2, mr) == True{} : Bool}

def sxm.MrR(+nr: Nat, task: Cg.Cg.ETask, r: Cg.Cg.ERes) -> Type:
  match task:
    case Cg.Cg.ETask.expr{_, _, _}:
      sxm.MrE(nr, Cg.Cg.eres.out(r))
    case Cg.Cg.ETask.args{_}:
      sxm.MrA(nr, Cg.Cg.eres.args(r))

# Bool and Nat facts
# ------------------

def sxm.bool.T(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def sxm.ff(-G: Type, +e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%e : sxm.bool.T(_); Unit{}))

def sxm.case(+b: Bool, -G: Type, t: @+h: {b == True{} : Bool} -> G, f: @+h: {b == False{} : Bool} -> G) -> G:
  match b:
    case True{}:
      t({==})
    case False{}:
      f({==})

def sxm.and_i(a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {a && b == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      sxm.ff({False{} && b == True{} : Bool}, ha)

def sxm.and_l(a: Bool, -b: Bool, +h: {a && b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      sxm.ff({False{} == True{} : Bool}, h)

def sxm.and_r(a: Bool, -b: Bool, +h: {a && b == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      sxm.ff({b == True{} : Bool}, h)

def sxm.le_zero(a: Nat) -> {Nat.is_le(0n, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sxm.le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sxm.le_refl(p)

def sxm.le_trans(a: Nat, +b: Nat, +c: Nat,
  +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      sxm.le_zero(c)
    case 1n+ap 0n _:
      sxm.ff({Nat.is_le(1n+ap, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n:
      sxm.ff({False{} == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp:
      sxm.le_trans(ap, bp, cp, h1, h2)

def sxm.le_succ(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sxm.le_succ(p)

def sxm.le_up(+nr: Nat, +m: Nat, +h: {Nat.is_le(1n+nr, m) == True{} : Bool}) -> {Nat.is_le(nr, m) == True{} : Bool}:
  sxm.le_trans(nr, 1n+nr, m, sxm.le_succ(nr), h)

def sxm.le_up2(+nr: Nat, +m: Nat, +h: {Nat.is_le(2n+nr, m) == True{} : Bool}) -> {Nat.is_le(nr, m) == True{} : Bool}:
  sxm.le_up(nr, m, sxm.le_up(1n+nr, m, h))

def sxm.ge_f(a: Nat, b: Nat, +h: {Nat.is_ge(a, b) == False{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _:
      sxm.le_zero(b)
    case 1n+ap 0n:
      sxm.ff({Nat.is_le(1n+ap, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+ap 1n+bp:
      sxm.ge_f(ap, bp, h)

def sxm.ge_t(a: Nat, b: Nat, +h: {Nat.is_ge(a, b) == True{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case _ 0n:
      sxm.le_zero(a)
    case 0n 1n+bp:
      sxm.ff({Nat.is_le(1n+bp, 0n) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      sxm.ge_t(ap, bp, h)

def sxm.max_l(+nr: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(nr, a) == True{} : Bool}) ->
  {Nat.is_le(nr, Cg.Cg.nat_max(a, b)) == True{} : Bool}:
  sxm.case(Nat.is_ge(a, b), {Nat.is_le(nr, Cg.Cg.nat_max(a, b)) == True{} : Bool},
    +ht =>
      (%Equal.sym(Bool, Nat.is_ge(a, b), True{}, ht) : {Nat.is_le(nr, Bool.pick(Nat, _, a, b)) == True{} : Bool}; h),
    +hf =>
      (%Equal.sym(Bool, Nat.is_ge(a, b), False{}, hf) : {Nat.is_le(nr, Bool.pick(Nat, _, a, b)) == True{} : Bool};
        sxm.le_trans(nr, a, b, h, sxm.ge_f(a, b, hf))))

def sxm.max_r(+nr: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(nr, b) == True{} : Bool}) ->
  {Nat.is_le(nr, Cg.Cg.nat_max(a, b)) == True{} : Bool}:
  sxm.case(Nat.is_ge(a, b), {Nat.is_le(nr, Cg.Cg.nat_max(a, b)) == True{} : Bool},
    +ht =>
      (%Equal.sym(Bool, Nat.is_ge(a, b), True{}, ht) : {Nat.is_le(nr, Bool.pick(Nat, _, a, b)) == True{} : Bool};
        sxm.le_trans(nr, b, a, h, sxm.ge_t(a, b, ht))),
    +hf =>
      (%Equal.sym(Bool, Nat.is_ge(a, b), False{}, hf) : {Nat.is_le(nr, Bool.pick(Nat, _, a, b)) == True{} : Bool}; h))

def sxm.mx(+nr: Nat, +dst: Nat) -> {Nat.is_le(nr, Cg.Cg.nat_max(nr, 1n+dst)) == True{} : Bool}:
  sxm.max_l(nr, nr, 1n+dst, sxm.le_refl(nr))

# Combinators of Cg.expr
# ----------------------

def sxm.fin(+nr: Nat, tail: Bool, +k: Nat, owned: List<&2, Nat>, +dst: Nat, s: Cr.Cir.Stmt, +mr: Nat,
  dp: U32, cf: Bool, ue: Bool, ul: Bool, hn: Bool, +h: {Nat.is_le(nr, mr) == True{} : Bool}) ->
  sxm.MrE(nr, Cg.Cg.finish_val(tail, k, owned, dst, Cg.Cg.Out{s, mr, dp, cf, ue, ul, hn})):
  match tail:
    case True{}:
      h
    case False{}:
      h

def sxm.mif(+nr: Nat, b: Bool, t: Unit -> Maybe<&2, Cg.Cg.Out>, ht: sxm.MrE(nr, t(Unit{}))) ->
  sxm.MrE(nr, Mc.Img.maybe_if(Cg.Cg.Out, b, t, _ => None{})):
  match b:
    case True{}:
      ht
    case False{}:
      Unit{}

def sxm.mb(-A: Data, +nr: Nat, m: Maybe<&2, A>, on_s: A -> Maybe<&2, Cg.Cg.Out>, on_n: Unit -> Maybe<&2, Cg.Cg.Out>,
  hs: @+x:A -> sxm.MrE(nr, on_s(x)), hn: sxm.MrE(nr, on_n(Unit{}))) ->
  sxm.MrE(nr, Cg.Cg.ebr.maybe(A, m, on_s, on_n)):
  match m:
    case Some{+x}:
      hs(x)
    case None{}:
      hn

def sxm.var(+nr: Nat, m: Maybe<&2, Nat>, tail: Bool, +k: Nat, owned: List<&2, Nat>, +dst: Nat) ->
  sxm.MrE(nr, Cg.Cg.expr.var(m, tail, k, owned, dst, nr)):
  match m:
    case None{}:
      Unit{}
    case Some{+r}:
      match tail:
        case True{}:
          sxm.mx(nr, dst)
        case False{}:
          sxm.mx(nr, dst)

def sxm.fold(+nr: Nat, +k: Nat, owned: List<&2, Nat>, +dst: Nat, cell: Cr.Cir.Cell, tail: Bool) ->
  sxm.MrE(nr, Cg.Cg.expr_fold(tail, k, owned, dst, nr, cell)):
  match cell:
    case Cr.Cir.Cell{+f0, _, +f2, +f3}:
      match tail:
        case True{}:
          sxm.mx(nr, dst)
        case False{}:
          sxm.mx(nr, dst)

def sxm.rtail(+nr: Nat, tail: Bool, +k: Nat, owned: List<&2, Nat>, +rat: U32, +dst: Nat) ->
  sxm.MrE(nr, Cg.Cg.expr.ref.tail(tail, k, owned, rat, dst, nr)):
  match tail:
    case True{}:
      sxm.mif(nr, U32.is_ne(rat, 0),
        _ => Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.ret_eval(k, owned, dst)]),
          Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        sxm.mx(nr, dst))
    case False{}:
      Unit{}

def sxm.ref(+nr: Nat, is_c: Bool, is_t: Bool, +cat: U32, +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>,
  +rk: List<&2, Word(8n)>, +dst: Nat) ->
  sxm.MrE(nr, Cg.Cg.expr.ref.const(is_c, is_t, cat, tail, ctx, owned, rk, dst, nr)):
  match is_c:
    case True{}:
      sxm.fin(nr, tail, Cg.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(cat)), Cg.Cg.nat_max(nr, 1n+dst),
        0, False{}, False{}, False{}, False{}, sxm.mx(nr, dst))
    case False{}:
      match is_t:
        case True{}:
          sxm.mif(nr, U32.is_ne(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), 0),
            _ => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
              Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
            sxm.fin(nr, tail, Cg.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk))),
              Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}, sxm.mx(nr, dst)))
        case False{}:
          sxm.rtail(nr, tail, Cg.Cg.ctx.arity(ctx), owned, Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), dst)

def sxm.jlet(+nr: Nat, +tail: Bool, +k: Nat, +q: Bk.Quan, owned: List<&2, Nat>, ov: Cg.Cg.Out, ob: Cg.Cg.Out,
  hv: sxm.MrE(1n+nr, Some{ov})) ->
  sxm.MrE(nr, Cg.Cg.out.join_let(tail, k, q, nr, owned, ov, ob)):
  match ov ob:
    case Cg.Cg.Out{sv, +mrv, dpv, cfv, uev, ulv, True{}} Cg.Cg.Out{sb, +mrb, dpb, cfb, ueb, ulb, hntb}:
      Unit{}
    case Cg.Cg.Out{sv, +mrv, dpv, cfv, uev, ulv, False{}} Cg.Cg.Out{sb, +mrb, dpb, cfb, ueb, ulb, hntb}:
      sxm.max_l(nr, mrv, mrb, sxm.le_up(nr, mrv, hv))

def sxm.let(+nr: Nat, +tail: Bool, +k: Nat, +q: Bk.Quan, owned: List<&2, Nat>,
  mv: Maybe<&2, Cg.Cg.Out>, mb: Maybe<&2, Cg.Cg.Out>, hv: sxm.MrE(1n+nr, mv)) ->
  sxm.MrE(nr, Cg.Cg.ebr.live(El.Quan.live(q), _ =>
    Cg.Cg.bind_out(mv, ov => Cg.Cg.bind_out(mb, ob => Cg.Cg.out.join_let(tail, k, q, nr, owned, ov, ob))))):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      match mv:
        case None{}:
          Unit{}
        case Some{ov}:
          match mb:
            case None{}:
              Unit{}
            case Some{ob}:
              sxm.jlet(nr, tail, k, Bk.Quan.Q1{}, owned, ov, ob, hv)
    case Bk.Quan.Q2{}:
      match mv:
        case None{}:
          Unit{}
        case Some{ov}:
          match mb:
            case None{}:
              Unit{}
            case Some{ob}:
              sxm.jlet(nr, tail, k, Bk.Quan.Q2{}, owned, ov, ob, hv)

def sxm.jcon(+nr: Nat, +k: Nat, owned: List<&2, Nat>, +dst: Nat,
  m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>, h1: sxm.MrE(2n+nr, m1), tail: Bool) ->
  sxm.MrE(nr, Cg.Cg.bind_out(m1, oh => Cg.Cg.bind_out(m2, ot => Cg.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot)))):
  match m1 m2 tail:
    case None{} _ _:
      Unit{}
    case Some{Cg.Cg.Out{sh, +mrh, dph, cfh, ueh, ulh, hnth}} None{} _:
      Unit{}
    case Some{Cg.Cg.Out{sh, +mrh, dph, cfh, ueh, ulh, hnth}} Some{Cg.Cg.Out{st, +mrt, dpt, cft, uet, ult, hntt}} True{}:
      sxm.max_l(nr, Cg.Cg.nat_max(mrh, mrt), 1n+dst, sxm.max_l(nr, mrh, mrt, sxm.le_up2(nr, mrh, h1)))
    case Some{Cg.Cg.Out{sh, +mrh, dph, cfh, ueh, ulh, hnth}} Some{Cg.Cg.Out{st, +mrt, dpt, cft, uet, ult, hntt}} False{}:
      sxm.max_l(nr, Cg.Cg.nat_max(mrh, mrt), 1n+dst, sxm.max_l(nr, mrh, mrt, sxm.le_up2(nr, mrh, h1)))

def sxm.jtup.go(+nr: Nat, +k: Nat, +qv: U32, owned: List<&2, Nat>, +dst: Nat,
  m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>, h1: sxm.MrE(2n+nr, m1), tail: Bool) ->
  sxm.MrE(nr, Cg.Cg.bind_out(m1, oa => Cg.Cg.bind_out(m2, ob => Cg.Cg.out.join_tup(tail, k, qv, owned, nr, 1n+nr, dst, oa, ob)))):
  match m1 m2 tail:
    case None{} _ _:
      Unit{}
    case Some{Cg.Cg.Out{sa, +mra, dpa, cfa, uea, ula, hnta}} None{} _:
      Unit{}
    case Some{Cg.Cg.Out{sa, +mra, dpa, cfa, uea, ula, hnta}} Some{Cg.Cg.Out{sb, +mrb, dpb, cfb, ueb, ulb, hntb}} True{}:
      sxm.max_l(nr, Cg.Cg.nat_max(mra, mrb), 1n+dst, sxm.max_l(nr, mra, mrb, sxm.le_up2(nr, mra, h1)))
    case Some{Cg.Cg.Out{sa, +mra, dpa, cfa, uea, ula, hnta}} Some{Cg.Cg.Out{sb, +mrb, dpb, cfb, ueb, ulb, hntb}} False{}:
      sxm.max_l(nr, Cg.Cg.nat_max(mra, mrb), 1n+dst, sxm.max_l(nr, mra, mrb, sxm.le_up2(nr, mra, h1)))

def sxm.jtup(+nr: Nat, tail: Bool, +k: Nat, +q: Bk.Quan, owned: List<&2, Nat>, +dst: Nat,
  m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>, h1: sxm.MrE(2n+nr, m1)) ->
  sxm.MrE(nr, Cg.Cg.ebr.live(El.Quan.live(q), _ =>
    Cg.Cg.bind_out(m1, oa => Cg.Cg.bind_out(m2, ob => Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      sxm.jtup.go(nr, k, Mc.Img.quan(Bk.Quan.Q1{}), owned, dst, m1, m2, h1, tail)
    case Bk.Quan.Q2{}:
      sxm.jtup.go(nr, k, Mc.Img.quan(Bk.Quan.Q2{}), owned, dst, m1, m2, h1, tail)

def sxm.succ(+nr: Nat, +k: Nat, owned: List<&2, Nat>, +dst: Nat,
  m: Maybe<&2, Cg.Cg.Out>, h: sxm.MrE(1n+nr, m), tail: Bool) ->
  sxm.MrE(nr, Cg.Cg.bind_out(m, on => Cg.Cg.out.join_succ(tail, k, owned, nr, dst, on))):
  match m tail:
    case None{} _:
      Unit{}
    case Some{Cg.Cg.Out{ss, +mrn, dpn, cfn, uen, uln, hntn}} True{}:
      sxm.max_l(nr, mrn, 1n+dst, sxm.le_up(nr, mrn, h))
    case Some{Cg.Cg.Out{ss, +mrn, dpn, cfn, uen, uln, hntn}} False{}:
      sxm.max_l(nr, mrn, 1n+dst, sxm.le_up(nr, mrn, h))

def sxm.args_one.le(+nr: Nat, +nr2: Nat, +mr1: Nat, +mr2: Nat,
  +h: {Nat.is_le(1n+nr, nr2) && Nat.is_le(nr2, mr2) == True{} : Bool}) ->
  {Nat.is_le(nr, nr2) && Nat.is_le(nr2, Cg.Cg.nat_max(mr1, mr2)) == True{} : Bool}:
  sxm.and_i(Nat.is_le(nr, nr2), Nat.is_le(nr2, Cg.Cg.nat_max(mr1, mr2)),
    sxm.le_up(nr, nr2, sxm.and_l(Nat.is_le(1n+nr, nr2), Nat.is_le(nr2, mr2), h)),
    sxm.max_r(nr2, mr1, mr2, sxm.and_r(Nat.is_le(1n+nr, nr2), Nat.is_le(nr2, mr2), h)))

def sxm.args_one(+nr: Nat, m1: Maybe<&2, Cg.Cg.Out>, +k: Nat, mrest: Maybe<&2, Cg.Cg.ArgsOut>,
  hrest: sxm.MrA(1n+nr, mrest)) ->
  sxm.MrA(nr, Cg.Cg.ebr.args_one(m1, o1 => Cg.Cg.args_out.cons(k, nr, o1, mrest))):
  match m1 mrest:
    case None{} _:
      Unit{}
    case Some{Cg.Cg.Out{s1, +mr1, dp1, cf1, ue1, ul1, hnt1}} None{}:
      Unit{}
    case Some{Cg.Cg.Out{s1, +mr1, dp1, cf1, ue1, ul1, hnt1}} Some{Cg.Cg.ArgsOut{s2, rs, +nr2, +mr2, dp2, cf2, hnt2}}:
      sxm.args_one.le(nr, nr2, mr1, mr2, hrest)

def sxm.then(+nr: Nat, +k: Nat, sa: Cr.Cir.Stmt, rs: List<&2, Nat>, +nr2: Nat, +mra: Nat, dpa: U32, cfa: Bool, hnta: Bool,
  mo: Maybe<&2, Cg.Cg.Out>, +h: {Nat.is_le(nr, mra) == True{} : Bool}) ->
  sxm.MrE(nr, Cg.Cg.args_out.then(k, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta}, mo)):
  match mo:
    case None{}:
      Unit{}
    case Some{ob}:
      match ob:
        case Cg.Cg.Out{sb, +mrb, dpb, cfb, ueb, ulb, hntb}:
          sxm.max_l(nr, mra, mrb, h)

def sxm.refa.le(+nr: Nat, +nr2: Nat, +mra: Nat,
  +h: {Nat.is_le(nr, nr2) && Nat.is_le(nr2, mra) == True{} : Bool}) -> {Nat.is_le(nr, mra) == True{} : Bool}:
  sxm.le_trans(nr, nr2, mra, sxm.and_l(Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), h),
    sxm.and_r(Nat.is_le(nr, nr2), Nat.is_le(nr2, mra), h))

def sxm.refa(+nr: Nat, +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>,
  +args: List<&2, Cg.Cg.Arg>, +dst: Nat, ma: Maybe<&2, Cg.Cg.ArgsOut>, h: sxm.MrA(nr, ma)) ->
  sxm.MrE(nr, Cg.Cg.bind_args(ma, ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao))):
  match ma:
    case None{}:
      Unit{}
    case Some{ao}:
      match ao:
        case Cg.Cg.ArgsOut{sa, +rs, +nr2, +mra, dpa, cfa, hnta}:
          sxm.then(nr, Cg.Cg.ctx.arity(ctx), sa, rs, nr2, mra, dpa, cfa, hnta,
            Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2),
            sxm.refa.le(nr, nr2, mra, h))

def sxm.gen(+nr: Nat, +k: Nat, m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.Out>, h1: sxm.MrE(1n+nr, m1)) ->
  sxm.MrE(nr, Cg.Cg.bind_out(m1, oh => Cg.Cg.bind_out(m2, oa => Cg.Cg.out.seq_pair(k, oh, oa)))):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{Cg.Cg.Out{sh, +mrh, dph, cfh, ueh, ulh, hnth}} None{}:
      Unit{}
    case Some{Cg.Cg.Out{sh, +mrh, dph, cfh, ueh, ulh, hnth}} Some{Cg.Cg.Out{sa, +mra, dpa, cfa, uea, ula, hnta}}:
              sxm.max_l(nr, mrh, mra, sxm.le_up(nr, mrh, h1))

def sxm.spine(+nr: Nat, tail: Bool, sp: Cg.Cg.Spine,
  on_ref: List<&2, Word(8n)> -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  on_gen: Bk.Term -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  hr: @+hk:List<&2, Word(8n)> -> @+args:List<&2, Cg.Cg.Arg> -> sxm.MrE(nr, on_ref(hk, args)),
  hg: @+head:Bk.Term -> @+args:List<&2, Cg.Cg.Arg> -> sxm.MrE(nr, on_gen(head, args))) ->
  sxm.MrE(nr, Cg.Cg.ebr.spine(sp, tail, on_ref, on_gen)):
  match tail sp:
    case _ Cg.Cg.Spine{Bk.Term.Ref{+hk}, +args}:
      hr(hk, args)
    case True{} Cg.Cg.Spine{Bk.Term.Var{+i0}, +args}:
      hg(Bk.Term.Var{i0}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Var{+i0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Ann{+x0, +x1}, +args}:
      hg(Bk.Term.Ann{x0, x1}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Ann{+x0, +x1}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Let{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.Let{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Let{+x0, +x1, +x2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Typ{+x0}, +args}:
      hg(Bk.Term.Typ{x0}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Typ{+x0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Min{+x0, +x1}, +args}:
      hg(Bk.Term.Min{x0, x1}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Min{+x0, +x1}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.All{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.All{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.All{+x0, +x1, +x2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Lam{+x0, +x1}, +args}:
      hg(Bk.Term.Lam{x0, x1}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Lam{+x0, +x1}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.App{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.App{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.App{+x0, +x1, +x2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Sig{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.Sig{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Sig{+x0, +x1, +x2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Tup{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.Tup{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Tup{+x0, +x1, +x2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Prj{+x0}, +args}:
      hg(Bk.Term.Prj{x0}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Prj{+x0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Enu{+x0}, +args}:
      hg(Bk.Term.Enu{x0}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Enu{+x0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Lab{+x0}, +args}:
      hg(Bk.Term.Lab{x0}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Lab{+x0}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Mat{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.Mat{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Mat{+x0, +x1, +x2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Efq{}, +args}:
      hg(Bk.Term.Efq{}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Efq{}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Eql{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.Eql{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Eql{+x0, +x1, +x2}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Rfl{}, +args}:
      hg(Bk.Term.Rfl{}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Rfl{}, +args}:
      Unit{}
    case True{} Cg.Cg.Spine{Bk.Term.Rwt{+x0, +x1, +x2}, +args}:
      hg(Bk.Term.Rwt{x0, x1, x2}, args)
    case False{} Cg.Cg.Spine{Bk.Term.Rwt{+x0, +x1, +x2}, +args}:
      Unit{}

def sxm.con(+nr: Nat, +f: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +dst: Nat, +tail: Bool, cp: Cg.Cg.ConParts,
  rec: @+e2:List<&2, Nat> -> @+o2:List<&2, Nat> -> @+n2:Nat -> @+tk:Cg.Cg.ETask -> sxm.MrR(n2, tk, Cg.Cg.expr(f, ctx, e2, o2, n2, tk))) ->
  sxm.MrE(nr, Cg.Cg.tbr.con_parts(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot))))):
  match cp:
    case Cg.Cg.ConParts{+ch, +ct}:
      sxm.jcon(nr, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), rec(env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr}), tail)

# The theorem
# -----------

def sxm.main(fuel: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>, +nr: Nat, task: Cg.Cg.ETask) ->
  sxm.MrR(nr, task, Cg.Cg.expr(fuel, ctx, env, owned, nr, task)):
  match fuel task:
    case 0n Cg.Cg.ETask.expr{_, _, _}:
      Unit{}
    case 0n Cg.Cg.ETask.args{_}:
      Unit{}
    case 1n++f Cg.Cg.ETask.args{Nil{}}:
      sxm.and_i(Nat.is_le(nr, nr), Nat.is_le(nr, nr), sxm.le_refl(nr), sxm.le_refl(nr))
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}}:
      sxm.args_one(nr, Cg.Cg.expr.q0_arg(t, Cg.Cg.ctx.arity(ctx), env, owned, nr, 1n+nr), Cg.Cg.ctx.arity(ctx),
        Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxm.main(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}}:
      sxm.args_one(nr, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})), Cg.Cg.ctx.arity(ctx),
        Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxm.main(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))
    case 1n++f Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}}:
      sxm.args_one(nr, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})), Cg.Cg.ctx.arity(ctx),
        Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})),
        sxm.main(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Var{+i}, +dst}:
      sxm.var(nr, Cg.Cg.env.get(env, i), tail, Cg.Cg.ctx.arity(ctx), owned, dst)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Lab{+lk}, +dst}:
      sxm.fin(nr, tail, Cg.Cg.ctx.arity(ctx), owned, dst,
        Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16),
          Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))),
          Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)), Mc.M.c(0))),
        Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}, sxm.mx(nr, dst))
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Ref{+rk}, +dst}:
      sxm.ref(nr, U32.is_ge(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 2),
        U32.is_eq(Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk), 1), Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk),
        tail, ctx, owned, rk, dst)
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Rfl{}, +dst}:
      sxm.fin(nr, tail, Cg.Cg.ctx.arity(ctx), owned, dst,
        Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)),
        Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}, sxm.mx(nr, dst))
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Ann{+a, T}, +dst}:
      sxm.main(f, ctx, env, owned, nr, Cg.Cg.ETask.expr{tail, a, dst})
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Let{+q, +v, +body}, +dst}:
      sxm.let(nr, tail, Cg.Cg.ctx.arity(ctx), q, owned, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})), sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}))
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.Tup{+q, +a, +b}, +dst}:
      sxm.mb(Cr.Cir.Cell, nr, Mc.Img.fold(Bk.Term.Tup{q, a, b}), cell => Cg.Cg.expr_fold(tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr, cell), _ => Cg.Cg.ebr.maybe(U32, Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}), sc => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}), _ => Cg.Cg.ebr.maybe(Cg.Cg.ConParts, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}), cp => Cg.Cg.tbr.con_parts(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))), _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))),
        +cell => sxm.fold(nr, Cg.Cg.ctx.arity(ctx), owned, dst, cell, tail),
        sxm.mb(U32, nr, Cg.Cg.static_singleton(Bk.Term.Tup{q, a, b}), sc => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}), _ => Cg.Cg.ebr.maybe(Cg.Cg.ConParts, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}), cp => Cg.Cg.tbr.con_parts(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))), _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))))),
        +sc => sxm.fin(nr, tail, Cg.Cg.ctx.arity(ctx), owned, dst, Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}, sxm.mx(nr, dst)),
        sxm.mb(Cg.Cg.ConParts, nr, Cg.Cg.as_con(Bk.Term.Tup{q, a, b}), cp => Cg.Cg.tbr.con_parts(cp, ch => ct => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot => Cg.Cg.out.join_con(tail, Cg.Cg.ctx.arity(ctx), owned, nr, 1n+nr, dst, oh, ot)))), _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))),
        +cp => sxm.con(nr, f, ctx, env, owned, dst, tail, cp, +e2 => +o2 => +n2 => +tk => sxm.main(f, ctx, e2, o2, n2, tk)),
        sxm.mb(Bk.Term, nr, Cg.Cg.as_succ(Bk.Term.Tup{q, a, b}), sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on => Cg.Cg.out.join_succ(tail, Cg.Cg.ctx.arity(ctx), owned, nr, dst, on)), _ => Cg.Cg.ebr.live(El.Quan.live(q), _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob => Cg.Cg.out.join_tup(tail, Cg.Cg.ctx.arity(ctx), Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))),
        +sn => sxm.succ(nr, Cg.Cg.ctx.arity(ctx), owned, dst, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr}), tail),
        sxm.jtup(nr, tail, Cg.Cg.ctx.arity(ctx), q, owned, dst, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), sxm.main(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}))))))
    case 1n++f Cg.Cg.ETask.expr{+tail, Bk.Term.App{+aq, +af, +ax}, +dst}:
      sxm.spine(nr, tail, Cg.Cg.spine(Bk.Term.App{aq, af, ax}), hk => +args => Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)), head => +args => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh => Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(Cg.Cg.ctx.arity(ctx), oh, oa))),
        +hk => +args => sxm.refa(nr, tail, ctx, owned, hk, args, dst, Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})), sxm.main(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})),
        +head => +args => sxm.gen(nr, Cg.Cg.ctx.arity(ctx), Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})), ao => Cg.Cg.ebr.gen_args(Cg.Cg.ctx.arity(ctx), owned, nr, args, dst, ao)), sxm.main(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})))
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Typ{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Min{_, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.All{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Lam{_, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Sig{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Prj{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Enu{_}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Mat{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Efq{}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Eql{_, _, _}, _}:
      Unit{}
    case 1n++f Cg.Cg.ETask.expr{_, Bk.Term.Rwt{_, _, _}, _}:
      Unit{}
