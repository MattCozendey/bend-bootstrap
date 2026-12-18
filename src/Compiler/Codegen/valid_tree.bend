# compiler: case-tree Cir well-formedness for Codegen
# ===================================================
#
# Proves that every Cir statement emitted by Codegen's case-tree compiler
# (Cg.tree) satisfies Cir/module_valid.bend's V.ok.stmt.go and stays within
# register bound nr + 3*fuel + 257.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Cir/impl.bend as Cr
import ../Cir/module_valid.bend as V
import ../Cir/simulation_numbers.bend as Z
import ../Machine/impl.bend as Mc
import ../need_big.bend as N
import ./impl.bend as C
import ./spec.bend as S
import ./proof.bend as P
import ./valid_stmt.bend as VS

# Register-bound arithmetic for Cg.tree
# -------------------------------------

def tree_hi(+nr: Nat, +fuel: Nat) -> Nat:
  Nat.add(nr, Nat.add(Nat.mul(fuel, 3n), 257n))

def le_tree_add3(+nr: Nat, +m: Nat) -> {Nat.add(nr, 3n+m) == 3n+Nat.add(nr, m) : Nat}:
  Equal.trans(Nat, Nat.add(nr, 3n+m), 1n+Nat.add(nr, 2n+m), 3n+Nat.add(nr, m),
    N.add_succ_r(nr, 2n+m),
    Equal.cong(Nat, Nat, v => 1n+v, Nat.add(nr, 2n+m), 2n+Nat.add(nr, m),
      Equal.trans(Nat, Nat.add(nr, 2n+m), 1n+Nat.add(nr, 1n+m), 2n+Nat.add(nr, m),
        N.add_succ_r(nr, 1n+m),
        Equal.cong(Nat, Nat, v => 1n+v, Nat.add(nr, 1n+m), 1n+Nat.add(nr, m), N.add_succ_r(nr, m)))))

def le_tree_3(+nr: Nat, +f: Nat) -> N.Le(tree_hi(3n+nr, f), tree_hi(nr, 1n+f)):
  +m = Nat.add(Nat.mul(f, 3n), 257n)
  N.le_rw_r(3n+Nat.add(nr, m), 3n+Nat.add(nr, m), Nat.add(nr, 3n+m),
    Equal.sym(Nat, Nat.add(nr, 3n+m), 3n+Nat.add(nr, m), le_tree_add3(nr, m)),
    N.le_refl(3n+Nat.add(nr, m)))

def le_tree_2(+nr: Nat, +f: Nat) -> N.Le(tree_hi(2n+nr, f), tree_hi(nr, 1n+f)):
  N.le_trans(tree_hi(2n+nr, f), tree_hi(3n+nr, f), tree_hi(nr, 1n+f),
    N.le_add_l(1n, tree_hi(2n+nr, f)), le_tree_3(nr, f))

def le_tree_1(+nr: Nat, +f: Nat) -> N.Le(tree_hi(1n+nr, f), tree_hi(nr, 1n+f)):
  N.le_trans(tree_hi(1n+nr, f), tree_hi(2n+nr, f), tree_hi(nr, 1n+f),
    N.le_add_l(1n, tree_hi(1n+nr, f)), le_tree_2(nr, f))

def le_tree_0(+nr: Nat, +f: Nat) -> N.Le(tree_hi(nr, f), tree_hi(nr, 1n+f)):
  N.le_trans(tree_hi(nr, f), tree_hi(1n+nr, f), tree_hi(nr, 1n+f),
    N.le_add_l(1n, tree_hi(nr, f)), le_tree_1(nr, f))

def le_expr128_tree(+nr: Nat, +f: Nat) -> N.Le(Nat.add(1n+nr, Nat.double(128n)), tree_hi(nr, 1n+f)):
  +e1 : {Nat.add(nr, 257n) == 1n+Nat.add(nr, 256n) : Nat} = N.add_succ_r(nr, 256n)
  N.le_trans(1n+Nat.add(nr, 256n), Nat.add(nr, 257n), tree_hi(nr, 1n+f),
    N.le_rw_r(1n+Nat.add(nr, 256n), 1n+Nat.add(nr, 256n), Nat.add(nr, 257n),
      Equal.sym(Nat, Nat.add(nr, 257n), 1n+Nat.add(nr, 256n), e1), N.le_refl(1n+Nat.add(nr, 256n))),
    VS.le_add_l(nr, 257n, Nat.add(Nat.mul(1n+f, 3n), 257n), N.le_add_l(Nat.mul(1n+f, 3n), 257n)))

def le_nr_tree(+nr: Nat, +fuel: Nat) -> N.Le(nr, tree_hi(nr, fuel)):
  N.le_add_r(nr, Nat.add(Nat.mul(fuel, 3n), 257n))

def le_nr3_tree(+nr: Nat, +f: Nat) -> N.Le(3n+nr, tree_hi(nr, 1n+f)):
  N.le_trans(3n+nr, tree_hi(3n+nr, f), tree_hi(nr, 1n+f), le_nr_tree(3n+nr, f), le_tree_3(nr, f))

def le_nr2_tree(+nr: Nat, +f: Nat) -> N.Le(2n+nr, tree_hi(nr, 1n+f)):
  N.le_trans(2n+nr, 3n+nr, tree_hi(nr, 1n+f), N.le_add_l(1n, 2n+nr), le_nr3_tree(nr, f))

def le_nr1_tree(+nr: Nat, +f: Nat) -> N.Le(1n+nr, tree_hi(nr, 1n+f)):
  N.le_trans(1n+nr, 2n+nr, tree_hi(nr, 1n+f), N.le_add_l(1n, 1n+nr), le_nr2_tree(nr, f))

# ArmsOk & Scrut.lt helpers
# -------------------------

def ArmsOk(+fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi: Nat, ao: C.Cg.ArmsOut) -> Data:
  match ao:
    case C.Cg.ArmsOut{ss, mr, _, _, _, _, _}:
      Sigma<&2, &2, N.Le(lo, mr), _ =>
      Sigma<&2, &2, N.Le(mr, hi), _ =>
        VS.StmtsOk(fs, ss, mr)>>

def MArmsOk(+fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi: Nat, m: Maybe<&2, C.Cg.ArmsOut>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{ao}:
      ArmsOk(fs, lo, hi, ao)

def marms_ok.weaken_hi(
  +fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi1: Nat, +hi2: Nat, m: Maybe<&2, C.Cg.ArmsOut>,
  +hhi: N.Le(hi1, hi2), +hm: MArmsOk(fs, lo, hi1, m)
) -> MArmsOk(fs, lo, hi2, m):
  match m:
    case None{}:
      Unit{}
    case Some{C.Cg.ArmsOut{_, +mr, _, _, _, _, _}}:
      (+hl, (+hu, +hss)) = hm
      (hl, (N.le_trans(mr, hi1, hi2, hu, hhi), hss))

def scrut.lt.mono(s: C.Cg.Scrut, +r1: Nat, +r2: Nat, +hr: N.Le(r1, r2),
  +h: {S.Scrut.lt(s, r1) == True{} : Bool}
) -> {S.Scrut.lt(s, r2) == True{} : Bool}:
  match s:
    case C.Cg.Scrut.cell{+r}:
      VS.lt_mono(r, r1, r2, h, hr)
    case C.Cg.Scrut.nat_rem{+r, _}:
      VS.lt_mono(r, r1, r2, h, hr)
    case C.Cg.Scrut.unit{}:
      {==}
    case C.Cg.Scrut.con_tail{+r}:
      VS.lt_mono(r, r1, r2, h, hr)
    case C.Cg.Scrut.con_pair{+rh, +rt}:
      P.and.both(Nat.is_lt(rh, r2), Nat.is_lt(rt, r2),
        VS.lt_mono(rh, r1, r2, P.and.l(Nat.is_lt(rh, r1), Nat.is_lt(rt, r1), h), hr),
        VS.lt_mono(rt, r1, r2, P.and.r(Nat.is_lt(rh, r1), Nat.is_lt(rt, r1), h), hr))
    case C.Cg.Scrut.word_tail{+r, _}:
      VS.lt_mono(r, r1, r2, h, hr)
    case C.Cg.Scrut.word_val{+r, _}:
      VS.lt_mono(r, r1, r2, h, hr)

def scruts.lt.mono(ss: List<&2, C.Cg.Scrut>, +r1: Nat, +r2: Nat, +hr: N.Le(r1, r2),
  +h: {S.Scruts.lt(ss, r1) == True{} : Bool}
) -> {S.Scruts.lt(ss, r2) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      P.and.both(S.Scrut.lt(s, r2), S.Scruts.lt(rest, r2),
        scrut.lt.mono(s, r1, r2, hr, P.and.l(S.Scrut.lt(s, r1), S.Scruts.lt(rest, r1), h)),
        scruts.lt.mono(rest, r1, r2, hr, P.and.r(S.Scrut.lt(s, r1), S.Scruts.lt(rest, r1), h)))

def push_units.lt(n: Nat, +ss: List<&2, C.Cg.Scrut>, +nr: Nat, +h: {S.Scruts.lt(ss, nr) == True{} : Bool}) ->
  {S.Scruts.lt(C.Cg.push_units(n, ss), nr) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      push_units.lt(p, ss, nr, h)

# Case-tree output combinators (all Data-valued)
# ----------------------------------------------

def ok.arms_out.cons(
  +fs: List<&2, Cr.Cir.Func>, +nr: Nat, +hi: Nat,
  m1: Maybe<&2, C.Cg.Out>, m2: Maybe<&2, C.Cg.ArmsOut>,
  +hm1: VS.MOutOk(fs, nr, hi, m1), +hm2: MArmsOk(fs, nr, hi, m2)
) -> MArmsOk(fs, nr, hi, C.Cg.arms_out.cons(m1, m2)):
  match m1 m2:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{C.Cg.Out{+s1, +mr1, _, _, _, _, _}} Some{C.Cg.ArmsOut{+ss, +mr2, _, _, _, _, _}}:
      (+hl1, (+hu1, +hs1)) = hm1
      (+hl2, (+hu2, +hss)) = hm2
      +R = C.Cg.nat_max(mr1, mr2)
      (N.le_trans(nr, mr1, R, hl1, VS.nat_max.le_l(mr1, mr2)),
       (VS.nat_max.lub(mr1, mr2, hi, hu1, hu2),
        (VS.ok.stmt.lift(fs, s1, mr1, R, 0n, VS.nat_max.le_l(mr1, mr2), hs1),
         VS.stmts_ok.mono(fs, ss, mr2, R, VS.nat_max.le_r(mr1, mr2), hss))))

def ok.out.if_eq(
  +fs: List<&2, Cr.Cir.Func>, +rlid: Nat, +aid: U32, +nr: Nat, +hi: Nat,
  oh: C.Cg.Out, om: C.Cg.Out,
  +hrlid: N.Le(1n+rlid, nr),
  +hoh: VS.OutOk(fs, nr, hi, oh), +hom: VS.OutOk(fs, nr, hi, om)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.if_eq(rlid, aid, oh, om)):
  match oh om:
    case C.Cg.Out{+sh, +mrh, _, _, _, _, _} C.Cg.Out{+sm, +mrm, _, _, _, _, _}:
      (+hlh, (+huh, +hsh)) = hoh
      (+hlm, (+hum, +hsm)) = hom
      +R = C.Cg.nat_max(mrh, mrm)
      +hmh = VS.nat_max.le_l(mrh, mrm)
      +hmm = VS.nat_max.le_r(mrh, mrm)
      +hnrR = N.le_trans(nr, mrh, R, hlh, hmh)
      (hnrR,
       (VS.nat_max.lub(mrh, mrm, hi, huh, hum),
        VS.ok.if(fs, Mc.M.eq(Mc.M.g(rlid), Mc.M.c(aid)), sh, sm, R, 0n,
          P.and.both(Nat.is_lt(rlid, R), True{}, VS.le_to_lt(rlid, R, N.le_trans(1n+rlid, nr, R, hrlid, hnrR)), {==}),
          VS.ok.stmt.lift(fs, sh, mrh, R, 2n, hmh, hsh),
          VS.ok.stmt.lift(fs, sm, mrm, R, 1n, hmm, hsm))))

def ok.out.if_tag(
  +fs: List<&2, Cr.Cir.Func>, +r: Nat, +tg: U32, +nr: Nat, +hi: Nat,
  o1: C.Cg.Out, o2: C.Cg.Out,
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +ho1: VS.OutOk(fs, nr, hi, o1), +ho2: VS.OutOk(fs, nr, hi, o2)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.if_tag(r, tg, o1, o2)):
  match o1 o2:
    case C.Cg.Out{+s1, +mr1, _, _, _, _, _} C.Cg.Out{+s2, +mr2, _, _, _, _, _}:
      (+hl1, (+hu1, +hs1)) = ho1
      (+hl2, (+hu2, +hs2)) = ho2
      +R = C.Cg.nat_max(mr1, mr2)
      +hm1 = VS.nat_max.le_l(mr1, mr2)
      +hm2 = VS.nat_max.le_r(mr1, mr2)
      +hnrR = N.le_trans(nr, mr1, R, hl1, hm1)
      (hnrR,
       (VS.nat_max.lub(mr1, mr2, hi, hu1, hu2),
        VS.ok.if(fs, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(tg)), s1, s2, R, 0n,
          VS.ok.e_tag_eq(Mc.M.g(r), R, VS.lt_mono(r, nr, R, hr, hnrR)),
          VS.ok.stmt.lift(fs, s1, mr1, R, 2n, hm1, hs1),
          VS.ok.stmt.lift(fs, s2, mr2, R, 1n, hm2, hs2))))

def ok.out.nat_sw(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, +hi: Nat,
  ao: C.Cg.ArmsOut, or: C.Cg.Out,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hao: ArmsOk(fs, nr, hi, ao), +hor: VS.OutOk(fs, nr, hi, or)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.nat_sw(ctx, owned, r, ao, or)):
  match ao or:
    case C.Cg.ArmsOut{+arm_ss, +mra, _, _, _, _, _} C.Cg.Out{+sr, +mrr, _, _, _, _, _}:
      (+hla, (+hua, +hss)) = hao
      (+hlr, (+hur, +hsr)) = hor
      +R = C.Cg.nat_max(mra, mrr)
      +hma = VS.nat_max.le_l(mra, mrr)
      +hmr = VS.nat_max.le_r(mra, mrr)
      +hnrR = N.le_trans(nr, mra, R, hla, hma)
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      (hnrR,
       (VS.nat_max.lub(mra, mrr, hi, hua, hur),
        VS.ok.if(fs, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.nat())),
          Mc.M.switch(Mc.M.f(2n, Mc.M.g(r)), arm_ss, sr), C.Cg.bail(ctx, owned), R, 0n,
          VS.ok.e_tag_eq(Mc.M.g(r), R, hrR),
          VS.ok.switch(fs, Mc.M.f(2n, Mc.M.g(r)), arm_ss, sr, R, 2n, hrR,
            VS.stmts_ok.mono(fs, arm_ss, mra, R, hma, hss),
            VS.ok.stmt.lift(fs, sr, mrr, R, 3n, hmr, hsr)),
          VS.ok.bail(fs, ctx, owned, R, 1n, hd, N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, R, hk, hnrR),
            VS.ok.regs.mono(owned, nr, R, hnrR, hown)))))

def ok.out.tup_mat(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +rlab: Nat, +rpay: Nat, +rlid: Nat,
  +nr: Nat, +hi: Nat, otup: C.Cg.Out,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hrlab: N.Le(1n+rlab, 3n+nr), +hrpay: N.Le(1n+rpay, 3n+nr), +hrlid: N.Le(1n+rlid, 3n+nr),
  +h3hi: N.Le(3n+nr, hi), +hotup: VS.OutOk(fs, 3n+nr, hi, otup)
) -> VS.OutOk(fs, nr, hi, C.Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)):
  match otup:
    case C.Cg.Out{+stup, +mrt, _, _, _, _, _}:
      (+hlt, (+hut, +hst)) = hotup
      +R = C.Cg.nat_max(mrt, 3n+nr)
      +hmt = VS.nat_max.le_l(mrt, 3n+nr)
      +h3R = VS.nat_max.le_r(mrt, 3n+nr)
      +hnrR = N.le_trans(nr, 3n+nr, R, N.le_add_l(3n, nr), h3R)
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      +hrlabR = VS.le_to_lt(rlab, R, N.le_trans(1n+rlab, 3n+nr, R, hrlab, h3R))
      +hrpayR = VS.le_to_lt(rpay, R, N.le_trans(1n+rpay, 3n+nr, R, hrpay, h3R))
      +hrlidR = VS.le_to_lt(rlid, R, N.le_trans(1n+rlid, 3n+nr, R, hrlid, h3R))
      +hbail_R = VS.ok.bail(fs, ctx, owned, R, 0n, hd, N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, R, hk, hnrR),
        VS.ok.regs.mono(owned, nr, R, hnrR, hown))
      (hnrR,
       (VS.nat_max.lub(mrt, 3n+nr, hi, hut, h3hi),
        VS.ok.if(fs, Mc.M.pair(r),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())),
            Mc.M.do([Mc.M.set(rlab, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(rpay, Mc.M.f(3n, Mc.M.g(r))),
              Mc.M.set(rlid, Mc.M.f(2n, Mc.M.g(rlab))), stup]),
            C.Cg.bail(ctx, owned)),
          C.Cg.bail(ctx, owned), R, 0n,
          VS.ok.e_pair(r, R, hrR),
          VS.ok.if(fs, Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())),
            Mc.M.do([Mc.M.set(rlab, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(rpay, Mc.M.f(3n, Mc.M.g(r))),
              Mc.M.set(rlid, Mc.M.f(2n, Mc.M.g(rlab))), stup]),
            C.Cg.bail(ctx, owned), R, 2n,
            VS.ok.e_tag_eq(Mc.M.f(2n, Mc.M.g(r)), R, hrR),
            VS.ok.seq(fs, Mc.M.set(rlab, Mc.M.f(2n, Mc.M.g(r))),
              Mc.M.do([Mc.M.set(rpay, Mc.M.f(3n, Mc.M.g(r))), Mc.M.set(rlid, Mc.M.f(2n, Mc.M.g(rlab))), stup]), R, 4n,
              VS.ok.set(fs, rlab, Mc.M.f(2n, Mc.M.g(r)), R, 4n, hrlabR, hrR),
              VS.ok.seq(fs, Mc.M.set(rpay, Mc.M.f(3n, Mc.M.g(r))), Mc.M.do([Mc.M.set(rlid, Mc.M.f(2n, Mc.M.g(rlab))), stup]), R, 4n,
                VS.ok.set(fs, rpay, Mc.M.f(3n, Mc.M.g(r)), R, 4n, hrpayR, hrR),
                VS.ok.seq(fs, Mc.M.set(rlid, Mc.M.f(2n, Mc.M.g(rlab))), Mc.M.do([stup]), R, 4n,
                  VS.ok.set(fs, rlid, Mc.M.f(2n, Mc.M.g(rlab)), R, 4n, hrlidR, hrlabR),
                  VS.ok.seq(fs, stup, Mc.M.nop(), R, 4n, VS.ok.stmt.lift(fs, stup, mrt, R, 4n, hmt, hst), {==})))),
            VS.ok.stmt.lift(fs, C.Cg.bail(ctx, owned), R, R, 3n, N.le_refl(R), hbail_R)),
          VS.ok.stmt.lift(fs, C.Cg.bail(ctx, owned), R, R, 1n, N.le_refl(R), hbail_R))))

def ok.out.con_wrap(
  +fs: List<&2, Cr.Cir.Func>, +r: Nat, +rh: Nat, +rt: Nat, +nr: Nat, +hi: Nat, o: C.Cg.Out,
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hrh: N.Le(1n+rh, 2n+nr), +hrt: N.Le(1n+rt, 2n+nr), +h2hi: N.Le(2n+nr, hi),
  +ho: VS.OutOk(fs, 2n+nr, hi, o)
) -> VS.OutOk(fs, nr, hi, C.Cg.out.con_wrap(r, rh, rt, nr, o)):
  match o:
    case C.Cg.Out{+s, +mr, _, _, _, _, _}:
      (+hl, (+hu, +hs)) = ho
      +R = C.Cg.nat_max(mr, 2n+nr)
      +hm = VS.nat_max.le_l(mr, 2n+nr)
      +h2R = VS.nat_max.le_r(mr, 2n+nr)
      +hnrR = N.le_trans(nr, 2n+nr, R, N.le_add_l(2n, nr), h2R)
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      +hrhR = VS.le_to_lt(rh, R, N.le_trans(1n+rh, 2n+nr, R, hrh, h2R))
      +hrtR = VS.le_to_lt(rt, R, N.le_trans(1n+rt, 2n+nr, R, hrt, h2R))
      (hnrR,
       (VS.nat_max.lub(mr, 2n+nr, hi, hu, h2hi),
        VS.ok.seq(fs, Mc.M.set(rh, Mc.M.f(2n, Mc.M.g(r))), Mc.M.do([Mc.M.set(rt, Mc.M.f(3n, Mc.M.g(r))), s]), R, 0n,
          VS.ok.set(fs, rh, Mc.M.f(2n, Mc.M.g(r)), R, 0n, hrhR, hrR),
          VS.ok.seq(fs, Mc.M.set(rt, Mc.M.f(3n, Mc.M.g(r))), Mc.M.do([s]), R, 0n,
            VS.ok.set(fs, rt, Mc.M.f(3n, Mc.M.g(r)), R, 0n, hrtR, hrR),
            VS.ok.seq(fs, s, Mc.M.nop(), R, 0n, VS.ok.stmt.lift(fs, s, mr, R, 0n, hm, hs), {==})))))

def ok.out.word_wrap(
  +fs: List<&2, Cr.Cir.Func>, +r: Nat, +rbit: Nat, +nr: Nat, +hi: Nat, on: C.Cg.Out, oc: C.Cg.Out,
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hrbit: N.Le(1n+rbit, 1n+nr), +h1hi: N.Le(1n+nr, hi),
  +hon: VS.OutOk(fs, nr, hi, on), +hoc: VS.OutOk(fs, 1n+nr, hi, oc)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.word_wrap(r, rbit, nr, on, oc)):
  match on oc:
    case C.Cg.Out{+sn, +mrn, _, _, _, _, _} C.Cg.Out{+sc, +mrc, _, _, _, _, _}:
      (+hln, (+hun, +hsn)) = hon
      (+hlc, (+huc, +hsc)) = hoc
      +R1 = C.Cg.nat_max(mrc, 1n+nr)
      +R = C.Cg.nat_max(mrn, R1)
      +hmn = VS.nat_max.le_l(mrn, R1)
      +hR1 = VS.nat_max.le_r(mrn, R1)
      +hmc = N.le_trans(mrc, R1, R, VS.nat_max.le_l(mrc, 1n+nr), hR1)
      +h1R = N.le_trans(1n+nr, R1, R, VS.nat_max.le_r(mrc, 1n+nr), hR1)
      +hnrR = N.le_trans(nr, mrn, R, hln, hmn)
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      +hrbitR = VS.le_to_lt(rbit, R, N.le_trans(1n+rbit, 1n+nr, R, hrbit, h1R))
      +sb = Mc.M.do([Mc.M.set(rbit, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), sc])
      (hnrR,
       (VS.nat_max.lub(mrn, R1, hi, hun, VS.nat_max.lub(mrc, 1n+nr, hi, huc, h1hi)),
        VS.ok.if(fs, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(0)), sn, sb, R, 0n,
          P.and.both(Nat.is_lt(r, R), True{}, hrR, {==}),
          VS.ok.stmt.lift(fs, sn, mrn, R, 2n, hmn, hsn),
          VS.ok.seq(fs, Mc.M.set(rbit, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))),
            Mc.M.do([sc]), R, 1n,
            VS.ok.set(fs, rbit, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), R, 1n,
              hrbitR, VS.ok.e_pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), R,
                P.and.both(Nat.is_lt(r, R), True{}, hrR, {==}), {==}, {==})),
            VS.ok.seq(fs, sc, Mc.M.nop(), R, 1n, VS.ok.stmt.lift(fs, sc, mrc, R, 1n, hmc, hsc), {==})))))

def ok.out.plain_prj(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +ra: Nat, +rb: Nat, +nr: Nat, +hi: Nat, ob: C.Cg.Out,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hra: N.Le(1n+ra, 2n+nr), +hrb: N.Le(1n+rb, 2n+nr), +h2hi: N.Le(2n+nr, hi),
  +hob: VS.OutOk(fs, 2n+nr, hi, ob)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.plain_prj(ctx, owned, r, ra, rb, nr, ob)):
  match ob:
    case C.Cg.Out{+sb, +mrb, _, _, _, _, _}:
      (+hlb, (+hub, +hsb)) = hob
      +R = C.Cg.nat_max(mrb, 2n+nr)
      +hmb = VS.nat_max.le_l(mrb, 2n+nr)
      +h2R = VS.nat_max.le_r(mrb, 2n+nr)
      +hnrR = N.le_trans(nr, 2n+nr, R, N.le_add_l(2n, nr), h2R)
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      +hraR = VS.le_to_lt(ra, R, N.le_trans(1n+ra, 2n+nr, R, hra, h2R))
      +hrbR = VS.le_to_lt(rb, R, N.le_trans(1n+rb, 2n+nr, R, hrb, h2R))
      (hnrR,
       (VS.nat_max.lub(mrb, 2n+nr, hi, hub, h2hi),
        VS.ok.if(fs, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.tup())), Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0))),
          Mc.M.do([Mc.M.set(ra, Mc.M.f(2n, Mc.M.g(r))), Mc.M.set(rb, Mc.M.f(3n, Mc.M.g(r))), sb]),
          C.Cg.bail(ctx, owned), R, 0n,
          P.and.both(V.ok.expr.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.tup())), R),
            V.ok.expr.in(True{}, Mc.M.ne(Mc.M.q(Mc.M.g(r)), Mc.M.c(0)), R),
            VS.ok.e_tag_eq(Mc.M.g(r), R, hrR),
            P.and.both(V.ok.expr.in(True{}, Mc.M.q(Mc.M.g(r)), R), True{}, VS.ok.e_q(Mc.M.g(r), R, hrR), {==})),
          VS.ok.seq(fs, Mc.M.set(ra, Mc.M.f(2n, Mc.M.g(r))), Mc.M.do([Mc.M.set(rb, Mc.M.f(3n, Mc.M.g(r))), sb]), R, 2n,
            VS.ok.set(fs, ra, Mc.M.f(2n, Mc.M.g(r)), R, 2n, hraR, hrR),
            VS.ok.seq(fs, Mc.M.set(rb, Mc.M.f(3n, Mc.M.g(r))), Mc.M.do([sb]), R, 2n,
              VS.ok.set(fs, rb, Mc.M.f(3n, Mc.M.g(r)), R, 2n, hrbR, hrR),
              VS.ok.seq(fs, sb, Mc.M.nop(), R, 2n, VS.ok.stmt.lift(fs, sb, mrb, R, 2n, hmb, hsb), {==}))),
          VS.ok.bail(fs, ctx, owned, R, 1n, hd, N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, R, hk, hnrR),
            VS.ok.regs.mono(owned, nr, R, hnrR, hown)))))

def ok.out.bind_cell(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +q: Bk.Quan, +r: Nat, +owned: List<&2, Nat>, +nr: Nat, +hi: Nat, o: C.Cg.Out,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +ho: VS.OutOk(fs, nr, hi, o)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.bind_cell(k, q, r, owned, o)):
  match o:
    case C.Cg.Out{+sb, +mrb, _, _, _, _, _}:
      (+hlb, (+hub, +hsb)) = ho
      +need_d = U32.is_eq(Mc.Img.quan(q), 2)
      (hlb,
       (hub,
        VS.ok.pick_stmt(fs, need_d, Mc.M.if(Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, C.Cg.stuck(k, owned)), sb, mrb, 0n,
          VS.ok.if(fs, Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, C.Cg.stuck(k, owned), mrb, 0n,
            VS.ok.e_flag_clean(Mc.M.g(r), Mc.F.data(), mrb, VS.lt_mono(r, nr, mrb, hr, hlb)),
            VS.ok.stmt.lift(fs, sb, mrb, mrb, 2n, N.le_refl(mrb), hsb),
            VS.ok.stuck(fs, k, owned, mrb, 1n, hd, N.le_trans(7n+k, nr, mrb, hk, hlb), VS.ok.regs.mono(owned, nr, mrb, hlb, hown))),
          hsb)))

def ok.out.bind_nat(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +r: Nat, +sub: U32, +rn: Nat, +nr: Nat, +hi: Nat, o: C.Cg.Out,
  +hk: N.Le(7n+k, nr), +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hrn: N.Le(1n+rn, 1n+nr), +h1hi: N.Le(1n+nr, hi), +ho: VS.OutOk(fs, 1n+nr, hi, o)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.bind_nat(k, r, sub, rn, nr, o)):
  match o:
    case C.Cg.Out{+sb, +mrb, _, _, _, _, _}:
      (+hlb, (+hub, +hsb)) = ho
      +ta = C.Cg.r.ta(k)
      +R = C.Cg.nat_max(mrb, 1n+nr)
      +hmb = VS.nat_max.le_l(mrb, 1n+nr)
      +h1R = VS.nat_max.le_r(mrb, 1n+nr)
      +hnrR = N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), h1R)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +htaR = VS.ok.r_lt(4n, k, R, hkR, Unit{})
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      +hrnR = VS.le_to_lt(rn, R, N.le_trans(1n+rn, 1n+nr, R, hrn, h1R))
      (hnrR,
       (VS.nat_max.lub(mrb, 1n+nr, hi, hub, h1hi),
        VS.ok.seq(fs, Mc.M.set(ta, Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sub))),
          Mc.M.do([Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(rn, Mc.M.c(Mc.I.zero())),
            Mc.M.make(rn, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))), sb]), R, 0n,
          VS.ok.set(fs, ta, Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sub)), R, 0n, htaR, P.and.both(Nat.is_lt(r, R), True{}, hrR, {==})),
          VS.ok.seq(fs, Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(rn, Mc.M.c(Mc.I.zero())),
            Mc.M.make(rn, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0))), Mc.M.do([sb]), R, 0n,
            VS.ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(rn, Mc.M.c(Mc.I.zero())),
              Mc.M.make(rn, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0)), R, 0n,
              P.and.both(Nat.is_lt(ta, R), True{}, htaR, {==}),
              VS.ok.set(fs, rn, Mc.M.c(Mc.I.zero()), R, 2n, hrnR, {==}),
              VS.ok.make(fs, rn, Mc.M.c(Mc.M.h.nat()), Mc.M.g(ta), Mc.M.c(0), R, 1n, hrnR, {==}, htaR, {==})),
            VS.ok.seq(fs, sb, Mc.M.nop(), R, 0n, VS.ok.stmt.lift(fs, sb, mrb, R, 0n, hmb, hsb), {==})))))

def ok.out.bind_unit(
  +fs: List<&2, Cr.Cir.Func>, +ru: Nat, +nr: Nat, +hi: Nat, o: C.Cg.Out,
  +hru: N.Le(1n+ru, 1n+nr), +h1hi: N.Le(1n+nr, hi), +ho: VS.OutOk(fs, 1n+nr, hi, o)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.bind_unit(ru, nr, o)):
  match o:
    case C.Cg.Out{+sb, +mrb, _, _, _, _, _}:
      (+hlb, (+hub, +hsb)) = ho
      +R = C.Cg.nat_max(mrb, 1n+nr)
      +hmb = VS.nat_max.le_l(mrb, 1n+nr)
      +h1R = VS.nat_max.le_r(mrb, 1n+nr)
      (N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), h1R),
       (VS.nat_max.lub(mrb, 1n+nr, hi, hub, h1hi),
        VS.ok.seq(fs, Mc.M.set(ru, Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb, R, 0n,
          VS.ok.set(fs, ru, Mc.M.c(Mc.I.lab(Mc.N.unit())), R, 0n, VS.le_to_lt(ru, R, N.le_trans(1n+ru, 1n+nr, R, hru, h1R)), {==}),
          VS.ok.stmt.lift(fs, sb, mrb, R, 0n, hmb, hsb))))

def ok.out.bind_con_tail(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +q: Bk.Quan, +owned: List<&2, Nat>, +rt: Nat, +rn: Nat, +nr: Nat, +hi: Nat, o: C.Cg.Out,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hrt: {Nat.is_lt(rt, nr) == True{} : Bool}, +hrn: N.Le(1n+rn, 1n+nr), +h1hi: N.Le(1n+nr, hi),
  +ho: VS.OutOk(fs, 1n+nr, hi, o)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.bind_con_tail(k, q, owned, rt, rn, nr, o)):
  match o:
    case C.Cg.Out{+sb, +mrb, _, _, _, _, _}:
      (+hlb, (+hub, +hsb)) = ho
      +R = C.Cg.nat_max(mrb, 1n+nr)
      +hmb = VS.nat_max.le_l(mrb, 1n+nr)
      +h1R = VS.nat_max.le_r(mrb, 1n+nr)
      +hnrR = N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), h1R)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +hrtR = VS.lt_mono(rt, nr, R, hrt, hnrR)
      +hrnR = VS.le_to_lt(rn, R, N.le_trans(1n+rn, 1n+nr, R, hrn, h1R))
      +need_d = U32.is_eq(Mc.Img.quan(q), 2)
      +mk = Mc.M.do([
        Mc.M.inc(rt),
        Mc.M.make(rn, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
          Mc.M.and(Mc.M.f(0n, Mc.M.g(rt)), Mc.M.c(Mc.F.data()))),
          Mc.M.shl(Mc.M.fv(Mc.M.g(rt)), Mc.M.c(13))), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
        sb])
      +hmk : {V.ok.stmt.go(True{}, True{}, fs, mk, R, 0n) == True{} : Bool} =
        VS.ok.seq(fs, Mc.M.inc(rt),
          Mc.M.do([Mc.M.make(rn, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(rt)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(rt)), Mc.M.c(13))), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb]), R, 0n,
          VS.ok.inc(fs, rt, R, 0n, hrtR),
          VS.ok.seq(fs, Mc.M.make(rn, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(rt)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(rt)), Mc.M.c(13))), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), Mc.M.do([sb]), R, 0n,
            VS.ok.make(fs, rn, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
              Mc.M.and(Mc.M.f(0n, Mc.M.g(rt)), Mc.M.c(Mc.F.data()))),
              Mc.M.shl(Mc.M.fv(Mc.M.g(rt)), Mc.M.c(13))), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit())), R, 0n,
              hrnR, VS.ok.e_tup1_hdr(rt, R, hrtR), hrtR, {==}),
            VS.ok.seq(fs, sb, Mc.M.nop(), R, 0n, VS.ok.stmt.lift(fs, sb, mrb, R, 0n, hmb, hsb), {==})))
      (hnrR,
       (VS.nat_max.lub(mrb, 1n+nr, hi, hub, h1hi),
        VS.ok.pick_stmt(fs, need_d, Mc.M.if(Mc.M.flag(Mc.M.g(rt), Mc.F.data()), mk, C.Cg.stuck(k, owned)), mk, R, 0n,
          VS.ok.if(fs, Mc.M.flag(Mc.M.g(rt), Mc.F.data()), mk, C.Cg.stuck(k, owned), R, 0n,
            VS.ok.e_flag_clean(Mc.M.g(rt), Mc.F.data(), R, hrtR),
            VS.ok.stmt.lift(fs, mk, R, R, 2n, N.le_refl(R), hmk),
            VS.ok.stuck(fs, k, owned, R, 1n, hd, hkR, VS.ok.regs.mono(owned, nr, R, hnrR, hown))),
          hmk)))

def ok.out.bind_word(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +r: Nat, +sh: U32, +rn: Nat, +nr: Nat, +hi: Nat, o: C.Cg.Out,
  +hk: N.Le(7n+k, nr), +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hrn: N.Le(1n+rn, 1n+nr), +h1hi: N.Le(1n+nr, hi), +ho: VS.OutOk(fs, 1n+nr, hi, o)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.bind_word(k, r, sh, rn, nr, o)):
  match o:
    case C.Cg.Out{+sb, +mrb, _, _, _, _, _}:
      (+hlb, (+hub, +hsb)) = ho
      +ta = C.Cg.r.ta(k)
      +tb = C.Cg.r.tb(k)
      +R = C.Cg.nat_max(mrb, 1n+nr)
      +hmb = VS.nat_max.le_l(mrb, 1n+nr)
      +h1R = VS.nat_max.le_r(mrb, 1n+nr)
      +hnrR = N.le_trans(nr, 1n+nr, R, N.le_add_l(1n, nr), h1R)
      +hkR = N.le_trans(7n+k, nr, R, hk, hnrR)
      +htaR = VS.ok.r_lt(4n, k, R, hkR, Unit{})
      +htbR = VS.ok.r_lt(5n, k, R, hkR, Unit{})
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      +hrnR = VS.le_to_lt(rn, R, N.le_trans(1n+rn, 1n+nr, R, hrn, h1R))
      +s_if = Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(rn, Mc.M.c(Mc.I.wnil())),
        Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(rn, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
          Mc.M.make(rn, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb))))
      (hnrR,
       (VS.nat_max.lub(mrb, 1n+nr, hi, hub, h1hi),
        VS.ok.seq(fs, Mc.M.set(ta, Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sh))),
          Mc.M.do([Mc.M.set(tb, Mc.M.shr(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh))), s_if, sb]), R, 0n,
          VS.ok.set(fs, ta, Mc.M.sub(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(sh)), R, 0n, htaR, P.and.both(Nat.is_lt(r, R), True{}, hrR, {==})),
          VS.ok.seq(fs, Mc.M.set(tb, Mc.M.shr(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh))), Mc.M.do([s_if, sb]), R, 0n,
            VS.ok.set(fs, tb, Mc.M.shr(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(sh)), R, 0n, htbR, P.and.both(Nat.is_lt(r, R), True{}, hrR, {==})),
            VS.ok.seq(fs, s_if, Mc.M.do([sb]), R, 0n,
              VS.ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(0)), Mc.M.set(rn, Mc.M.c(Mc.I.wnil())),
                Mc.M.if(Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(rn, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
                  Mc.M.make(rn, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb))), R, 0n,
                P.and.both(Nat.is_lt(ta, R), True{}, htaR, {==}),
                VS.ok.set(fs, rn, Mc.M.c(Mc.I.wnil()), R, 2n, hrnR, {==}),
                VS.ok.if(fs, Mc.M.eq(Mc.M.g(ta), Mc.M.c(8)), Mc.M.set(rn, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb))),
                  Mc.M.make(rn, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb)), R, 1n,
                  P.and.both(Nat.is_lt(ta, R), True{}, htaR, {==}),
                  VS.ok.set(fs, rn, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(tb)), R, 3n, hrnR, htbR),
                  VS.ok.make(fs, rn, Mc.M.c(Mc.M.h.word()), Mc.M.g(ta), Mc.M.g(tb), R, 2n, hrnR, {==}, htaR, htbR))),
              VS.ok.seq(fs, sb, Mc.M.nop(), R, 0n, VS.ok.stmt.lift(fs, sb, mrb, R, 0n, hmb, hsb), {==}))))))

def ok.out.mat_cell(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +mid: U32, +nr: Nat, +hi: Nat,
  oh: C.Cg.Out, om: C.Cg.Out,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hoh: VS.OutOk(fs, nr, hi, oh), +hom: VS.OutOk(fs, nr, hi, om)
) -> VS.MOutOk(fs, nr, hi, C.Cg.out.mat_cell(ctx, owned, r, mid, oh, om)):
  match oh om:
    case C.Cg.Out{+sh, +mrh, _, _, _, _, _} C.Cg.Out{+sm, +mrm, _, _, _, _, _}:
      (+hlh, (+huh, +hsh)) = hoh
      (+hlm, (+hum, +hsm)) = hom
      +R = C.Cg.nat_max(mrh, mrm)
      +hmh = VS.nat_max.le_l(mrh, mrm)
      +hmm = VS.nat_max.le_r(mrh, mrm)
      +hnrR = N.le_trans(nr, mrh, R, hlh, hmh)
      +hrR = VS.lt_mono(r, nr, R, hr, hnrR)
      (hnrR,
       (VS.nat_max.lub(mrh, mrm, hi, huh, hum),
        VS.ok.if(fs, Mc.M.eq(Mc.M.tag(Mc.M.g(r)), Mc.M.c(Mc.T.lab())),
          Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(mid)), sh, sm),
          C.Cg.bail(ctx, owned), R, 0n,
          VS.ok.e_tag_eq(Mc.M.g(r), R, hrR),
          VS.ok.if(fs, Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(mid)), sh, sm, R, 2n,
            P.and.both(Nat.is_lt(r, R), True{}, hrR, {==}),
            VS.ok.stmt.lift(fs, sh, mrh, R, 4n, hmh, hsh),
            VS.ok.stmt.lift(fs, sm, mrm, R, 3n, hmm, hsm)),
          VS.ok.bail(fs, ctx, owned, R, 1n, hd, N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, R, hk, hnrR),
            VS.ok.regs.mono(owned, nr, R, hnrR, hown)))))

# Direct pattern-matching step helpers for Cg.tree (zero arrow closures)
# ----------------------------------------------------------------------

def ok.tbr.bool(
  +fs: List<&2, Cr.Cir.Func>, +lo: Nat, +hi: Nat, b: Bool,
  -on_t: Unit -> Maybe<&2, C.Cg.Out>, -on_f: Unit -> Maybe<&2, C.Cg.Out>,
  +ht: VS.MOutOk(fs, lo, hi, on_t(Unit{})), +hf: VS.MOutOk(fs, lo, hi, on_f(Unit{}))
) -> VS.MOutOk(fs, lo, hi, C.Cg.tbr.bool(b, on_t, on_f)):
  match b:
    case True{}:
      ht
    case False{}:
      hf

def ok.mat_chain.step(
  +fs: List<&2, Cr.Cir.Func>, +rlid: Nat, +aid: U32, +nr: Nat, +hi: Nat,
  mh: Maybe<&2, C.Cg.Out>, mm: Maybe<&2, C.Cg.Out>,
  +hrlid: N.Le(1n+rlid, nr),
  +hmh: VS.MOutOk(fs, nr, hi, mh), +hmm: VS.MOutOk(fs, nr, hi, mm)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mh, oh => C.Cg.bind_out(mm, om => C.Cg.out.if_eq(rlid, aid, oh, om)))):
  match mh mm:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oh} Some{om}:
      ok.out.if_eq(fs, rlid, aid, nr, hi, oh, om, hrlid, hmh, hmm)

def ok.bind_cell.step(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +q: Bk.Quan, +r: Nat, +owned: List<&2, Nat>, +nr: Nat, +hi: Nat,
  mo: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +hmo: VS.MOutOk(fs, nr, hi, mo)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mo, o => C.Cg.out.bind_cell(k, q, r, owned, o))):
  match mo:
    case None{}:
      Unit{}
    case Some{o}:
      ok.out.bind_cell(fs, k, q, r, owned, nr, hi, o, hd, hk, hown, hr, hmo)

def ok.bind_nat.step(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +r: Nat, +sub: U32, +nr: Nat, +hi: Nat,
  mo: Maybe<&2, C.Cg.Out>,
  +hk: N.Le(7n+k, nr), +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +h1hi: N.Le(1n+nr, hi),
  +hmo: VS.MOutOk(fs, 1n+nr, hi, mo)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mo, o => C.Cg.out.bind_nat(k, r, sub, nr, nr, o))):
  match mo:
    case None{}:
      Unit{}
    case Some{o}:
      ok.out.bind_nat(fs, k, r, sub, nr, nr, hi, o, hk, hr, N.le_refl(1n+nr), h1hi, hmo)

def ok.bind_unit.step(
  +fs: List<&2, Cr.Cir.Func>, +nr: Nat, +hi: Nat, mo: Maybe<&2, C.Cg.Out>,
  +h1hi: N.Le(1n+nr, hi), +hmo: VS.MOutOk(fs, 1n+nr, hi, mo)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mo, o => C.Cg.out.bind_unit(nr, nr, o))):
  match mo:
    case None{}:
      Unit{}
    case Some{o}:
      ok.out.bind_unit(fs, nr, nr, hi, o, N.le_refl(1n+nr), h1hi, hmo)

def ok.bind_con_tail.step(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +q: Bk.Quan, +owned: List<&2, Nat>, +rt: Nat, +nr: Nat, +hi: Nat,
  mo: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+k, nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hrt: {Nat.is_lt(rt, nr) == True{} : Bool}, +h1hi: N.Le(1n+nr, hi), +hmo: VS.MOutOk(fs, 1n+nr, hi, mo)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mo, o => C.Cg.out.bind_con_tail(k, q, owned, rt, nr, nr, o))):
  match mo:
    case None{}:
      Unit{}
    case Some{o}:
      ok.out.bind_con_tail(fs, k, q, owned, rt, nr, nr, hi, o, hd, hk, hown, hrt, N.le_refl(1n+nr), h1hi, hmo)

def ok.bind_word.step(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +r: Nat, +sh: U32, +nr: Nat, +hi: Nat,
  mo: Maybe<&2, C.Cg.Out>,
  +hk: N.Le(7n+k, nr), +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +h1hi: N.Le(1n+nr, hi),
  +hmo: VS.MOutOk(fs, 1n+nr, hi, mo)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mo, o => C.Cg.out.bind_word(k, r, sh, nr, nr, o))):
  match mo:
    case None{}:
      Unit{}
    case Some{o}:
      ok.out.bind_word(fs, k, r, sh, nr, nr, hi, o, hk, hr, N.le_refl(1n+nr), h1hi, hmo)

def ok.nat_sw.step(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, +hi: Nat,
  mao: Maybe<&2, C.Cg.ArmsOut>, mor: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hmao: MArmsOk(fs, nr, hi, mao), +hmor: VS.MOutOk(fs, nr, hi, mor)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_arms(mao, ao => C.Cg.bind_out(mor, or => C.Cg.out.nat_sw(ctx, owned, r, ao, or)))):
  match mao mor:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{ao} Some{or}:
      ok.out.nat_sw(fs, ctx, owned, r, nr, hi, ao, or, hd, hk, hown, hr, hmao, hmor)

def ok.prj_con.step(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, +hi: Nat,
  mtup: Maybe<&2, C.Cg.Out>, mc: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +h3hi: N.Le(3n+nr, hi),
  +hmtup: VS.MOutOk(fs, 3n+nr, hi, mtup), +hmc: VS.MOutOk(fs, 2n+nr, hi, mc)
) -> VS.MOutOk(fs, nr, hi,
  C.Cg.bind_out(mtup, otup =>
    +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
    C.Cg.bind_out(mc, oc => C.Cg.out.if_tag(r, Mc.T.con(), C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), ot)))):
  match mtup mc:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{+otup} Some{+oc}:
      +h2hi = N.le_trans(2n+nr, 3n+nr, hi, N.le_add_l(1n, 2n+nr), h3hi)
      +hot = ok.out.tup_mat(fs, ctx, owned, r, nr, 1n+nr, 2n+nr, nr, hi, otup, hd, hk, hown, hr,
        N.le_add_l(2n, 1n+nr), N.le_add_l(1n, 2n+nr), N.le_refl(3n+nr), h3hi, hmtup)
      +hoc = ok.out.con_wrap(fs, r, nr, 1n+nr, nr, hi, oc, hr, N.le_add_l(1n, 1n+nr), N.le_refl(2n+nr), h2hi, hmc)
      ok.out.if_tag(fs, r, Mc.T.con(), nr, hi, C.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc),
        C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup), hr, hoc, hot)

def ok.prj_word.step2(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, +hi: Nat,
  mtup: Maybe<&2, C.Cg.Out>, mn: Maybe<&2, C.Cg.Out>, mc: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +h3hi: N.Le(3n+nr, hi),
  +hmtup: VS.MOutOk(fs, 3n+nr, hi, mtup), +hmn: VS.MOutOk(fs, nr, hi, mn), +hmc: VS.MOutOk(fs, 1n+nr, hi, mc)
) -> VS.MOutOk(fs, nr, hi,
  C.Cg.bind_out(mtup, otup =>
    +ot = C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)
    C.Cg.bind_out(mn, on => C.Cg.bind_out(mc, oc =>
      C.Cg.bind_out(C.Cg.out.word_wrap(r, nr, nr, on, oc), ow => C.Cg.out.if_tag(r, Mc.T.word(), ow, ot)))))):
  match mtup mn mc:
    case None{} _ _:
      Unit{}
    case Some{_} None{} _:
      Unit{}
    case Some{_} Some{_} None{}:
      Unit{}
    case Some{+otup} Some{C.Cg.Out{+sn, +mrn, +dpn, +cfn, +uen, +uln, +hntn}} Some{C.Cg.Out{+sc, +mrc, +dpc, +cfc, +uec, +ulc, +hntc}}:
      +h1hi = N.le_trans(1n+nr, 3n+nr, hi, N.le_add_l(2n, 1n+nr), h3hi)
      +hot = ok.out.tup_mat(fs, ctx, owned, r, nr, 1n+nr, 2n+nr, nr, hi, otup, hd, hk, hown, hr,
        N.le_add_l(2n, 1n+nr), N.le_add_l(1n, 2n+nr), N.le_refl(3n+nr), h3hi, hmtup)
      +on : C.Cg.Out = C.Cg.Out{sn, mrn, dpn, cfn, uen, uln, hntn}
      +oc : C.Cg.Out = C.Cg.Out{sc, mrc, dpc, cfc, uec, ulc, hntc}
      +how = ok.out.word_wrap(fs, r, nr, nr, hi, on, oc, hr, N.le_refl(1n+nr), h1hi, hmn, hmc)
      +sb = Mc.M.do([Mc.M.set(nr, Mc.M.pick(Mc.M.and(Mc.M.f(3n, Mc.M.g(r)), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))), sc])
      +ow : C.Cg.Out = C.Cg.Out{Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(r)), Mc.M.c(0)), sn, sb),
        C.Cg.nat_max(mrn, C.Cg.nat_max(mrc, 1n+nr)), U32.max(dpn, dpc), cfn || cfc, uen || uec, uln || ulc, hntn || hntc}
      ok.out.if_tag(fs, r, Mc.T.word(), nr, hi, ow,
        C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup), hr, how, hot)

def ok.prj_tup.step(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, +hi: Nat,
  mtup: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +h3hi: N.Le(3n+nr, hi),
  +hmtup: VS.MOutOk(fs, 3n+nr, hi, mtup)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mtup, otup => Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)})):
  match mtup:
    case None{}:
      Unit{}
    case Some{otup}:
      ok.out.tup_mat(fs, ctx, owned, r, nr, 1n+nr, 2n+nr, nr, hi, otup, hd, hk, hown, hr,
        N.le_add_l(2n, 1n+nr), N.le_add_l(1n, 2n+nr), N.le_refl(3n+nr), h3hi, hmtup)

def ok.prj_plain.step(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +nr: Nat, +hi: Nat,
  mb: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool}, +h2hi: N.Le(2n+nr, hi),
  +hmb: VS.MOutOk(fs, 2n+nr, hi, mb)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mb, ob => C.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))):
  match mb:
    case None{}:
      Unit{}
    case Some{ob}:
      ok.out.plain_prj(fs, ctx, owned, r, nr, 1n+nr, nr, hi, ob, hd, hk, hown, hr,
        N.le_add_l(1n, 1n+nr), N.le_refl(2n+nr), h2hi, hmb)

def ok.mat_cell.step(
  +fs: List<&2, Cr.Cir.Func>, +ctx: C.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +mid: U32, +nr: Nat, +hi: Nat,
  mh: Maybe<&2, C.Cg.Out>, mm: Maybe<&2, C.Cg.Out>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hmh: VS.MOutOk(fs, nr, hi, mh), +hmm: VS.MOutOk(fs, nr, hi, mm)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(mh, oh => C.Cg.bind_out(mm, om => C.Cg.out.mat_cell(ctx, owned, r, mid, oh, om)))):
  match mh mm:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oh} Some{om}:
      ok.out.mat_cell(fs, ctx, owned, r, mid, nr, hi, oh, om, hd, hk, hown, hr, hmh, hmm)

def ok.seq_bounded.step(
  +fs: List<&2, Cr.Cir.Func>, +k: Nat, +nr: Nat, +hi: Nat, ma: Maybe<&2, C.Cg.Out>, mb: Maybe<&2, C.Cg.Out>,
  +hk: N.Le(7n+k, nr), +hma: VS.MOutOk(fs, nr, hi, ma), +hmb: VS.MOutOk(fs, nr, hi, mb)
) -> VS.MOutOk(fs, nr, hi, C.Cg.bind_out(ma, oa => C.Cg.bind_out(mb, ob => C.Cg.out.seq_bounded(k, oa, ob)))):
  match ma mb:
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}
    case Some{oa} Some{ob}:
      VS.ok.out.seq_bounded(fs, k, nr, hi, oa, ob, hk, hma, hmb)

# Projection helpers for zero-closure matching in ok.tree
# -------------------------------------------------------

def nm.arms(m: Maybe<&2, C.Cg.NatMatch>) -> List<&2, Bk.Term>:
  match m:
    case None{}:
      Nil{}
    case Some{C.Cg.NatMatch{arms, _, _}}:
      arms

def nm.rest(m: Maybe<&2, C.Cg.NatMatch>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{C.Cg.NatMatch{_, rest, _}}:
      rest

def nm.cnt(m: Maybe<&2, C.Cg.NatMatch>) -> U32:
  match m:
    case None{}:
      0
    case Some{C.Cg.NatMatch{_, _, cnt}}:
      cnt

def mats.arms(ms: C.Cg.Mats) -> List<&2, C.Cg.MatArm>:
  match ms:
    case C.Cg.Mats{arms, _}:
      arms

def mats.miss(ms: C.Cg.Mats) -> Bk.Term:
  match ms:
    case C.Cg.Mats{_, miss}:
      miss

def maybe_term(m: Maybe<&2, Bk.Term>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Rfl{}
    case Some{t}:
      t

def maybe_prj_body(m: Maybe<&2, Bk.Term>) -> Bk.Term:
  match m:
    case Some{Bk.Term.Prj{b}}:
      b
    case _:
      Bk.Term.Rfl{}

def env_or_zero(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{r}:
      r

def env_or_zero.lt(m: Maybe<&2, Nat>, +env: List<&2, Nat>, +vi: Nat, +k: Nat, +nr: Nat,
  +hk: N.Le(7n+k, nr), +henv: {V.ok.regs(env, nr) == True{} : Bool},
  +em: {C.Cg.env.get(env, vi) == m : Maybe<&2, Nat>}
) -> {Nat.is_lt(env_or_zero(m), nr) == True{} : Bool}:
  match m:
    case None{}:
      VS.le_to_lt(0n, nr, N.le_trans(1n, 7n+k, nr, N.le_add_r(1n, 6n+k), hk))
    case Some{+r}:
      VS.env_get.lt(env, vi, nr, r, henv, em)

def pick_lt_nr(b: Bool, +next_p: Nat, +k: Nat, +nr: Nat,
  +hk: N.Le(7n+k, nr), +eb: {Nat.is_lt(next_p, k) == b : Bool}
) -> {Nat.is_lt(Bool.pick(Nat, b, next_p, 0n), nr) == True{} : Bool}:
  match b:
    case True{}:
      VS.lt_mono(next_p, k, nr, eb, N.le_trans(k, 7n+k, nr, N.le_add_l(7n, k), hk))
    case False{}:
      VS.le_to_lt(0n, nr, N.le_trans(1n, 7n+k, nr, N.le_add_r(1n, 6n+k), hk))

def ok.prj_con_word.fb(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +arms: List<&2, C.Cg.MatArm>, +miss: Bk.Term,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hmt0: VS.MOutOk(fs, 3n+nr, tree_hi(3n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
    Some{C.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)})):
  +hi = tree_hi(nr, 1n+f)
  +hm0 = VS.mout_ok.weaken(fs, 3n+nr, 3n+nr, tree_hi(3n+nr, f), hi,
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), N.le_refl(3n+nr), le_tree_3(nr, f), hmt0)
  ok.prj_tup.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), hd, hk, hown, hr, le_nr3_tree(nr, f), hm0)

def ok.prj_con_word.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +arms: List<&2, C.Cg.MatArm>, +miss: Bk.Term,
  mc: Maybe<&2, Bk.Term>, mwn: Maybe<&2, Bk.Term>, mwc: Maybe<&2, Bk.Term>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hmt1: VS.MOutOk(fs, 3n+nr, tree_hi(3n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss}))),
  +hmt2: VS.MOutOk(fs, 3n+nr, tree_hi(3n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss}))),
  +hmt0: VS.MOutOk(fs, 3n+nr, tree_hi(3n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss}))),
  +hcon: VS.MOutOk(fs, 2n+nr, tree_hi(2n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{maybe_term(mc)}))),
  +hwn: VS.MOutOk(fs, nr, tree_hi(nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{maybe_term(mwn)}))),
  +hwc: VS.MOutOk(fs, 1n+nr, tree_hi(1n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{maybe_prj_body(mwc)})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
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
      +hi = tree_hi(nr, 1n+f)
      +hm1 = VS.mout_ok.weaken(fs, 3n+nr, 3n+nr, tree_hi(3n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), N.le_refl(3n+nr), le_tree_3(nr, f), hmt1)
      +hc1 = VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})), N.le_refl(2n+nr), le_tree_2(nr, f), hcon)
      ok.prj_con.step(fs, ctx, owned, r, nr, hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{bcon})),
        hd, hk, hown, hr, le_nr3_tree(nr, f), hm1, hc1)
    case None{} Some{+bnil} Some{Bk.Term.Prj{+bcon2}}:
      +hi = tree_hi(nr, 1n+f)
      +hm2 = VS.mout_ok.weaken(fs, 3n+nr, 3n+nr, tree_hi(3n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), N.le_refl(3n+nr), le_tree_3(nr, f), hmt2)
      +hn1 = VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})), N.le_refl(nr), le_tree_0(nr, f), hwn)
      +hc1 = VS.mout_ok.weaken(fs, 1n+nr, 1n+nr, tree_hi(1n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})), N.le_refl(1n+nr), le_tree_1(nr, f), hwc)
      ok.prj_word.step2(fs, ctx, owned, r, nr, hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{bnil})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{bcon2})),
        hd, hk, hown, hr, le_nr3_tree(nr, f), hm2, hn1, hc1)
    case None{} None{} _:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} None{}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Var{_}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Ref{_}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Ann{_, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Let{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Typ{_}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Min{_, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.All{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Lam{_, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.App{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Sig{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Tup{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Enu{_}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Lab{_}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Mat{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Efq{}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Eql{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Rfl{}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)
    case None{} Some{_} Some{Bk.Term.Rwt{_, _, _}}:
      ok.prj_con_word.fb(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss, hd, hk, hown, hr, hmt0)

def ok.prj_cell.is_mat(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, body: Bk.Term, ms: C.Cg.Mats,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +ems: {C.Cg.collect_mats(body, C.Cg.ctx.ids(ctx)) == ms : C.Cg.Mats},
  +hmt1: VS.MOutOk(fs, 3n+nr, tree_hi(3n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, mats.arms(ms), mats.miss(ms)}))),
  +hmt2: VS.MOutOk(fs, 3n+nr, tree_hi(3n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, mats.arms(ms), mats.miss(ms)}))),
  +hmt0: VS.MOutOk(fs, 3n+nr, tree_hi(3n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, mats.arms(ms), mats.miss(ms)}))),
  +hcon: VS.MOutOk(fs, 2n+nr, tree_hi(2n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{maybe_term(C.Cg.find_arm(mats.arms(ms), Mc.N.con()))}))),
  +hwn: VS.MOutOk(fs, nr, tree_hi(nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{maybe_term(C.Cg.find_arm(mats.arms(ms), Mc.N.wnil()))}))),
  +hwc: VS.MOutOk(fs, 1n+nr, tree_hi(1n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{maybe_prj_body(C.Cg.find_arm(mats.arms(ms), Mc.N.wcon()))}))),
  +hplain: VS.MOutOk(fs, 2n+nr, tree_hi(2n+nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{body})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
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
        VS.MOutOk(fs, nr, tree_hi(nr, 1n+f), C.Cg.tbr.mats(_, +a2 => +m2 =>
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
      ok.prj_con_word.go(fs, f, ctx, env, scruts, owned, next_p, nr, r, arms, miss,
        C.Cg.find_arm(arms, Mc.N.con()), C.Cg.find_arm(arms, Mc.N.wnil()), C.Cg.find_arm(arms, Mc.N.wcon()),
        hd, hk, hown, hr, hmt1, hmt2, hmt0, hcon, hwn, hwc)
    case Bk.Term.Var{+x} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Var{x}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Var{x}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Ref{+x} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Ref{x}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Ref{x}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Ann{+x, +y} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Ann{x, y}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Ann{x, y}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Let{+q, +v, +b} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Let{q, v, b}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Let{q, v, b}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Typ{+x} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Typ{x}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Typ{x}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Min{+x, +y} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Min{x, y}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Min{x, y}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.All{+q, +x, +y} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.All{q, x, y}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.All{q, x, y}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Lam{+q, +b} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Lam{q, b}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Lam{q, b}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.App{+q, +g, +x} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.App{q, g, x}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.App{q, g, x}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Sig{+q, +x, +y} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Sig{q, x, y}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Sig{q, x, y}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Tup{+q, +x, +y} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Tup{q, x, y}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Tup{q, x, y}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Prj{+h} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Prj{h}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Prj{h}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Enu{+xs} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Enu{xs}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Enu{xs}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Lab{+k} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Lab{k}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Lab{k}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Efq{} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Efq{}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Efq{}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Eql{+x, +y, +z} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Eql{x, y, z}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Eql{x, y, z}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Rfl{} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Rfl{}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Rfl{}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))
    case Bk.Term.Rwt{+e, +p, +b} _:
      +hi = tree_hi(nr, 1n+f)
      ok.prj_plain.step(fs, ctx, owned, r, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Rwt{e, p, b}})),
        hd, hk, hown, hr, le_nr2_tree(nr, f), VS.mout_ok.weaken(fs, 2n+nr, 2n+nr, tree_hi(2n+nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{Bk.Term.Rwt{e, p, b}})), N.le_refl(2n+nr), le_tree_2(nr, f), hplain))

def ok.prj_cell.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +r: Nat, +body: Bk.Term,
  mnat: Maybe<&2, C.Cg.NatMatch>,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hr: {Nat.is_lt(r, nr) == True{} : Bool},
  +hnarms: MArmsOk(fs, nr, tree_hi(nr, f), C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{nm.arms(mnat)}))),
  +hnrest: VS.MOutOk(fs, nr, tree_hi(nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, nm.cnt(mnat)}, C.Cg.push_units(U32.to_nat(nm.cnt(mnat)), scruts)}, owned, next_p, nr, C.Cg.TTask.tree{nm.rest(mnat)}))),
  +hother: VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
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
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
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
      +hi = tree_hi(nr, 1n+f)
      +h0 = le_tree_0(nr, f)
      ok.nat_sw.step(fs, ctx, owned, r, nr, hi,
        C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{arms})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, cnt}, C.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, C.Cg.TTask.tree{rest})),
        hd, hk, hown, hr,
        marms_ok.weaken_hi(fs, nr, tree_hi(nr, f), hi, C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{arms})), h0, hnarms),
        VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, cnt}, C.Cg.push_units(U32.to_nat(cnt), scruts)}, owned, next_p, nr, C.Cg.TTask.tree{rest})), N.le_refl(nr), h0, hnrest))

def ok.lam_nil.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>,
  +next_p: Nat, +nr: Nat, +q: Bk.Quan, +body: Bk.Term, b: Bool,
  +hrec: VS.MOutOk(fs, nr, tree_hi(nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{Bool.pick(Nat, b, next_p, 0n)}, body})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tbr.bool(b, _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{next_p}, body})), _ => None{})):
  match b:
    case False{}:
      Unit{}
    case True{}:
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{next_p}, body})),
        N.le_refl(nr), le_tree_0(nr, f), hrec)

def ok.prj_nil.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>,
  +next_p: Nat, +nr: Nat, +body: Bk.Term, b: Bool,
  +hrec: VS.MOutOk(fs, nr, tree_hi(nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{Bool.pick(Nat, b, next_p, 0n)}, body})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tbr.bool(b, _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{next_p}, body})), _ => None{})):
  match b:
    case False{}:
      Unit{}
    case True{}:
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{next_p}, body})),
        N.le_refl(nr), le_tree_0(nr, f), hrec)

def scrut.head(scruts: List<&2, C.Cg.Scrut>) -> C.Cg.Scrut:
  match scruts:
    case Nil{}:
      C.Cg.Scrut.unit{}
    case Con{s, _}:
      s

def scrut.tail(scruts: List<&2, C.Cg.Scrut>) -> List<&2, C.Cg.Scrut>:
  match scruts:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def scrut.head.lt(
  scruts: List<&2, C.Cg.Scrut>, +nr: Nat, +h: {S.Scruts.lt(scruts, nr) == True{} : Bool}
) -> {S.Scrut.lt(scrut.head(scruts), nr) == True{} : Bool}:
  match scruts:
    case Nil{}:
      {==}
    case Con{s, rest}:
      P.and.l(S.Scrut.lt(s, nr), S.Scruts.lt(rest, nr), h)

def scrut.tail.lt(
  scruts: List<&2, C.Cg.Scrut>, +nr: Nat, +h: {S.Scruts.lt(scruts, nr) == True{} : Bool}
) -> {S.Scruts.lt(scrut.tail(scruts), nr) == True{} : Bool}:
  match scruts:
    case Nil{}:
      {==}
    case Con{s, rest}:
      P.and.r(S.Scrut.lt(s, nr), S.Scruts.lt(rest, nr), h)

def ok.tree.lam.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +q: Bk.Quan, +body: Bk.Term,
  +hnil: VS.MOutOk(fs, nr, tree_hi(nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{Bool.pick(Nat, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), next_p, 0n)}, body}))),
  +hcon: VS.MOutOk(fs, nr, tree_hi(nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.bind{q, scrut.head(scruts), body})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tres.out(C.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{Bk.Term.Lam{q, body}}))):
  match scruts:
    case Nil{}:
      ok.lam_nil.go(fs, f, ctx, env, owned, next_p, nr, q, body, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), hnil)
    case Con{+s, +rest}:
      ok.tbr.bool(fs, nr, tree_hi(nr, 1n+f), El.Quan.live(q),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.bind{q, s, body})), _ => None{},
        VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
          C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.bind{q, s, body})), N.le_refl(nr), le_tree_0(nr, f), hcon),
        Unit{})

def ok.tree.prj.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +body: Bk.Term,
  +hnil: VS.MOutOk(fs, nr, tree_hi(nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{Bool.pick(Nat, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), next_p, 0n)}, body}))),
  +hcon: VS.MOutOk(fs, nr, tree_hi(nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.prj{scrut.head(scruts), body})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tres.out(C.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{Bk.Term.Prj{body}}))):
  match scruts:
    case Nil{}:
      ok.prj_nil.go(fs, f, ctx, env, owned, next_p, nr, body, Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)), hnil)
    case Con{+s, +rest}:
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.prj{s, body})), N.le_refl(nr), le_tree_0(nr, f), hcon)

def ok.tree.mat.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +mk: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +hd: VS.HasDec(fs), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr), +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hscr: {S.Scruts.lt(scruts, nr) == True{} : Bool},
  +hh: VS.MOutOk(fs, nr, tree_hi(nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.tree{h}))),
  +hm: VS.MOutOk(fs, nr, tree_hi(nr, f), C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{m})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tres.out(C.Cg.tree(1n+f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{Bk.Term.Mat{mk, h, m}}))):
  match scruts:
    case Nil{}:
      Unit{}
    case Con{C.Cg.Scrut.unit{}, +rest}:
      +mid = Mc.Img.trie.find(C.Cg.ctx.ids(ctx), mk)
      +hi = tree_hi(nr, 1n+f)
      +h0 = le_tree_0(nr, f)
      ok.tbr.bool(fs, nr, hi, U32.is_eq(mid, Mc.N.unit()),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.tree{h})),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, rest}, owned, next_p, nr, C.Cg.TTask.tree{m})),
        VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.tree{h})), N.le_refl(nr), h0, hh),
        VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.unit{}, rest}, owned, next_p, nr, C.Cg.TTask.tree{m})), N.le_refl(nr), h0, hm))
    case Con{C.Cg.Scrut.cell{+r}, +rest}:
      +mid = Mc.Img.trie.find(C.Cg.ctx.ids(ctx), mk)
      +hi = tree_hi(nr, 1n+f)
      +h0 = le_tree_0(nr, f)
      +hr = P.and.l(Nat.is_lt(r, nr), S.Scruts.lt(rest, nr), hscr)
      ok.mat_cell.step(fs, ctx, owned, r, mid, nr, hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.tree{h})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, C.Cg.TTask.tree{m})),
        hd, hk, hown, hr,
        VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, rest, owned, next_p, nr, C.Cg.TTask.tree{h})), N.le_refl(nr), h0, hh),
        VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi, C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, C.Cg.TTask.tree{m})), N.le_refl(nr), h0, hm))
    case Con{C.Cg.Scrut.nat_rem{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, hd, hk, hown)))
    case Con{C.Cg.Scrut.con_tail{_}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, hd, hk, hown)))
    case Con{C.Cg.Scrut.con_pair{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, hd, hk, hown)))
    case Con{C.Cg.Scrut.word_tail{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, hd, hk, hown)))
    case Con{C.Cg.Scrut.word_val{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, hd, hk, hown)))

def ok.env_var.go(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +fn: Bk.Term, m: Maybe<&2, Nat>,
  +hrec: VS.MOutOk(fs, nr, tree_hi(nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{env_or_zero(m)}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tbr.env_var(m, rv => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn})))):
  match m:
    case None{}:
      Unit{}
    case Some{+rv}:
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn})),
        N.le_refl(nr), le_tree_0(nr, f), hrec)

def ok.leaf_expr(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +leaf: Bk.Term,
  +hctx: VS.CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +henv: {V.ok.regs(env, nr) == True{} : Bool}, +hown: {V.ok.regs(owned, nr) == True{} : Bool}
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tbr.bool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, C.Cg.ctx.arity(ctx)),
    _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, leaf, nr})),
    _ => None{})):
  +h1 = N.le_add_l(1n, nr)
  +he = VS.ok.expr(fs, 128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, leaf, nr}, hctx,
    N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1),
    VS.ok.regs.mono(env, nr, 1n+nr, h1, henv), VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown), N.le_refl(1n+nr))
  ok.tbr.bool(fs, nr, tree_hi(nr, 1n+f), List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, C.Cg.ctx.arity(ctx)),
    _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, leaf, nr})), _ => None{},
    VS.mout_ok.weaken(fs, 1n+nr, nr, Nat.add(1n+nr, Nat.double(128n)), tree_hi(nr, 1n+f),
      C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, leaf, nr})), h1, le_expr128_tree(nr, f), he),
    Unit{})

def ok.app_nonvar(
  +fs: List<&2, Cr.Cir.Func>, +f: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  +hctx: VS.CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +henv: {V.ok.regs(env, nr) == True{} : Bool}, +hown: {V.ok.regs(owned, nr) == True{} : Bool},
  +hfn: VS.MOutOk(fs, 1n+nr, tree_hi(1n+nr, f),
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})))
) -> VS.MOutOk(fs, nr, tree_hi(nr, 1n+f),
  C.Cg.tbr.bool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, C.Cg.ctx.arity(ctx)),
    _ => C.Cg.tbr.bool(El.Quan.live(aq) && C.Cg.takes_term(fn),
      _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})), oa =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})), ob =>
          C.Cg.out.seq_bounded(C.Cg.ctx.arity(ctx), oa, ob))),
      _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))),
    _ => None{})):
  +k = C.Cg.ctx.arity(ctx)
  +hi = tree_hi(nr, 1n+f)
  +h1 = N.le_add_l(1n, nr)
  +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
  +henv1 = VS.ok.regs.mono(env, nr, 1n+nr, h1, henv)
  +hown1 = VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)
  +hoa = VS.mout_ok.weaken(fs, 1n+nr, nr, Nat.add(1n+nr, Nat.double(128n)), hi,
    C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})), h1, le_expr128_tree(nr, f),
    VS.ok.expr(fs, 128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)))
  +hob = VS.mout_ok.weaken(fs, 1n+nr, nr, tree_hi(1n+nr, f), hi,
    C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})), h1, le_tree_1(nr, f), hfn)
  +happ = VS.mout_ok.weaken(fs, 1n+nr, nr, Nat.add(1n+nr, Nat.double(128n)), hi,
    C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})), h1, le_expr128_tree(nr, f),
    VS.ok.expr(fs, 128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)))
  ok.tbr.bool(fs, nr, hi, List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, k),
    _ => C.Cg.tbr.bool(El.Quan.live(aq) && C.Cg.takes_term(fn),
      _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})), oa =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})), ob =>
          C.Cg.out.seq_bounded(k, oa, ob))),
      _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))),
    _ => None{},
    ok.tbr.bool(fs, nr, hi, El.Quan.live(aq) && C.Cg.takes_term(fn),
      _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})), oa =>
        C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})), ob =>
          C.Cg.out.seq_bounded(k, oa, ob))),
      _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})),
      ok.seq_bounded.step(fs, k, nr, hi,
        C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, arg, nr})),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn})),
        hk, hoa, hob),
      happ),
    Unit{})

# Main theorem for Cg.tree (unified case-tree compiler)
# -----------------------------------------------------

def TTaskPre(task: C.Cg.TTask, nr: Nat) -> Data:
  match task:
    case C.Cg.TTask.tree{_}:
      Unit
    case C.Cg.TTask.nat_arms{_}:
      Unit
    case C.Cg.TTask.mat_chain{rlab, rpay, rlid, _, _, _}:
      Sigma<&2, &2, N.Le(1n+rlab, nr), _ => Sigma<&2, &2, N.Le(1n+rpay, nr), _ => N.Le(1n+rlid, nr)>>
    case C.Cg.TTask.bind{_, s, _}:
      {S.Scrut.lt(s, nr) == True{} : Bool}
    case C.Cg.TTask.prj{s, _}:
      {S.Scrut.lt(s, nr) == True{} : Bool}

def TResOk(+fs: List<&2, Cr.Cir.Func>, +nr: Nat, +fuel: Nat, task: C.Cg.TTask, res: C.Cg.TRes) -> Data:
  match task:
    case C.Cg.TTask.nat_arms{_}:
      MArmsOk(fs, nr, tree_hi(nr, fuel), C.Cg.tres.arms(res))
    case C.Cg.TTask.tree{_}:
      VS.MOutOk(fs, nr, tree_hi(nr, fuel), C.Cg.tres.out(res))
    case C.Cg.TTask.mat_chain{_, _, _, _, _, _}:
      VS.MOutOk(fs, nr, tree_hi(nr, fuel), C.Cg.tres.out(res))
    case C.Cg.TTask.bind{_, _, _}:
      VS.MOutOk(fs, nr, tree_hi(nr, fuel), C.Cg.tres.out(res))
    case C.Cg.TTask.prj{_, _}:
      VS.MOutOk(fs, nr, tree_hi(nr, fuel), C.Cg.tres.out(res))

def ok.tree(
  +fs: List<&2, Cr.Cir.Func>, +fuel: Nat, +ctx: C.Cg.Ctx, +env: List<&2, Nat>, +scruts: List<&2, C.Cg.Scrut>,
  +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +task: C.Cg.TTask,
  +hctx: VS.CtxOk(fs, ctx), +hk: N.Le(7n+C.Cg.ctx.arity(ctx), nr),
  +henv: {V.ok.regs(env, nr) == True{} : Bool}, +hscr: {S.Scruts.lt(scruts, nr) == True{} : Bool},
  +hown: {V.ok.regs(owned, nr) == True{} : Bool}, +hpre: TTaskPre(task, nr)
) -> TResOk(fs, nr, fuel, task, C.Cg.tree(fuel, ctx, env, scruts, owned, next_p, nr, task)):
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
    case 1n+f C.Cg.TTask.nat_arms{Nil{}}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), Unit{}))
    case 1n+f C.Cg.TTask.nat_arms{Con{+arm, +rest}}:
      +hi = tree_hi(nr, 1n+f)
      +h0 = le_tree_0(nr, f)
      +h1 = VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{arm})), N.le_refl(nr), h0,
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{arm}, hctx, hk, henv, hscr, hown, Unit{}))
      +h2 = marms_ok.weaken_hi(fs, nr, tree_hi(nr, f), hi,
        C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{rest})), h0,
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{rest}, hctx, hk, henv, hscr, hown, Unit{}))
      ok.arms_out.cons(fs, nr, hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{arm})),
        C.Cg.tres.arms(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{rest})), h1, h2)
    case 1n+f C.Cg.TTask.mat_chain{+rlab, +rpay, _, _, Nil{}, +miss}:
      (+hrlab, (+hrpay, _)) = hpre
      +hscr2 : {S.Scruts.lt(Con{C.Cg.Scrut.cell{rlab}, Con{C.Cg.Scrut.cell{rpay}, scruts}}, nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(rlab, nr), Nat.is_lt(rpay, nr) && S.Scruts.lt(scruts, nr),
          VS.le_to_lt(rlab, nr, hrlab), P.and.both(Nat.is_lt(rpay, nr), S.Scruts.lt(scruts, nr), VS.le_to_lt(rpay, nr, hrpay), hscr))
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rlab}, Con{C.Cg.Scrut.cell{rpay}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{miss})),
        N.le_refl(nr), le_tree_0(nr, f),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{rlab}, Con{C.Cg.Scrut.cell{rpay}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{miss},
          hctx, hk, henv, hscr2, hown, Unit{}))
    case 1n+f C.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Con{C.Cg.MatArm{+aid, +body}, +rest}, +miss}:
      (+hrlab, (+hrpay, +hrlid)) = hpre
      +hd = VS.ctx_ok.dec(fs, ctx, hctx)
      +hi = tree_hi(nr, 1n+f)
      +h0 = le_tree_0(nr, f)
      +is_skip = (U32.is_eq(sm, 1) && U32.is_eq(aid, Mc.N.con())) ||
        (U32.is_eq(sm, 2) && (U32.is_eq(aid, Mc.N.wnil()) || U32.is_eq(aid, Mc.N.wcon())))
      +hscr_b : {S.Scruts.lt(Con{C.Cg.Scrut.cell{rpay}, scruts}, nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(rpay, nr), S.Scruts.lt(scruts, nr), VS.le_to_lt(rpay, nr, hrpay), hscr)
      +hbail : VS.OutOk(fs, nr, hi, C.Cg.Out{C.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}) =
        (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, hd, hk, hown)))
      +hbody = VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{body})), N.le_refl(nr), h0,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{body}, hctx, hk, henv, hscr_b, hown, Unit{}))
      +hmh = ok.tbr.bool(fs, nr, hi, is_skip,
        _ => Some{C.Cg.Out{C.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}},
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{body})),
        hbail, hbody)
      +hmm = VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})), N.le_refl(nr), h0,
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss},
          hctx, hk, henv, hscr, hown, (hrlab, (hrpay, hrlid))))
      ok.mat_chain.step(fs, rlid, aid, nr, hi,
        C.Cg.tbr.bool(is_skip,
          _ => Some{C.Cg.Out{C.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}},
          _ => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{body}))),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})),
        hrlid, hmh, hmm)
    case 1n+f C.Cg.TTask.bind{+q, C.Cg.Scrut.cell{+r}, +body}:
      +hi = tree_hi(nr, 1n+f)
      +henv2 : {V.ok.regs(Con{r, env}, nr) == True{} : Bool} = P.and.both(Nat.is_lt(r, nr), V.ok.regs(env, nr), hpre, henv)
      +hmo = VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body})), N.le_refl(nr), le_tree_0(nr, f),
        ok.tree(fs, f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body}, hctx, hk, henv2, hscr, hown, Unit{}))
      ok.bind_cell.step(fs, C.Cg.ctx.arity(ctx), q, r, owned, nr, hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body})),
        VS.ctx_ok.dec(fs, ctx, hctx), hk, hown, hpre, hmo)
    case 1n+f C.Cg.TTask.bind{_, C.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      +k = C.Cg.ctx.arity(ctx)
      +hi = tree_hi(nr, 1n+f)
      +h1 = N.le_add_l(1n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +henv_r : {V.ok.regs(Con{r, env}, nr) == True{} : Bool} = P.and.both(Nat.is_lt(r, nr), V.ok.regs(env, nr), hpre, henv)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      +henv1 : {V.ok.regs(Con{nr, env}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(env, 1n+nr), hnr_lt, VS.ok.regs.mono(env, nr, 1n+nr, h1, henv))
      +hown1 : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown))
      +hscr1 = scruts.lt.mono(scruts, nr, 1n+nr, h1, hscr)
      +ht = VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body})), N.le_refl(nr), le_tree_0(nr, f),
        ok.tree(fs, f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body}, hctx, hk, henv_r, hscr, hown, Unit{}))
      +hf_o = VS.mout_ok.weaken(fs, 1n+nr, 1n+nr, tree_hi(1n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), N.le_refl(1n+nr), le_tree_1(nr, f),
        ok.tree(fs, f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body}, hctx, hk1, henv1, hscr1, hown1, Unit{}))
      ok.tbr.bool(fs, nr, hi, U32.is_zero(sub),
        _ => C.Cg.tres.out(C.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, C.Cg.TTask.tree{body})),
        _ => C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})),
          o => C.Cg.out.bind_nat(k, r, sub, nr, nr, o)),
        ht, ok.bind_nat.step(fs, k, r, sub, nr, hi,
          C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})),
          hk, hpre, le_nr1_tree(nr, f), hf_o))
    case 1n+f C.Cg.TTask.bind{_, C.Cg.Scrut.unit{}, +body}:
      +k = C.Cg.ctx.arity(ctx)
      +hi = tree_hi(nr, 1n+f)
      +h1 = N.le_add_l(1n, nr)
      +henv1 : {V.ok.regs(Con{nr, env}, 1n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(env, 1n+nr), VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr)), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv))
      +hmo = VS.mout_ok.weaken(fs, 1n+nr, 1n+nr, tree_hi(1n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, C.Cg.TTask.tree{body})), N.le_refl(1n+nr), le_tree_1(nr, f),
        ok.tree(fs, f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, C.Cg.TTask.tree{body}, hctx,
          N.le_trans(7n+k, nr, 1n+nr, hk, h1), henv1, scruts.lt.mono(scruts, nr, 1n+nr, h1, hscr), VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown), Unit{}))
      ok.bind_unit.step(fs, nr, hi, C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, C.Cg.TTask.tree{body})), le_nr1_tree(nr, f), hmo)
    case 1n+f C.Cg.TTask.bind{+q, C.Cg.Scrut.con_tail{+rt}, +body}:
      +k = C.Cg.ctx.arity(ctx)
      +hi = tree_hi(nr, 1n+f)
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      +henv1 : {V.ok.regs(Con{nr, env}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(env, 1n+nr), hnr_lt, VS.ok.regs.mono(env, nr, 1n+nr, h1, henv))
      +hown1 : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown))
      +hmo = VS.mout_ok.weaken(fs, 1n+nr, 1n+nr, tree_hi(1n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), N.le_refl(1n+nr), le_tree_1(nr, f),
        ok.tree(fs, f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body}, hctx,
          N.le_trans(7n+k, nr, 1n+nr, hk, h1), henv1, scruts.lt.mono(scruts, nr, 1n+nr, h1, hscr), hown1, Unit{}))
      ok.bind_con_tail.step(fs, k, q, owned, rt, nr, hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})),
        VS.ctx_ok.dec(fs, ctx, hctx), hk, hown, hpre, le_nr1_tree(nr, f), hmo)
    case 1n+f C.Cg.TTask.bind{_, C.Cg.Scrut.word_val{+r, +sh}, +body}:
      +k = C.Cg.ctx.arity(ctx)
      +hi = tree_hi(nr, 1n+f)
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      +henv1 : {V.ok.regs(Con{nr, env}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(env, 1n+nr), hnr_lt, VS.ok.regs.mono(env, nr, 1n+nr, h1, henv))
      +hown1 : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown))
      +hmo = VS.mout_ok.weaken(fs, 1n+nr, 1n+nr, tree_hi(1n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), N.le_refl(1n+nr), le_tree_1(nr, f),
        ok.tree(fs, f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body}, hctx,
          N.le_trans(7n+k, nr, 1n+nr, hk, h1), henv1, scruts.lt.mono(scruts, nr, 1n+nr, h1, hscr), hown1, Unit{}))
      ok.bind_word.step(fs, k, r, sh, nr, hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})),
        hk, hpre, le_nr1_tree(nr, f), hmo)
    case 1n+f C.Cg.TTask.bind{_, C.Cg.Scrut.word_tail{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, VS.ctx_ok.dec(fs, ctx, hctx), hk, hown)))
    case 1n+f C.Cg.TTask.bind{_, C.Cg.Scrut.con_pair{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, VS.ctx_ok.dec(fs, ctx, hctx), hk, hown)))
    case 1n+f C.Cg.TTask.prj{C.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      +hrh = P.and.l(Nat.is_lt(rh, nr), Nat.is_lt(rt, nr), hpre)
      +hrt = P.and.r(Nat.is_lt(rh, nr), Nat.is_lt(rt, nr), hpre)
      +hscr2 : {S.Scruts.lt(Con{C.Cg.Scrut.cell{rh}, Con{C.Cg.Scrut.con_tail{rt}, scruts}}, nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(rh, nr), Nat.is_lt(rt, nr) && S.Scruts.lt(scruts, nr), hrh, P.and.both(Nat.is_lt(rt, nr), S.Scruts.lt(scruts, nr), hrt, hscr))
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rh}, Con{C.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body})),
        N.le_refl(nr), le_tree_0(nr, f),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{rh}, Con{C.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body},
          hctx, hk, henv, hscr2, hown, Unit{}))
    case 1n+f C.Cg.TTask.prj{C.Cg.Scrut.con_tail{+rt}, +body}:
      +hscr2 : {S.Scruts.lt(Con{C.Cg.Scrut.cell{rt}, Con{C.Cg.Scrut.unit{}, scruts}}, nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(rt, nr), S.Scruts.lt(scruts, nr), hpre, hscr)
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rt}, Con{C.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body})),
        N.le_refl(nr), le_tree_0(nr, f),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{rt}, Con{C.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body},
          hctx, hk, henv, hscr2, hown, Unit{}))
    case 1n+f C.Cg.TTask.prj{C.Cg.Scrut.word_tail{+r, +sh}, +body}:
      +hscr2 : {S.Scruts.lt(Con{C.Cg.Scrut.word_val{r, sh}, Con{C.Cg.Scrut.unit{}, scruts}}, nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(r, nr), S.Scruts.lt(scruts, nr), hpre, hscr)
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.word_val{r, sh}, Con{C.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body})),
        N.le_refl(nr), le_tree_0(nr, f),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.word_val{r, sh}, Con{C.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, C.Cg.TTask.tree{body},
          hctx, hk, henv, hscr2, hown, Unit{}))
    case 1n+f C.Cg.TTask.prj{C.Cg.Scrut.cell{+r}, +body}:
      +hd = VS.ctx_ok.dec(fs, ctx, hctx)
      +k = C.Cg.ctx.arity(ctx)
      +mnat = C.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{})
      +ms = C.Cg.collect_mats(body, C.Cg.ctx.ids(ctx))
      +h1 = N.le_add_l(1n, nr)
      +h2 = N.le_add_l(2n, nr)
      +h3 = N.le_add_l(3n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +hk2 = N.le_trans(7n+k, nr, 2n+nr, hk, h2)
      +hk3 = N.le_trans(7n+k, nr, 3n+nr, hk, h3)
      +henv1 = VS.ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +henv2 = VS.ok.regs.mono(env, nr, 2n+nr, h2, henv)
      +henv3 = VS.ok.regs.mono(env, nr, 3n+nr, h3, henv)
      +hown1 = VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +hown2 = VS.ok.regs.mono(owned, nr, 2n+nr, h2, hown)
      +hown3 = VS.ok.regs.mono(owned, nr, 3n+nr, h3, hown)
      +hscr1 = scruts.lt.mono(scruts, nr, 1n+nr, h1, hscr)
      +hscr2 = scruts.lt.mono(scruts, nr, 2n+nr, h2, hscr)
      +hscr3 = scruts.lt.mono(scruts, nr, 3n+nr, h3, hscr)
      +hscr_nr : {S.Scruts.lt(Con{C.Cg.Scrut.nat_rem{r, nm.cnt(mnat)}, C.Cg.push_units(U32.to_nat(nm.cnt(mnat)), scruts)}, nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(r, nr), S.Scruts.lt(C.Cg.push_units(U32.to_nat(nm.cnt(mnat)), scruts), nr), hpre,
          push_units.lt(U32.to_nat(nm.cnt(mnat)), scruts, nr, hscr))
      +hscr_cp : {S.Scruts.lt(Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, 2n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 2n+nr) && Nat.is_lt(1n+nr, 2n+nr), S.Scruts.lt(scruts, 2n+nr),
          P.and.both(Nat.is_lt(nr, 2n+nr), Nat.is_lt(1n+nr, 2n+nr), VS.le_to_lt(nr, 2n+nr, N.le_add_l(1n, 1n+nr)), VS.le_to_lt(1n+nr, 2n+nr, N.le_refl(2n+nr))), hscr2)
      +hscr_wc : {S.Scruts.lt(Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, 1n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 1n+nr), Nat.is_lt(r, 1n+nr) && S.Scruts.lt(scruts, 1n+nr),
          VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr)), P.and.both(Nat.is_lt(r, 1n+nr), S.Scruts.lt(scruts, 1n+nr), VS.lt_mono(r, nr, 1n+nr, hpre, h1), hscr1))
      +hscr_pl : {S.Scruts.lt(Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, 2n+nr) == True{} : Bool} =
        P.and.both(Nat.is_lt(nr, 2n+nr), Nat.is_lt(1n+nr, 2n+nr) && S.Scruts.lt(scruts, 2n+nr),
          VS.le_to_lt(nr, 2n+nr, N.le_add_l(1n, 1n+nr)), P.and.both(Nat.is_lt(1n+nr, 2n+nr), S.Scruts.lt(scruts, 2n+nr), VS.le_to_lt(1n+nr, 2n+nr, N.le_refl(2n+nr)), hscr2))
      +hmc_pre : TTaskPre(C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, mats.arms(ms), mats.miss(ms)}, 3n+nr) =
        (N.le_add_l(2n, 1n+nr), (N.le_add_l(1n, 2n+nr), N.le_refl(3n+nr)))
      +hother = ok.prj_cell.is_mat(fs, f, ctx, env, scruts, owned, next_p, nr, r, body, ms, hd, hk, hown, hpre, {==},
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, mats.arms(ms), mats.miss(ms)}, hctx, hk3, henv3, hscr3, hown3, hmc_pre),
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, mats.arms(ms), mats.miss(ms)}, hctx, hk3, henv3, hscr3, hown3, hmc_pre),
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, 3n+nr, C.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, mats.arms(ms), mats.miss(ms)}, hctx, hk3, henv3, hscr3, hown3, hmc_pre),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, C.Cg.TTask.tree{maybe_term(C.Cg.find_arm(mats.arms(ms), Mc.N.con()))}, hctx, hk2, henv2, hscr_cp, hown2, Unit{}),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{maybe_term(C.Cg.find_arm(mats.arms(ms), Mc.N.wnil()))}, hctx, hk, henv, hscr, hown, Unit{}),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.word_tail{r, 1}, scruts}}, owned, next_p, 1n+nr, C.Cg.TTask.tree{maybe_prj_body(C.Cg.find_arm(mats.arms(ms), Mc.N.wcon()))}, hctx, hk1, henv1, hscr_wc, hown1, Unit{}),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Con{C.Cg.Scrut.cell{1n+nr}, scruts}}, owned, next_p, 2n+nr, C.Cg.TTask.tree{body}, hctx, hk2, henv2, hscr_pl, hown2, Unit{}))
      ok.prj_cell.go(fs, f, ctx, env, scruts, owned, next_p, nr, r, body, mnat, hd, hk, hown, hpre,
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.nat_arms{nm.arms(mnat)}, hctx, hk, henv, hscr, hown, Unit{}),
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.nat_rem{r, nm.cnt(mnat)}, C.Cg.push_units(U32.to_nat(nm.cnt(mnat)), scruts)}, owned, next_p, nr, C.Cg.TTask.tree{nm.rest(mnat)}, hctx, hk, henv, hscr_nr, hown, Unit{}),
        hother)
    case 1n+f C.Cg.TTask.prj{C.Cg.Scrut.nat_rem{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, VS.ctx_ok.dec(fs, ctx, hctx), hk, hown)))
    case 1n+f C.Cg.TTask.prj{C.Cg.Scrut.unit{}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, VS.ctx_ok.dec(fs, ctx, hctx), hk, hown)))
    case 1n+f C.Cg.TTask.prj{C.Cg.Scrut.word_val{_, _}, _}:
      (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.bail(fs, ctx, owned, nr, 0n, VS.ctx_ok.dec(fs, ctx, hctx), hk, hown)))
    case 1n+f C.Cg.TTask.tree{Bk.Term.Lam{+q, +body}}:
      +b = Nat.is_lt(next_p, C.Cg.ctx.arity(ctx))
      +r0 = Bool.pick(Nat, b, next_p, 0n)
      ok.tree.lam.go(fs, f, ctx, env, scruts, owned, next_p, nr, q, body,
        ok.tree(fs, f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.bind{q, C.Cg.Scrut.cell{r0}, body},
          hctx, hk, henv, {==}, hown, pick_lt_nr(b, next_p, C.Cg.ctx.arity(ctx), nr, hk, {==})),
        ok.tree(fs, f, ctx, env, scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.bind{q, scrut.head(scruts), body},
          hctx, hk, henv, scrut.tail.lt(scruts, nr, hscr), hown, scrut.head.lt(scruts, nr, hscr)))
    case 1n+f C.Cg.TTask.tree{Bk.Term.Prj{+body}}:
      +b = Nat.is_lt(next_p, C.Cg.ctx.arity(ctx))
      +r0 = Bool.pick(Nat, b, next_p, 0n)
      ok.tree.prj.go(fs, f, ctx, env, scruts, owned, next_p, nr, body,
        ok.tree(fs, f, ctx, env, Nil{}, owned, 1n+next_p, nr, C.Cg.TTask.prj{C.Cg.Scrut.cell{r0}, body},
          hctx, hk, henv, {==}, hown, pick_lt_nr(b, next_p, C.Cg.ctx.arity(ctx), nr, hk, {==})),
        ok.tree(fs, f, ctx, env, scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.prj{scrut.head(scruts), body},
          hctx, hk, henv, scrut.tail.lt(scruts, nr, hscr), hown, scrut.head.lt(scruts, nr, hscr)))
    case 1n+f C.Cg.TTask.tree{Bk.Term.Mat{+mk, +h, +m}}:
      ok.tree.mat.go(fs, f, ctx, env, scruts, owned, next_p, nr, mk, h, m,
        VS.ctx_ok.dec(fs, ctx, hctx), hk, hown, hscr,
        ok.tree(fs, f, ctx, env, scrut.tail(scruts), owned, next_p, nr, C.Cg.TTask.tree{h}, hctx, hk, henv, scrut.tail.lt(scruts, nr, hscr), hown, Unit{}),
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{m}, hctx, hk, henv, hscr, hown, Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.Efq{}}:
      ok.tbr.bool(fs, nr, tree_hi(nr, 1n+f), Bool.not(List.is_empty(&2, C.Cg.Scrut, scruts)) || Nat.is_lt(next_p, C.Cg.ctx.arity(ctx)),
        _ => Some{C.Cg.Out{C.Cg.stuck(C.Cg.ctx.arity(ctx), owned), nr, 0, True{}, False{}, False{}, False{}}},
        _ => None{},
        (N.le_refl(nr), (le_nr_tree(nr, 1n+f), VS.ok.stuck(fs, C.Cg.ctx.arity(ctx), owned, nr, 0n, VS.ctx_ok.dec(fs, ctx, hctx), hk, hown))),
        Unit{})
    case 1n+f C.Cg.TTask.tree{Bk.Term.Ann{+x, _}}:
      VS.mout_ok.weaken(fs, nr, nr, tree_hi(nr, f), tree_hi(nr, 1n+f),
        C.Cg.tres.out(C.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{x})), N.le_refl(nr), le_tree_0(nr, f),
        ok.tree(fs, f, ctx, env, scruts, owned, next_p, nr, C.Cg.TTask.tree{x}, hctx, hk, henv, hscr, hown, Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.Let{+q, +v, +body}}:
      +k = C.Cg.ctx.arity(ctx)
      +hi = tree_hi(nr, 1n+f)
      +h1 = N.le_add_l(1n, nr)
      +hk1 = N.le_trans(7n+k, nr, 1n+nr, hk, h1)
      +henv1 = VS.ok.regs.mono(env, nr, 1n+nr, h1, henv)
      +hown1 = VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      +henv_c : {V.ok.regs(Con{nr, env}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(env, 1n+nr), hnr_lt, henv1)
      +hown_c : {V.ok.regs(Con{nr, owned}, 1n+nr) == True{} : Bool} = P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, hown1)
      +hov = VS.mout_ok.weaken(fs, 1n+nr, 1n+nr, Nat.add(1n+nr, Nat.double(128n)), hi,
        C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})), N.le_refl(1n+nr), le_expr128_tree(nr, f),
        VS.ok.expr(fs, 128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr}, hctx, hk1, henv1, hown1, N.le_refl(1n+nr)))
      +hob = VS.mout_ok.weaken(fs, 1n+nr, 1n+nr, tree_hi(1n+nr, f), hi,
        C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), N.le_refl(1n+nr), le_tree_1(nr, f),
        ok.tree(fs, f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body}, hctx, hk1, henv_c,
          scruts.lt.mono(scruts, nr, 1n+nr, h1, hscr), hown_c, Unit{}))
      VS.ok.ebr.live(fs, nr, hi, El.Quan.live(q),
        _ => C.Cg.bind_out(C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})), ov =>
          C.Cg.bind_out(C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})), ob =>
            C.Cg.out.join_let(True{}, k, q, nr, owned, ov, ob))),
        VS.ok.expr.let_step(fs, True{}, k, q, owned, nr, hi,
          C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{False{}, v, nr})),
          C.Cg.tres.out(C.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{body})),
          VS.ctx_ok.dec(fs, ctx, hctx), hk, hown, hov, hob))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Var{+vi}}}:
      +k = C.Cg.ctx.arity(ctx)
      +hi = tree_hi(nr, 1n+f)
      +m = C.Cg.env.get(env, vi)
      +r0 = env_or_zero(m)
      +hr0 = env_or_zero.lt(m, env, vi, k, nr, hk, henv, {==})
      +hscr_v : {S.Scruts.lt(Con{C.Cg.Scrut.cell{r0}, scruts}, nr) == True{} : Bool} = P.and.both(Nat.is_lt(r0, nr), S.Scruts.lt(scruts, nr), hr0, hscr)
      ok.tbr.bool(fs, nr, hi, C.Cg.app_takes(fn),
        _ => C.Cg.tbr.bool(El.Quan.live(aq),
          _ => C.Cg.tbr.env_var(m, rv => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn}))),
          _ => None{}),
        _ => C.Cg.tbr.bool(List.is_empty(&2, C.Cg.Scrut, scruts) && Nat.is_eq(next_p, k),
          _ => C.Cg.eres.out(C.Cg.expr(128n, ctx, env, owned, 1n+nr, C.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr})), _ => None{}),
        ok.tbr.bool(fs, nr, hi, El.Quan.live(aq),
          _ => C.Cg.tbr.env_var(m, rv => C.Cg.tres.out(C.Cg.tree(f, ctx, env, Con{C.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn}))),
          _ => None{},
          ok.env_var.go(fs, f, ctx, env, scruts, owned, next_p, nr, fn, m,
            ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{r0}, scruts}, owned, next_p, nr, C.Cg.TTask.tree{fn}, hctx, hk, henv, hscr_v, hown, Unit{})),
          Unit{}),
        ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, hctx, hk, henv, hown))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ref{x}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{x}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ann{x, y}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{x, y}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Let{q, v, b}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{q, v, b}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Typ{x}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{x}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Min{x, y}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{x, y}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.All{q, x, y}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{q, x, y}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lam{q, b}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{q, b}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.App{q, g, x}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{q, g, x}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Sig{q, x, y}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{q, x, y}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Tup{q, x, y}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{q, x, y}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Prj{h}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{h}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Enu{xs}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{xs}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lab{k}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{k}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Mat{k, h, m}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{k, h, m}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Efq{}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Eql{x, y, z}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{x, y, z}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rfl{}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rwt{e, p, b}}}:
      +h1 = N.le_add_l(1n, nr)
      +hnr_lt = VS.le_to_lt(nr, 1n+nr, N.le_refl(1n+nr))
      ok.app_nonvar(fs, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{e, p, b}, hctx, hk, henv, hown,
        ok.tree(fs, f, ctx, env, Con{C.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, C.Cg.TTask.tree{fn}, hctx,
          N.le_trans(7n+C.Cg.ctx.arity(ctx), nr, 1n+nr, hk, h1), VS.ok.regs.mono(env, nr, 1n+nr, h1, henv),
          P.and.both(Nat.is_lt(nr, 1n+nr), True{}, hnr_lt, {==}),
          P.and.both(Nat.is_lt(nr, 1n+nr), V.ok.regs(owned, 1n+nr), hnr_lt, VS.ok.regs.mono(owned, nr, 1n+nr, h1, hown)), Unit{}))
    case 1n+f C.Cg.TTask.tree{Bk.Term.Var{x}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Var{x}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Ref{x}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Ref{x}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Typ{x}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Typ{x}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Min{x, y}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Min{x, y}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.All{q, x, y}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.All{q, x, y}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Sig{q, x, y}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Sig{q, x, y}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Tup{q, x, y}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Tup{q, x, y}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Enu{xs}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Enu{xs}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Lab{k}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Lab{k}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Eql{x, y, z}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Eql{x, y, z}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Rfl{}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Rfl{}, hctx, hk, henv, hown)
    case 1n+f C.Cg.TTask.tree{Bk.Term.Rwt{e, p, b}}:
      ok.leaf_expr(fs, f, ctx, env, scruts, owned, next_p, nr, Bk.Term.Rwt{e, p, b}, hctx, hk, henv, hown)
