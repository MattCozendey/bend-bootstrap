import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as NO
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./store_bits.bend as SB
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_cx.bend as X
import ./conv.bend as Cv
import ./check_lam.bend as Lm
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/act.bend as At
import ../../../Shared/proofs/nat.bend as Znat
import ./eval_need.bend as Seval_n
import ./subst_join.bend as Ssubst_
import ./conv_run.bend as Sconv_r
import ./conv_fit.bend as Con
import ../conv.bend as Con2
import ./conv_ask.bend as Con3

# A type as a term
# ================

# the quantity q with the bit of a named variable
# ------------------------------------------------

type Bit<-q: U32> is Data:
  Bit{k: {S.Mask.keep(U32.or(q, 67108864)) == U32.or(q, 67108864) : U32}, n: K.Yes(S.Mask.named(U32.or(q, 67108864))), e: {Mg.Quan.of(U32.or(q, 67108864)) == Mg.Quan.of(q) : Bk.Quan}}

# Levels
# ------

def Low(-l: U32, -T: Bk.Term) -> Data:
  FT.Below(U32.to_nat(l), T)

# T is a body with the variable of its level put in, and R is what is found back
def back_is(+l: U32, +T0: Bk.Term, +K0: Bk.Term, +R0: Bk.Term, +k: Low(l, K0), +e: {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}, p: Su.Picked<T0, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), l, R0>) -> {R0 == K0 : Bk.Term}:
  match p:
    case Su.Picked{_, Su.Out.other{h}}:
      K.ff({R0 == K0 : Bk.Term}, (%h : {_ == True{} : Bool}; NO.eq.same(S.Ref.free(l))))
    case Su.Picked{_, Su.Out.more{h}}:
      K.ff({R0 == K0 : Bk.Term}, (%h : {_ == True{} : Bool}; (%Equal.sym(Bk.Term, T0, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))), e) : K.Yes(Mg.Term.below(_, 1n+U32.to_nat(l))); Fr.below_inst(K0, Fr.Term.free(U32.to_nat(l)), 1n+U32.to_nat(l), FT.below_more(U32.to_nat(l), K0, k), Fr.below_free(U32.to_nat(l))))))
    case Su.Picked{+e2, Su.Out.yes{h}}:
      %Equal.sym(Bk.Term, K0, At.Term.bound(Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))), U32.to_nat(l), 1n, 0n), Fr.undo(K0, U32.to_nat(l), k)) : {R0 == _ : Bk.Term}
      (%e : {R0 == At.Term.bound(_, U32.to_nat(l), 1n, 0n) : Bk.Term}; %e2 : {R0 == At.Term.bound(_, U32.to_nat(l), 1n, 0n) : Bk.Term}; Fr.undo(R0, U32.to_nat(l), h))

# What is still to do
# -------------------

def RealT(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -Y: Bk.Term) -> Data:
  St.Ran<c, w, m, r, X0 => Sl.Tight(X0), X0 => {X0 == Y : Bk.Term}>

type RealIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Real, -Y: Bk.Term> is Data:
  RealIs.done{t: U32, X0: Bk.Term, er: {r == Ch.Real.done{St.st(m), t} : Ch.Real}, pt: St.Is(c, w, t, X0), ol: St.Older(c, t), tt: Sl.Tight(X0), so: St.May<m, {X0 == Y : Bk.Term}>}
  RealIs.of{l: U32, y: Ch.Ex, Y2: Bk.Term, er: {r == Ch.Real.of{St.st(m), l, y} : Ch.Real}, py: B.ExIs(c, w, y, Y2), so: St.May<m, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>>}
  RealIs.fun{
    l: U32, q: U32, d: U32, k: Ch.Cod, D2: Bk.Term, K0: Bk.Term, er: {r == Ch.Real.fun{St.st(m), l, q, d, k} : Ch.Real}, hl: K.Yes(U32.is_lt(l, S.LEVELS())), hq: B.IsQuan(q),
    pd: St.Is(c, w, d, D2), td: Sl.Tight(D2), pk: B.CodIs(c, w, k, K0), so: St.May<m, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>>}

type RealGot<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Real, -Y: Bk.Term> is Data:
  RealGot{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, p: RealIs<c, w2, m2, r, Y>}

# The first step
# --------------

def start_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -Z: Bk.Term, -Y: Bk.Term, +l: U32, so: St.May<m, Su.Both<Low(l, Z), {Z == Y : Bk.Term}>>, p: RealT(c, w, m, r, Z)) -> RealGot<c, w, m, Ch.Real.is(r), Y>:
  match p:
    case St.Ran{w2, +m2, +t, +X0, er, ok, +la, pt, ol, tt, e}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : RealGot<c, w, m, Ch.Real.is(_), Y>
      RealGot{w2, m2, ok, la, RealIs.done{t, X0, {==}, pt, ol, tt,
        B.may_two(m2, Su.Both<Low(l, Z), {Z == Y : Bk.Term}>, {X0 == Z : Bk.Term}, {X0 == Y : Bk.Term}, a => b => {\{Su.Both: _ => e2 => (%e2 : {X0 == _ : Bk.Term}; b); \{}} : @a2: Su.Both<Low(l, Z), {Z == Y : Bk.Term}> -> {X0 == Y : Bk.Term}}(a), Sl.may_later(w, m, w2, m2, Su.Both<Low(l, Z), {Z == Y : Bk.Term}>, la, so), e)}}

def start_fun(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +l: U32, +q: U32, hq: B.IsQuan(q), +k: Ch.Cod, +D: Bk.Term, +K0: Bk.Term, pk: B.CodIs(c, w, k, K0), +Y: Bk.Term, +Y2: Bk.Term, +eY: {Y2 == Bk.Term.All{Mg.Quan.of(q), D, K0} : Bk.Term},
  so: St.May<m, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>>, p: RealT(c, w, m, r, D)
) -> RealGot<c, w, m, Ch.Real.dom(r, l, q, k), Y>:
  match p:
    case St.Ran{+w2, +m2, +d, +D2, er, +ok, +la, +pd, ol, +td, e}:
      -t1 = Ch.Real.dom.if(U32.is_lt(l, S.LEVELS()), St.st(m2), l, q, d, k)
      %Equal.sym(S.St & U32, r, (St.st(m2), d), er) : RealGot<c, w, m, Ch.Real.dom(_, l, q, k), Y>
      {\{RealGot: w22 => m23 => ok3 => l2 => p2 => RealGot{w22, m23, ok3, Sl.later_trans(w, m, w2, m2, w22, m23, la, l2), p2}; \{}} : @p3: RealGot<c, w2, m2, t1, Y> -> RealGot<c, w, m, t1, Y>}(By.bool.of(U32.is_lt(l, S.LEVELS()), b2 => RealGot<c, w2, m2, Ch.Real.dom.if(b2, St.st(m2), l, q, d, k), Y>, eb => RealGot{w2, m2, ok, Sl.later_refl(w2, m2), RealIs.fun{l, q, d, k, D2, K0, {==}, eb, hq, pd, td, B.cod_later(c, w, m, w2, m2, la, k, K0, pk), B.may_two(m2, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>, {D2 == D : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, a => b => {\{Su.Both: h => e2 => (+ey = eY; Su.Both{Lm.all_cod(U32.to_nat(l), Mg.Quan.of(q), D, K0, (%ey : Low(l, _); h)), %Equal.sym(Bk.Term, D2, D, b) : {Bk.Term.All{Mg.Quan.of(q), _, K0} == Y : Bk.Term} %ey : {_ == Y : Bk.Term} e2}); \{}} : @a2: Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}> -> Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>}(a), Sl.may_later(w, m, w2, m2, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>, la, so), e)}}, eb => {\{Sl.Halted: +m22 => e3 => ok2 => la2 => o => (%Equal.sym(S.St, S.St.halt(St.st(m2)), St.st(m22), e3) : RealGot<c, w2, m2, Ch.Real.done{_, d}, Y>; RealGot{w2, m22, ok2, la2, RealIs.done{d, D2, {==}, pd, ol, td, St.May.dead{o}}}); \{}} : @h2: Sl.Halted<c, w2, m2, S.St.halt(St.st(m2))> -> RealGot<c, w2, m2, Ch.Real.done{S.St.halt(St.st(m2)), d}, Y>}(Sl.halt(c, w2, m2, ok))))

def valued_inst(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +t: U32, +e: List<&2, U32>, -R0: Bk.Term, p: B.Valued<c, w, t, e, R0>) -> RealT(c, w, m, E.Inst.of(St.st(m), t, e), R0):
  match p:
    case B.Valued{+T0, +es, pt, pe, cv, eT}:
      %Equal.sym(Bk.Term, R0, Ev.Term.subst(T0, es, 0n), eT) : St.Ran<c, w, m, E.Inst.of(St.st(m), t, e), X2 => Sl.Tight(X2), X2 => {X2 == _ : Bk.Term}>
      Su.inst(c, w, m, ok, hc, t, e, T0, es, pt, pe, cv)

def start(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +l: U32, y: Ch.Ex, +Y2: Bk.Term, py: B.ExIs(c, w, y, Y2), +Y: Bk.Term, so: St.May<m, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>>) -> RealGot<c, w, m, Ch.Real.start(St.st(m), l, y), Y>:
  match y py:
    case Ch.Ex.ty{+t, +e} p:
      start_is(c, w, m, E.Inst.of(St.st(m), t, e), Y2, Y, l, so, valued_inst(c, w, m, ok, hc, t, e, Y2, p))
    case Ch.Ex.fun{+q, +d, +e, +k} B.FunIs{+D, +K0, hq, pd, pk, eY}:
      start_fun(c, w, m, E.Inst.of(St.st(m), d, e), l, q, hq, k, D, K0, pk, Y, Y2, eY, so, valued_inst(c, w, m, ok, hc, d, e, D, pd))

# The last step
# -------------

def loose_body(n: Nat, h: K.Yes(Nat.is_le(n, 1n))) -> {Nat.max(0n, Nat.sub(n, 1n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+n:
      K.ff({Nat.max(0n, Nat.sub(2n+n, 1n)) == 0n : Nat}, h)

def all_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: Bk.Quan, +D2: Bk.Term, +R0: Bk.Term, +K0: Bk.Term, -Y: Bk.Term, -l: U32, td: Sl.Tight(D2), hr: K.Yes(Nat.is_le(Mg.Term.loose(R0), 1n)),
  so: St.May<m, Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>>>, p: Sl.made(c, w, m, r, Bk.Term.All{q, D2, R0})) -> RealT(c, w, m, r, Y):
  match p:
    case St.Ran{w2, +m2, +x, +X0, er, ok, +la, px, ol, md, e}:
      St.Ran{w2, m2, x, X0, er, ok, la, px, ol, Seval_n.made_tight(X0, Bk.Term.All{q, D2, R0}, md, (%Equal.sym(Nat, Mg.Term.loose(D2), 0n, td) : {Nat.max(_, Nat.sub(Mg.Term.loose(R0), 1n)) == 0n : Nat}; loose_body(Mg.Term.loose(R0), hr))),
        B.may_two(m2, Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>>, {X0 == Bk.Term.All{q, D2, R0} : Bk.Term}, {X0 == Y : Bk.Term}, a => b => {\{Su.Both: e3 => \{Su.Both: _ => e2 => (%e2 : {X0 == _ : Bk.Term}; %e3 : {X0 == Bk.Term.All{q, D2, _} : Bk.Term}; b); \{}}; \{}} : @a2: Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>> -> {X0 == Y : Bk.Term}}(a),
          Sl.may_later(w, m, w2, m2, Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>>, la, so), e)}

def ran_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -r: S.St & U32, -Y: Bk.Term, p: RealT(c, w1, m1, r, Y)) -> RealT(c, w, m, r, Y):
  match p:
    case St.Ran{w2, m2, x, X0, er, ok, l2, px, ol, tt, e}:
      St.Ran{w2, m2, x, X0, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), px, ol, tt, e}

# the hard facts of a function type at the level l
type Fun<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, -q: U32, -d: U32, -D2: Bk.Term, -K0: Bk.Term, -Y: Bk.Term> is Data:
  Fun{hq: B.IsQuan(q), pd: St.Is(c, w, d, D2), td: Sl.Tight(D2), so: St.May<m, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>>}

def fun_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -l: U32, -q: U32, +d: U32, +D2: Bk.Term, -K0: Bk.Term, -Y: Bk.Term, u: Fun<c, w, m, l, q, d, D2, K0, Y>) -> Fun<c, w2, m2, l, q, d, D2, K0, Y>:
  match u:
    case Fun{hq, pd, td, so}:
      Fun{hq, Sl.is_later(c, w, m, w2, m2, la, d, D2, pd), td, Sl.may_later(w, m, w2, m2, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, la, so)}

def fun_all(
  -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +l: U32, +q: U32, +d: U32, +D2: Bk.Term, +K0: Bk.Term, +Y: Bk.Term, +T0: Bk.Term, so: St.May<m, {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>, u: Fun<c, w, m, l, q, d, D2, K0, Y>,
  -r: S.St & U32, p: St.Ran<c, w, m, r, R => K.Yes(Nat.is_le(Mg.Term.loose(R), 1n)), R => Su.Picked<T0, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), l, R>>
) -> RealT(c, w, m, Ch.Real.all(r, q, d), Y):
  match u p:
    case Fun{+hq, pd, td, sk} St.Ran{w2, +m2, +b, +R0, er, +ok, +la, pb, _, lo, e}:
      -t4 = S.Mk.two(St.st(m2), 17, U32.or(q, 67108864), d, b, 1)
      -t3 = Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l)))
      -t1: Bk.Term = Bk.Term.All{Mg.Quan.of(q), D2, K0}
      %Equal.sym(S.St & U32, r, (St.st(m2), b), er) : RealT(c, w, m, Ch.Real.all(_, q, d), Y)
      ran_from(c, w, m, w2, m2, la, t4, Y,
        all_is(c, w2, m2, t4, Mg.Quan.of(q), D2, R0, K0, Y, l, td, lo,
          B.may_two(m2, Su.Both<Su.Both<Low(l, K0), {t1 == Y : Bk.Term}>, {T0 == t3 : Bk.Term}>, Su.Picked<T0, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), l, R0>,
            Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {t1 == Y : Bk.Term}>>, a => p => {\{Su.Both: \{Su.Both: +k => e3 => e1 => Su.Both{back_is(l, T0, K0, R0, k, e1, p), Su.Both{k, e3}}; \{}}; \{}} : @a2: Su.Both<Su.Both<Low(l, K0), {t1 == Y : Bk.Term}>, {T0 == t3 : Bk.Term}> -> Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {t1 == Y : Bk.Term}>>}(a),
            Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<Low(l, K0), {t1 == Y : Bk.Term}>, {T0 == t3 : Bk.Term}>, la,
              B.may_two(m, Su.Both<Low(l, K0), {t1 == Y : Bk.Term}>, {T0 == t3 : Bk.Term}, Su.Both<Su.Both<Low(l, K0), {t1 == Y : Bk.Term}>, {T0 == t3 : Bk.Term}>,
                a => b => Su.Both{a, b}, sk, so)), e),
          {\{Bit: kq => nq => e4 => (%e4 : Sl.made(c, w2, m2, t4, Bk.Term.All{_, D2, R0}); Sl.mk_two(c, w2, m2, ok, 17n, U32.or(q, 67108864), d, b, D2, R0, {==}, kq, Sl.is_later(c, w, m, w2, m2, la, d, D2, pd), pb, Ssubst_.old(c, hc, d), Ssubst_.old(c, hc, b), (%Equal.sym(Bool, S.Mask.named(U32.or(q, 67108864)), True{}, nq) : K.Yes(Bool.or(_, Mg.Term.lacks(R0, 0n))); {==}))); \{}} : @t2: Bit<q> -> Sl.made(c, w2, m2, t4, Bk.Term.All{Mg.Quan.of(q), D2, R0})}({\{SB.Shape2: +b0 => +b1 => e2 => (%Equal.sym(U32, q, SB.w.of3(b0, b1), e2) : Bit<_>; {\{True: \{True: Bit{{==}, {==}, {==}}; \{False: Bit{{==}, {==}, {==}}; \{}}}; \{False: \{True: Bit{{==}, {==}, {==}}; \{False: Bit{{==}, {==}, {==}}; \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> Bit<SB.w.of3(b02, b12)>}(b0, b1)); \{}} : @s2: SB.Shape2<q> -> Bit<q>}(Cd.quan_shape(q, hq)))))

def fun_bind(
  -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +l: U32, hl: K.Yes(U32.is_lt(l, S.LEVELS())), +q: U32, +d: U32, +D2: Bk.Term, +K0: Bk.Term, +Y: Bk.Term, u: Fun<c, w, m, l, q, d, D2, K0, Y>,
  -r: S.St & U32, p: RealT(c, w, m, r, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))))
) -> RealT(c, w, m, Ch.Real.all(Ch.Real.bind(r, l), q, d), Y):
  match p:
    case St.Ran{w2, +m2, +t, +T0, er, +ok, +la, pt, _, tt, e}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : RealT(c, w, m, Ch.Real.all(Ch.Real.bind(_, l), q, d), Y)
      ran_from(c, w, m, w2, m2, la, Ch.Real.all(E.Pick.of(St.st(m2), t, S.Ref.free(l), l), q, d), Y,
        fun_all(c, hc, w2, m2, l, q, d, D2, K0, Y, T0, e, fun_later(c, w, m, w2, m2, la, l, q, d, D2, K0, Y, u), E.Pick.of(St.st(m2), t, S.Ref.free(l), l),
          Su.pick(c, w2, m2, ok, hc, t, S.Ref.free(l), l, T0, Fr.Term.free(U32.to_nat(l)), pt, tt, Sl.is_free(c, w2, l, X.room_most(l, hl)), {==})))

def Go(-c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @-r: Ch.Real -> @+Y: Bk.Term -> @u: RealIs<c, w, m, r, Y> -> @ok: St.Ok<c, w, m> -> RealT(c, w, m, Ch.Real.go(p, r), Y)

def go_cod(
  -c: St.Ctx, +hc: Su.Checks(c), -p: Nat, ih: Go(c, p), -w: Mg.Rows, -m: St.M, +l: U32, +hl: K.Yes(U32.is_lt(l, S.LEVELS())), +q: U32, +d: U32, +D2: Bk.Term, +K0: Bk.Term, +Y: Bk.Term, +u: Fun<c, w, m, l, q, d, D2, K0, Y>,
  -r: Ch.Want, g: Cd.Went<c, w, m, r, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l)))>
) -> RealT(c, w, m, Ch.Real.all(Ch.Real.bind(Ch.Real.go(p, Ch.Real.cod(r, l)), l), q, d), Y):
  match u g:
    case Fun{_, _, _, +so} Cd.Went{w2, +m2, +y2, +Y2, er, ok, +la, py, e}:
      -t3 = Ch.Real.go(p, Ch.Real.of{St.st(m2), U32.inc(l), y2})
      -t2: Bk.Term = Bk.Term.All{Mg.Quan.of(q), D2, K0}
      +t1 = Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l)))
      %Equal.sym(Ch.Want, r, Ch.Want{St.st(m2), y2}, er) : RealT(c, w, m, Ch.Real.all(Ch.Real.bind(Ch.Real.go(p, Ch.Real.cod(_, l)), l), q, d), Y)
      ran_from(c, w, m, w2, m2, la, Ch.Real.all(Ch.Real.bind(t3, l), q, d), Y,
        fun_bind(c, hc, w2, m2, l, hl, q, d, D2, K0, Y, fun_later(c, w, m, w2, m2, la, l, q, d, D2, K0, Y, u), t3,
          ih(w2, m2, Ch.Real.of{St.st(m2), U32.inc(l), y2}, t1,
            RealIs.of{U32.inc(l), y2, Y2, {==}, py,
              B.may_two(m2, Su.Both<Low(l, K0), {t2 == Y : Bk.Term}>, {Y2 == t1 : Bk.Term}, Su.Both<Low(U32.inc(l), Y2), {Y2 == t1 : Bk.Term}>,
                a => +b => {\{Su.Both: k => _ => Su.Both{(%Equal.sym(Bk.Term, Y2, t1, b) : Low(U32.inc(l), _); (%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), Znat.inc.to(l, 16777216, X.room_most(l, hl))) : FT.Below(_, t1); Fr.below_inst(K0, Fr.Term.free(U32.to_nat(l)), 1n+U32.to_nat(l), FT.below_more(U32.to_nat(l), K0, k), Fr.below_free(U32.to_nat(l))))), b}; \{}} : @a2: Su.Both<Low(l, K0), {t2 == Y : Bk.Term}> -> Su.Both<Low(U32.inc(l), Y2), {Y2 == t1 : Bk.Term}>}(a), Sl.may_later(w, m, w2, m2, Su.Both<Low(l, K0), {t2 == Y : Bk.Term}>, la, so), e)}, ok)))

def go_halt(-c: St.Ctx, hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, -s: S.St, -Y: Bk.Term, h: Sl.Halted<c, w, m, s>) -> RealT(c, w, m, (s, S.RFL()), Y):
  match h:
    case Sl.Halted{+m2, e, ok, la, o}:
      %Equal.sym(S.St, s, St.st(m2), e) : RealT(c, w, m, (_, S.RFL()), Y)
      St.Ran{w, m2, S.RFL(), Bk.Term.Rfl{}, {==}, ok, la, Sl.is_rfl(c, w), Ssubst_.old(c, hc, S.RFL()), {==}, St.May.dead{o}}

def go(n: Nat, -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, -r: Ch.Real, +Y: Bk.Term, u: RealIs<c, w, m, r, Y>, +ok: St.Ok<c, w, m>) -> RealT(c, w, m, Ch.Real.go(n, r), Y):
  match n u:
    case 0n RealIs.done{t, X0, er, _, _, _, _}:
      %Equal.sym(Ch.Real, r, Ch.Real.done{St.st(m), t}, er) : RealT(c, w, m, Ch.Real.go(0n, _), Y)
      go_halt(c, hc, w, m, S.St.halt(St.st(m)), Y, Sl.halt(c, w, m, ok))
    case 0n RealIs.of{l, y, Y2, er, _, _}:
      %Equal.sym(Ch.Real, r, Ch.Real.of{St.st(m), l, y}, er) : RealT(c, w, m, Ch.Real.go(0n, _), Y)
      go_halt(c, hc, w, m, S.St.halt(St.st(m)), Y, Sl.halt(c, w, m, ok))
    case 0n RealIs.fun{l, q, d, k, D2, K0, er, _, _, _, _, _, _}:
      %Equal.sym(Ch.Real, r, Ch.Real.fun{St.st(m), l, q, d, k}, er) : RealT(c, w, m, Ch.Real.go(0n, _), Y)
      go_halt(c, hc, w, m, S.St.halt(St.st(m)), Y, Sl.halt(c, w, m, ok))
    case 1n+p RealIs.done{+t, +X0, er, pt, ol, tt, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.done{St.st(m), t}, er) : RealT(c, w, m, Ch.Real.go(1n+p, _), Y)
      St.Ran{w, m, t, X0, {==}, ok, Sl.later_refl(w, m), pt, ol, tt, so}
    case 1n+p RealIs.of{+l, +y, +Y2, er, py, so}:
      -t1 = Ch.Real.start(St.st(m), l, y)
      %Equal.sym(Ch.Real, r, Ch.Real.of{St.st(m), l, y}, er) : RealT(c, w, m, Ch.Real.go(1n+p, _), Y)
      {\{RealGot: w22 => +m22 => ok3 => la => u3 => ran_from(c, w, m, w22, m22, la, Ch.Real.go(p, t1), Y, go(p, c, hc, w22, m22, t1, Y, u3, ok3)); \{}} : @g2: RealGot<c, w, m, t1, Y> -> RealT(c, w, m, Ch.Real.go(p, t1), Y)}(start(c, w, m, ok, hc, l, y, Y2, py, Y, so))
    case 1n+p RealIs.fun{+l, +q, +d, +k, +D2, +K0, er, +hl, hq, pd, td, pk, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.fun{St.st(m), l, q, d, k}, er) : RealT(c, w, m, Ch.Real.go(1n+p, _), Y)
      go_cod(c, hc, p, w2 => m2 => r2 => Y3 => u2 => ok2 => go(p, c, hc, w2, m2, r2, Y3, u2, ok2), w, m, l, hl, q, d, D2, K0, Y, Fun{hq, pd, td, so}, Ch.Cod.of(St.st(m), k, S.Ref.free(l)),
        Cd.cod_go(c, hc, k, w, m, ok, K0, pk, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), Sl.is_free(c, w, l, X.room_most(l, hl)), {==}))

def real(-c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +y: Ch.Ex, +Y: Bk.Term, py: B.ExIs(c, w, y, Y), lo: St.May<m, FT.Below(U32.to_nat(l), Y)>) -> RealT(c, w, m, Ch.Real.term(St.st(m), l, y), Y):
  go(S.Steps.of(l), c, hc, w, m, Ch.Real.of{St.st(m), l, y}, Y,
    RealIs.of{l, y, Y, {==}, py, Ssubst_.may_one(m, FT.Below(U32.to_nat(l), Y), Su.Both<Low(l, Y), {Y == Y : Bk.Term}>, h => Su.Both{h, {==}}, lo)}, ok)

def low_eq(-l: U32, -X0: Bk.Term, -D: Bk.Term, h: Low(l, D), e: {X0 == D : Bk.Term}) -> Low(l, X0):
  %Equal.sym(Bk.Term, X0, D, e) : Low(l, _)
  h

def if_map(-b: Bool, -P0: Data, -Q0: Data, f: P0 -> Q0, x: St.If<b, P0>) -> St.If<b, Q0>:
  match x:
    case St.If.no{_}:
      x
    case St.If.yes{x}:
      St.If.yes{f(x)}

def fits_t(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +l: U32, +u: U32, +X0: Bk.Term, pu: St.Is(c, w, u, X0), tu: Sl.Tight(X0), +D: Bk.Term, +Y: Bk.Term, +e1: St.May<m, {X0 == D : Bk.Term}>, +lD: St.May<m, Low(l, D)>, +lY: St.May<m, Low(l, Y)>, -r: S.St & U32,
  p: RealT(c, w, m, r, Y)
) -> St.Said<c, w, m, Ch.Fits.t(r, l, u), TD.FitsD<St.Ctx.ds(c), D, Y>>:
  match p:
    case St.Ran{w2, +m2, +t, +Y0, er, +ok, +la, pt, _, tt, +e2}:
      -t1 = Ch.Fits.t((St.st(m2), t), l, u)
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : St.Said<c, w, m, Ch.Fits.t(_, l, u), TD.FitsD<St.Ctx.ds(c), D, Y>>
      Sconv_r.said_from(c, w, m, w2, m2, la, t1, TD.FitsD<St.Ctx.ds(c), D, Y>, {\{St.Said: w22 => m22 => +b2 => er2 => ok2 => +la2 => x => St.Said{w22, m22, b2, er2, ok2, la2, if_map(b2, St.May<m22, TD.FitsD<St.Ctx.ds(c), X0, Y0>>, St.May<m22, TD.FitsD<St.Ctx.ds(c), D, Y>>, p2 => B.may_two(m22, Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>, TD.FitsD<St.Ctx.ds(c), X0, Y0>, TD.FitsD<St.Ctx.ds(c), D, Y>, a3 => p2 => {\{Su.Both: e12 => e22 => (%e12 : TD.FitsD<St.Ctx.ds(c), _, Y>; %e22 : TD.FitsD<St.Ctx.ds(c), X0, _>; p2); \{}} : @a2: Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}> -> TD.FitsD<St.Ctx.ds(c), D, Y>}(a3), Sl.may_later(w2, m2, w22, m22, Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>, la2, B.may_two(m2, {X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}, Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>, a => b => Su.Both{a, b}, Sl.may_later(w, m, w2, m2, {X0 == D : Bk.Term}, la, e1), e2)), p2), x)}; \{}} : @p3: St.Said<c, w2, m2, t1, TD.FitsD<St.Ctx.ds(c), X0, Y0>> -> St.Said<c, w2, m2, t1, TD.FitsD<St.Ctx.ds(c), D, Y>>}(Con.run(S.Steps.of(u), c, w2, m2, ok, hc, ba, Con2.Fit.ask{St.st(m2), l, u, t}, TD.FitsD<St.Ctx.ds(c), X0, Y0>, Con.Fit.Of.ask{l, u, t, X0, Y0, {==}, Con3.One{Sl.is_later(c, w, m, w2, m2, la, u, X0, pu), tu, Sl.may_later(w, m, w2, m2, Low(l, X0), la, B.may_two(m, Low(l, D), {X0 == D : Bk.Term}, Low(l, X0), h => e => low_eq(l, X0, D, h, e), lD, e1))}, Con3.One{pt, tt, B.may_two(m2, Low(l, Y), {Y0 == Y : Bk.Term}, Low(l, Y0), h => e => low_eq(l, Y0, Y, h, e), Sl.may_later(w, m, w2, m2, Low(l, Y), la, lY), e2)}, Con3.Mays.yes{x => x}})))

def fits_u(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +l: U32, +D: Bk.Term, +y: Ch.Ex, +Y: Bk.Term, py: B.ExIs(c, w, y, Y), +lD: St.May<m, Low(l, D)>, +lY: St.May<m, Low(l, Y)>, -r: S.St & U32, p: RealT(c, w, m, r, D)
) -> St.Said<c, w, m, Ch.Fits.u(r, l, y), TD.FitsD<St.Ctx.ds(c), D, Y>>:
  match p:
    case St.Ran{w2, +m2, +u, +X0, er, +ok, +la, pu, _, tu, e1}:
      %Equal.sym(S.St & U32, r, (St.st(m2), u), er) : St.Said<c, w, m, Ch.Fits.u(_, l, y), TD.FitsD<St.Ctx.ds(c), D, Y>>
      Sconv_r.said_from(c, w, m, w2, m2, la, Ch.Fits.t(Ch.Real.term(St.st(m2), l, y), l, u), TD.FitsD<St.Ctx.ds(c), D, Y>, fits_t(c, hc, ba, w2, m2, l, u, X0, pu, tu, D, Y, e1, Sl.may_later(w, m, w2, m2, Low(l, D), la, lD), Sl.may_later(w, m, w2, m2, Low(l, Y), la, lY), Ch.Real.term(St.st(m2), l, y),
          real(c, hc, w2, m2, ok, l, y, Y, B.ex_later(c, w, m, w2, m2, la, y, Y, py), Sl.may_later(w, m, w2, m2, Low(l, Y), la, lY))))

def fits_ty(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +t: U32, +e: List<&2, U32>, +D: Bk.Term, pd: B.Valued<c, w, t, e, D>, +y: Ch.Ex, +Y: Bk.Term, py: B.ExIs(c, w, y, Y),
  lD: St.May<m, FT.Below(U32.to_nat(l), D)>, lY: St.May<m, FT.Below(U32.to_nat(l), Y)>
) -> St.Said<c, w, m, Ch.Fits.ty(St.st(m), l, t, e, y), TD.FitsD<St.Ctx.ds(c), D, Y>>:
  fits_u(c, hc, ba, w, m, l, D, y, Y, py, lD, lY, E.Inst.of(St.st(m), t, e), valued_inst(c, w, m, ok, hc, t, e, D, pd))
