import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as NO
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./store_bits.bend as SB
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./conv.bend as Cv
import ./check_lam.bend as Lm

# A type as a term
# ================

# the quantity q with the bit of a named variable
# ------------------------------------------------

type Bit<-q: U32> is Data:
  Bit{k: {S.Mask.keep(U32.or(q, 67108864)) == U32.or(q, 67108864) : U32}, n: {S.Mask.named(U32.or(q, 67108864)) == True{} : Bool}, e: {Mg.Quan.of(U32.or(q, 67108864)) == Mg.Quan.of(q) : Bk.Quan}}

def bit.at(b0: Bool, b1: Bool) -> Bit<SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})>:
  match b0 b1:
    case True{} True{}:
      Bit{{==}, {==}, {==}}
    case True{} False{}:
      Bit{{==}, {==}, {==}}
    case False{} True{}:
      Bit{{==}, {==}, {==}}
    case False{} False{}:
      Bit{{==}, {==}, {==}}

def bit.go(+q: U32, s: SB.Shape2<q>) -> Bit<q>:
  match s:
    case SB.Shape2{+b0, +b1, +e}:
      %Equal.sym(U32, q, SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), e) : Bit<_>
      bit.at(b0, b1)

def bit(+q: U32, h: B.IsQuan(q)) -> Bit<q>:
  bit.go(q, Cd.quan_shape(q, h))

# Levels
# ------

def Low(-l: U32, -T: Bk.Term) -> Data:
  FT.Below(U32.to_nat(l), T)

# a body, with the variable of its level put in, is below the next level
def low_open(+l: U32, h: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}, +K0: Bk.Term, +k: Low(l, K0)) -> Low(U32.inc(l), Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l)))):
  %Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), X.inc_nat(l, X.room_most(l, h))) : FT.Below(_, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))))
  Fr.below_inst(K0, Fr.Term.free(U32.to_nat(l)), 1n+U32.to_nat(l), FT.below_more(U32.to_nat(l), K0, k), Fr.below_free(U32.to_nat(l)))

# T is a body with the variable of its level put in, and R is what is found back
def back_is(+l: U32, +T0: Bk.Term, +K0: Bk.Term, +R0: Bk.Term, +k: Low(l, K0), +e: {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}, p: Su.Picked<T0, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), l, R0>) -> {R0 == K0 : Bk.Term}:
  match p:
    case Su.Picked{+e2, Su.Out.other{h}}:
      K.ff({R0 == K0 : Bk.Term}, Equal.trans(Bool, False{}, U32.is_eq(S.Ref.free(l), S.Ref.free(l)), True{}, Equal.sym(Bool, U32.is_eq(S.Ref.free(l), S.Ref.free(l)), False{}, h), NO.eq.same(S.Ref.free(l))))
    case Su.Picked{+e2, Su.Out.more{h}}:
      K.ff({R0 == K0 : Bk.Term}, Equal.trans(Bool, False{}, Mg.Term.below(T0, 1n+U32.to_nat(l)), True{}, Equal.sym(Bool, Mg.Term.below(T0, 1n+U32.to_nat(l)), False{}, h),
        (%Equal.sym(Bk.Term, T0, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))), e) : {Mg.Term.below(_, 1n+U32.to_nat(l)) == True{} : Bool}; Fr.below_inst(K0, Fr.Term.free(U32.to_nat(l)), 1n+U32.to_nat(l), FT.below_more(U32.to_nat(l), K0, k), Fr.below_free(U32.to_nat(l))))))
    case Su.Picked{+e2, Su.Out.yes{h}}:
      Equal.trans(Bk.Term, R0, Fr.Term.bound(Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))), U32.to_nat(l), 1n, 0n), K0,
        (%Equal.trans(Bk.Term, Ev.Term.inst(R0, Fr.Term.free(U32.to_nat(l))), T0, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))), e2, e) : {R0 == Fr.Term.bound(_, U32.to_nat(l), 1n, 0n) : Bk.Term}; Fr.undo(R0, U32.to_nat(l), h)),
        Equal.sym(Bk.Term, K0, Fr.Term.bound(Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))), U32.to_nat(l), 1n, 0n), Fr.undo(K0, U32.to_nat(l), k)))

# What is still to do
# -------------------

def RealT(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -Y: Bk.Term) -> Data:
  St.Ran<c, w, m, r, X0 => Sl.Tight(X0), X0 => {X0 == Y : Bk.Term}>

type RealIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Real, -Y: Bk.Term> is Data:
  RealIs.done{t: U32, X0: Bk.Term, er: {r == Ch.Real.done{St.st(m), t} : Ch.Real}, pt: St.Is(c, w, t, X0), ol: St.Older(c, t), tt: Sl.Tight(X0), so: St.May<m, {X0 == Y : Bk.Term}>}
  RealIs.of{l: U32, y: Ch.Ex, Y2: Bk.Term, er: {r == Ch.Real.of{St.st(m), l, y} : Ch.Real}, py: B.ExIs(c, w, y, Y2), so: St.May<m, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>>}
  RealIs.fun{
    l: U32, q: U32, d: U32, k: Ch.Cod, D2: Bk.Term, K0: Bk.Term, er: {r == Ch.Real.fun{St.st(m), l, q, d, k} : Ch.Real}, hl: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}, hq: B.IsQuan(q),
    pd: St.Is(c, w, d, D2), td: Sl.Tight(D2), pk: B.CodIs(c, w, k, K0), so: St.May<m, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>>}

type RealGot<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Real, -Y: Bk.Term> is Data:
  RealGot{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, p: RealIs<c, w2, m2, r, Y>}

def said_eq(-X0: Bk.Term, -Z: Bk.Term, -Y: Bk.Term, -P0: Data, a: Su.Both<P0, {Z == Y : Bk.Term}>, b: {X0 == Z : Bk.Term}) -> {X0 == Y : Bk.Term}:
  match a:
    case Su.Both{_, e}:
      Equal.trans(Bk.Term, X0, Z, Y, b, e)

def all_eq(-q: Bk.Quan, -D2: Bk.Term, -R0: Bk.Term, -K0: Bk.Term, -Y: Bk.Term, -X0: Bk.Term, -P0: Data, a: Su.Both<{R0 == K0 : Bk.Term}, Su.Both<P0, {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>>, b: {X0 == Bk.Term.All{q, D2, R0} : Bk.Term}) -> {X0 == Y : Bk.Term}:
  match a:
    case Su.Both{e, Su.Both{_, e2}}:
      Equal.trans(Bk.Term, X0, Bk.Term.All{q, D2, R0}, Y, b, Equal.trans(Bk.Term, Bk.Term.All{q, D2, R0}, Bk.Term.All{q, D2, K0}, Y, Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.All{q, D2, z}, R0, K0, e), e2))

# The first step
# --------------

def start_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -Z: Bk.Term, -Y: Bk.Term, +l: U32, so: St.May<m, Su.Both<Low(l, Z), {Z == Y : Bk.Term}>>, p: RealT(c, w, m, r, Z)) -> RealGot<c, w, m, Ch.Real.is(r), Y>:
  match p:
    case St.Ran{w2, +m2, +t, +X0, er, ok, +la, pt, ol, tt, e}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : RealGot<c, w, m, Ch.Real.is(_), Y>
      RealGot{w2, m2, ok, la, RealIs.done{t, X0, {==}, pt, ol, tt,
        B.may_two(m2, Su.Both<Low(l, Z), {Z == Y : Bk.Term}>, {X0 == Z : Bk.Term}, {X0 == Y : Bk.Term}, a => b => said_eq(X0, Z, Y, Low(l, Z), a, b), Sl.may_later(w, m, w2, m2, Su.Both<Low(l, Z), {Z == Y : Bk.Term}>, la, so), e)}}

def fun_soft(+l: U32, +q: Bk.Quan, +D: Bk.Term, +D2: Bk.Term, +K0: Bk.Term, -Y: Bk.Term, -Y2: Bk.Term, eY: {Y2 == Bk.Term.All{q, D, K0} : Bk.Term}, a: Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>, e: {D2 == D : Bk.Term}) -> Su.Both<Low(l, K0), {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>:
  match a:
    case Su.Both{h, +e2}:
      +ey = eY
      Su.Both{Lm.all_cod(U32.to_nat(l), q, D, K0, (%ey : Low(l, _); h)),
        %Equal.sym(Bk.Term, D2, D, e) : {Bk.Term.All{q, _, K0} == Y : Bk.Term}
        %ey : {_ == Y : Bk.Term}
        e2}

def start_dead(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -s: S.St, +d: U32, +D2: Bk.Term, pd: St.Is(c, w, d, D2), ol: St.Older(c, d), td: Sl.Tight(D2), -Y: Bk.Term, h: Sl.Halted<c, w, m, s>) -> RealGot<c, w, m, Ch.Real.done{s, d}, Y>:
  match h:
    case Sl.Halted{+m2, e, ok, la, o}:
      %Equal.sym(S.St, s, St.st(m2), e) : RealGot<c, w, m, Ch.Real.done{_, d}, Y>
      RealGot{w, m2, ok, la, RealIs.done{d, D2, {==}, pd, ol, td, St.May.dead{o}}}

def start_if(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, eb: {U32.is_lt(l, S.LEVELS()) == b : Bool}, +q: U32, hq: B.IsQuan(q), +d: U32, +D2: Bk.Term, pd: St.Is(c, w, d, D2), ol: St.Older(c, d), td: Sl.Tight(D2), +k: Ch.Cod, +K0: Bk.Term,
  pk: B.CodIs(c, w, k, K0), -Y: Bk.Term, so: St.May<m, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>>
) -> RealGot<c, w, m, Ch.Real.dom.if(b, St.st(m), l, q, d, k), Y>:
  match b:
    case True{}:
      RealGot{w, m, ok, Sl.later_refl(w, m), RealIs.fun{l, q, d, k, D2, K0, {==}, eb, hq, pd, td, pk, so}}
    case False{}:
      start_dead(c, w, m, S.St.halt(St.st(m)), d, D2, pd, ol, td, Y, Sl.halt(c, w, m, ok))

def real_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -r: Ch.Real, -Y: Bk.Term, p: RealGot<c, w1, m1, r, Y>) -> RealGot<c, w, m, r, Y>:
  match p:
    case RealGot{w2, m2, ok, l2, p}:
      RealGot{w2, m2, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), p}

def start_fun(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +l: U32, +q: U32, hq: B.IsQuan(q), +k: Ch.Cod, +D: Bk.Term, +K0: Bk.Term, pk: B.CodIs(c, w, k, K0), +Y: Bk.Term, +Y2: Bk.Term, +eY: {Y2 == Bk.Term.All{Mg.Quan.of(q), D, K0} : Bk.Term},
  so: St.May<m, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>>, p: RealT(c, w, m, r, D)
) -> RealGot<c, w, m, Ch.Real.dom(r, l, q, k), Y>:
  match p:
    case St.Ran{w2, +m2, +d, +D2, er, +ok, +la, pd, ol, td, e}:
      %Equal.sym(S.St & U32, r, (St.st(m2), d), er) : RealGot<c, w, m, Ch.Real.dom(_, l, q, k), Y>
      real_from(c, w, m, w2, m2, la, Ch.Real.dom.if(U32.is_lt(l, S.LEVELS()), St.st(m2), l, q, d, k), Y,
        start_if(U32.is_lt(l, S.LEVELS()), c, w2, m2, ok, l, {==}, q, hq, d, D2, pd, ol, td, k, K0, B.cod_later(c, w, m, w2, m2, la, k, K0, pk), Y,
          B.may_two(m2, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>, {D2 == D : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, a => b => fun_soft(l, Mg.Quan.of(q), D, D2, K0, Y, Y2, eY, a, b),
            Sl.may_later(w, m, w2, m2, Su.Both<Low(l, Y2), {Y2 == Y : Bk.Term}>, la, so), e)))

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

def loose_body(n: Nat, h: {Nat.is_le(n, 1n) == True{} : Bool}) -> {Mg.Most(0n, Nat.sub(n, 1n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+n:
      K.ff({Mg.Most(0n, Nat.sub(2n+n, 1n)) == 0n : Nat}, h)

def loose_all(-a: Nat, +n: Nat, h0: {a == 0n : Nat}, h: {Nat.is_le(n, 1n) == True{} : Bool}) -> {Mg.Most(a, Nat.sub(n, 1n)) == 0n : Nat}:
  %Equal.sym(Nat, a, 0n, h0) : {Mg.Most(_, Nat.sub(n, 1n)) == 0n : Nat}
  loose_body(n, h)

def all_is(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: Bk.Quan, +D2: Bk.Term, +R0: Bk.Term, +K0: Bk.Term, -Y: Bk.Term, -l: U32, td: Sl.Tight(D2), hr: {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool},
  so: St.May<m, Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>>>, p: Sl.made(c, w, m, r, Bk.Term.All{q, D2, R0})) -> RealT(c, w, m, r, Y):
  match p:
    case St.Ran{w2, +m2, +x, +X0, er, ok, +la, px, ol, md, e}:
      St.Ran{w2, m2, x, X0, er, ok, la, px, ol, Cd.made_tight(X0, Bk.Term.All{q, D2, R0}, md, loose_all(Mg.Term.loose(D2), Mg.Term.loose(R0), td, hr)),
        B.may_two(m2, Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{q, D2, K0} == Y : Bk.Term}>>, {X0 == Bk.Term.All{q, D2, R0} : Bk.Term}, {X0 == Y : Bk.Term}, a => b => all_eq(q, D2, R0, K0, Y, X0, Low(l, K0), a, b),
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

def found(+l: U32, +T0: Bk.Term, +K0: Bk.Term, +R0: Bk.Term, -P0: Data, a: Su.Both<Su.Both<Low(l, K0), P0>, {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>, p: Su.Picked<T0, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), l, R0>) ->
  Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), P0>>:
  match a:
    case Su.Both{Su.Both{+k, e}, e1}:
      Su.Both{back_is(l, T0, K0, R0, k, e1, p), Su.Both{k, e}}

def all_made(
  -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +d: U32, +b: U32, +D2: Bk.Term, +R0: Bk.Term, pd: St.Is(c, w, d, D2), pb: St.Is(c, w, b, R0), t: Bit<q>
) -> Sl.made(c, w, m, S.Mk.two(St.st(m), 17, U32.or(q, 67108864), d, b, 1), Bk.Term.All{Mg.Quan.of(q), D2, R0}):
  match t:
    case Bit{kq, nq, e}:
      %e : Sl.made(c, w, m, S.Mk.two(St.st(m), 17, U32.or(q, 67108864), d, b, 1), Bk.Term.All{_, D2, R0})
      Sl.mk_two(c, w, m, ok, 17n, U32.or(q, 67108864), d, b, D2, R0, {==}, kq, pd, pb, Cd.older(c, hc, d), Cd.older(c, hc, b),
        (%Equal.sym(Bool, S.Mask.named(U32.or(q, 67108864)), True{}, nq) : {Bool.or(_, Mg.Term.lacks(R0, 0n)) == True{} : Bool}; {==}))

def fun_all(
  -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +l: U32, +q: U32, +d: U32, +D2: Bk.Term, +K0: Bk.Term, +Y: Bk.Term, +T0: Bk.Term, so: St.May<m, {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>, u: Fun<c, w, m, l, q, d, D2, K0, Y>,
  -r: S.St & U32, p: St.Ran<c, w, m, r, R => {Nat.is_le(Mg.Term.loose(R), 1n) == True{} : Bool}, R => Su.Picked<T0, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), l, R>>
) -> RealT(c, w, m, Ch.Real.all(r, q, d), Y):
  match u p:
    case Fun{+hq, pd, td, sk} St.Ran{w2, +m2, +b, +R0, er, +ok, +la, pb, _, lo, e}:
      %Equal.sym(S.St & U32, r, (St.st(m2), b), er) : RealT(c, w, m, Ch.Real.all(_, q, d), Y)
      ran_from(c, w, m, w2, m2, la, S.Mk.two(St.st(m2), 17, U32.or(q, 67108864), d, b, 1), Y,
        all_is(c, w2, m2, S.Mk.two(St.st(m2), 17, U32.or(q, 67108864), d, b, 1), Mg.Quan.of(q), D2, R0, K0, Y, l, td, lo,
          B.may_two(m2, Su.Both<Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>, Su.Picked<T0, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), l, R0>,
            Su.Both<{R0 == K0 : Bk.Term}, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>>, a => p => found(l, T0, K0, R0, {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}, a, p),
            Sl.may_later(w, m, w2, m2, Su.Both<Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>, la,
              B.may_two(m, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}, Su.Both<Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, {T0 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>,
                a => b => Su.Both{a, b}, sk, so)), e),
          all_made(c, hc, w2, m2, ok, q, d, b, D2, R0, Sl.is_later(c, w, m, w2, m2, la, d, D2, pd), pb, bit(q, hq))))

def fun_bind(
  -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +l: U32, hl: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}, +q: U32, +d: U32, +D2: Bk.Term, +K0: Bk.Term, +Y: Bk.Term, u: Fun<c, w, m, l, q, d, D2, K0, Y>,
  -r: S.St & U32, p: RealT(c, w, m, r, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))))
) -> RealT(c, w, m, Ch.Real.all(Ch.Real.bind(r, l), q, d), Y):
  match p:
    case St.Ran{w2, +m2, +t, +T0, er, +ok, +la, pt, _, tt, e}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : RealT(c, w, m, Ch.Real.all(Ch.Real.bind(_, l), q, d), Y)
      ran_from(c, w, m, w2, m2, la, Ch.Real.all(E.Pick.of(St.st(m2), t, S.Ref.free(l), l), q, d), Y,
        fun_all(c, hc, w2, m2, l, q, d, D2, K0, Y, T0, e, fun_later(c, w, m, w2, m2, la, l, q, d, D2, K0, Y, u), E.Pick.of(St.st(m2), t, S.Ref.free(l), l),
          Su.pick(c, w2, m2, ok, hc, t, S.Ref.free(l), l, T0, Fr.Term.free(U32.to_nat(l)), pt, tt, Sl.is_free(c, w2, l, X.room_most(l, hl)), {==})))

# All steps
# ---------

def body_soft(+l: U32, hl: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}, +K0: Bk.Term, -P0: Data, -Y2: Bk.Term, a: Su.Both<Low(l, K0), P0>, +e: {Y2 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}) ->
  Su.Both<Low(U32.inc(l), Y2), {Y2 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>:
  match a:
    case Su.Both{k, _}:
      Su.Both{(%Equal.sym(Bk.Term, Y2, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))), e) : Low(U32.inc(l), _); low_open(l, hl, K0, k)), e}

def Go(-c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @-r: Ch.Real -> @+Y: Bk.Term -> @u: RealIs<c, w, m, r, Y> -> @ok: St.Ok<c, w, m> -> RealT(c, w, m, Ch.Real.go(p, r), Y)

def go_cod(
  -c: St.Ctx, +hc: Su.Checks(c), -p: Nat, ih: Go(c, p), -w: Mg.Rows, -m: St.M, +l: U32, +hl: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}, +q: U32, +d: U32, +D2: Bk.Term, +K0: Bk.Term, +Y: Bk.Term, +u: Fun<c, w, m, l, q, d, D2, K0, Y>,
  -r: Ch.Want, g: Cd.Went<c, w, m, r, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l)))>
) -> RealT(c, w, m, Ch.Real.all(Ch.Real.bind(Ch.Real.go(p, Ch.Real.cod(r, l)), l), q, d), Y):
  match u g:
    case Fun{hq, pd, td, +so} Cd.Went{w2, +m2, +y2, +Y2, er, ok, +la, py, e}:
      %Equal.sym(Ch.Want, r, Ch.Want{St.st(m2), y2}, er) : RealT(c, w, m, Ch.Real.all(Ch.Real.bind(Ch.Real.go(p, Ch.Real.cod(_, l)), l), q, d), Y)
      ran_from(c, w, m, w2, m2, la, Ch.Real.all(Ch.Real.bind(Ch.Real.go(p, Ch.Real.of{St.st(m2), U32.inc(l), y2}), l), q, d), Y,
        fun_bind(c, hc, w2, m2, l, hl, q, d, D2, K0, Y, fun_later(c, w, m, w2, m2, la, l, q, d, D2, K0, Y, Fun{hq, pd, td, so}), Ch.Real.go(p, Ch.Real.of{St.st(m2), U32.inc(l), y2}),
          ih(w2, m2, Ch.Real.of{St.st(m2), U32.inc(l), y2}, Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))),
            RealIs.of{U32.inc(l), y2, Y2, {==}, py,
              B.may_two(m2, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, {Y2 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}, Su.Both<Low(U32.inc(l), Y2), {Y2 == Ev.Term.inst(K0, Fr.Term.free(U32.to_nat(l))) : Bk.Term}>,
                a => b => body_soft(l, hl, K0, {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}, Y2, a, b), Sl.may_later(w, m, w2, m2, Su.Both<Low(l, K0), {Bk.Term.All{Mg.Quan.of(q), D2, K0} == Y : Bk.Term}>, la, so), e)}, ok)))

def go_got(-c: St.Ctx, -p: Nat, ih: Go(c, p), -w: Mg.Rows, -m: St.M, -r: Ch.Real, +Y: Bk.Term, g: RealGot<c, w, m, r, Y>) -> RealT(c, w, m, Ch.Real.go(p, r), Y):
  match g:
    case RealGot{w2, +m2, ok, la, u}:
      ran_from(c, w, m, w2, m2, la, Ch.Real.go(p, r), Y, ih(w2, m2, r, Y, u, ok))

def go_halt(-c: St.Ctx, hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, -s: S.St, -Y: Bk.Term, h: Sl.Halted<c, w, m, s>) -> RealT(c, w, m, (s, S.RFL()), Y):
  match h:
    case Sl.Halted{+m2, e, ok, la, o}:
      %Equal.sym(S.St, s, St.st(m2), e) : RealT(c, w, m, (_, S.RFL()), Y)
      St.Ran{w, m2, S.RFL(), Bk.Term.Rfl{}, {==}, ok, la, Sl.is_rfl(c, w), Cd.older(c, hc, S.RFL()), {==}, St.May.dead{o}}

def go(n: Nat, -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, -r: Ch.Real, +Y: Bk.Term, u: RealIs<c, w, m, r, Y>, +ok: St.Ok<c, w, m>) -> RealT(c, w, m, Ch.Real.go(n, r), Y):
  match n u:
    case 0n RealIs.done{t, X0, er, pt, ol, tt, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.done{St.st(m), t}, er) : RealT(c, w, m, Ch.Real.go(0n, _), Y)
      go_halt(c, hc, w, m, S.St.halt(St.st(m)), Y, Sl.halt(c, w, m, ok))
    case 0n RealIs.of{l, y, Y2, er, py, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.of{St.st(m), l, y}, er) : RealT(c, w, m, Ch.Real.go(0n, _), Y)
      go_halt(c, hc, w, m, S.St.halt(St.st(m)), Y, Sl.halt(c, w, m, ok))
    case 0n RealIs.fun{l, q, d, k, D2, K0, er, hl, hq, pd, td, pk, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.fun{St.st(m), l, q, d, k}, er) : RealT(c, w, m, Ch.Real.go(0n, _), Y)
      go_halt(c, hc, w, m, S.St.halt(St.st(m)), Y, Sl.halt(c, w, m, ok))
    case 1n+p RealIs.done{+t, +X0, er, pt, ol, tt, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.done{St.st(m), t}, er) : RealT(c, w, m, Ch.Real.go(1n+p, _), Y)
      St.Ran{w, m, t, X0, {==}, ok, Sl.later_refl(w, m), pt, ol, tt, so}
    case 1n+p RealIs.of{+l, +y, +Y2, er, py, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.of{St.st(m), l, y}, er) : RealT(c, w, m, Ch.Real.go(1n+p, _), Y)
      go_got(c, p, w2 => m2 => r2 => Y3 => u2 => ok2 => go(p, c, hc, w2, m2, r2, Y3, u2, ok2), w, m, Ch.Real.start(St.st(m), l, y), Y, start(c, w, m, ok, hc, l, y, Y2, py, Y, so))
    case 1n+p RealIs.fun{+l, +q, +d, +k, +D2, +K0, er, +hl, hq, pd, td, pk, so}:
      %Equal.sym(Ch.Real, r, Ch.Real.fun{St.st(m), l, q, d, k}, er) : RealT(c, w, m, Ch.Real.go(1n+p, _), Y)
      go_cod(c, hc, p, w2 => m2 => r2 => Y3 => u2 => ok2 => go(p, c, hc, w2, m2, r2, Y3, u2, ok2), w, m, l, hl, q, d, D2, K0, Y, Fun{hq, pd, td, so}, Ch.Cod.of(St.st(m), k, S.Ref.free(l)),
        Cd.cod_go(c, hc, k, w, m, ok, K0, pk, S.Ref.free(l), Fr.Term.free(U32.to_nat(l)), Sl.is_free(c, w, l, X.room_most(l, hl)), {==}))

def real(-c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +y: Ch.Ex, +Y: Bk.Term, py: B.ExIs(c, w, y, Y), lo: St.May<m, FT.Below(U32.to_nat(l), Y)>) -> RealT(c, w, m, Ch.Real.term(St.st(m), l, y), Y):
  go(S.Steps.of(l), c, hc, w, m, Ch.Real.of{St.st(m), l, y}, Y,
    RealIs.of{l, y, Y, {==}, py, B.may_map(m, FT.Below(U32.to_nat(l), Y), Su.Both<Low(l, Y), {Y == Y : Bk.Term}>, h => Su.Both{h, {==}}, lo)}, ok)

# A type fits another
# -------------------

def fit_eq(-c: St.Ctx, -X0: Bk.Term, -Y0: Bk.Term, -D: Bk.Term, -Y: Bk.Term, a: Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>, p: TD.FitsD<St.Ctx.ds(c), X0, Y0>) -> TD.FitsD<St.Ctx.ds(c), D, Y>:
  match a:
    case Su.Both{e1, e2}:
      %e1 : TD.FitsD<St.Ctx.ds(c), _, Y>
      %e2 : TD.FitsD<St.Ctx.ds(c), X0, _>
      p

def low_eq(-l: U32, -X0: Bk.Term, -D: Bk.Term, h: Low(l, D), e: {X0 == D : Bk.Term}) -> Low(l, X0):
  %Equal.sym(Bk.Term, X0, D, e) : Low(l, _)
  h

def if_map(-b: Bool, -P0: Data, -Q0: Data, f: P0 -> Q0, x: St.If<b, P0>) -> St.If<b, Q0>:
  match x:
    case St.If.no{e}:
      St.If.no{e}
    case St.If.yes{x}:
      St.If.yes{f(x)}

def said_fit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -X0: Bk.Term, -Y0: Bk.Term, -D: Bk.Term, -Y: Bk.Term, a: St.May<m, Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>>, p: St.Said<c, w, m, r, TD.FitsD<St.Ctx.ds(c), X0, Y0>>) -> St.Said<c, w, m, r, TD.FitsD<St.Ctx.ds(c), D, Y>>:
  match p:
    case St.Said{w2, m2, +b, er, ok, +la, x}:
      St.Said{w2, m2, b, er, ok, la, if_map(b, St.May<m2, TD.FitsD<St.Ctx.ds(c), X0, Y0>>, St.May<m2, TD.FitsD<St.Ctx.ds(c), D, Y>>,
        p => B.may_two(m2, Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>, TD.FitsD<St.Ctx.ds(c), X0, Y0>, TD.FitsD<St.Ctx.ds(c), D, Y>, a => p => fit_eq(c, X0, Y0, D, Y, a, p), Sl.may_later(w, m, w2, m2, Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>, la, a), p), x)}

def said_after(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -r: S.St & Bool, -Q: Data, p: St.Said<c, w1, m1, r, Q>) -> St.Said<c, w, m, r, Q>:
  match p:
    case St.Said{w2, m2, b, er, ok, l2, x}:
      St.Said{w2, m2, b, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), x}

def fits_t(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +l: U32, +u: U32, +X0: Bk.Term, pu: St.Is(c, w, u, X0), tu: Sl.Tight(X0), +D: Bk.Term, +Y: Bk.Term, +e1: St.May<m, {X0 == D : Bk.Term}>, +lD: St.May<m, Low(l, D)>, +lY: St.May<m, Low(l, Y)>, -r: S.St & U32,
  p: RealT(c, w, m, r, Y)
) -> St.Said<c, w, m, Ch.Fits.t(r, l, u), TD.FitsD<St.Ctx.ds(c), D, Y>>:
  match p:
    case St.Ran{w2, +m2, +t, +Y0, er, +ok, +la, pt, _, tt, +e2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : St.Said<c, w, m, Ch.Fits.t(_, l, u), TD.FitsD<St.Ctx.ds(c), D, Y>>
      said_after(c, w, m, w2, m2, la, Ch.Fits.t((St.st(m2), t), l, u), TD.FitsD<St.Ctx.ds(c), D, Y>,
        said_fit(c, w2, m2, Ch.Fits.t((St.st(m2), t), l, u), X0, Y0, D, Y,
          B.may_two(m2, {X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}, Su.Both<{X0 == D : Bk.Term}, {Y0 == Y : Bk.Term}>, a => b => Su.Both{a, b}, Sl.may_later(w, m, w2, m2, {X0 == D : Bk.Term}, la, e1), e2),
          Cv.fits(c, w2, m2, ok, hc, ba, l, u, t, X0, Y0, Sl.is_later(c, w, m, w2, m2, la, u, X0, pu), pt, tu, tt,
            Sl.may_later(w, m, w2, m2, Low(l, X0), la, B.may_two(m, Low(l, D), {X0 == D : Bk.Term}, Low(l, X0), h => e => low_eq(l, X0, D, h, e), lD, e1)),
            B.may_two(m2, Low(l, Y), {Y0 == Y : Bk.Term}, Low(l, Y0), h => e => low_eq(l, Y0, Y, h, e), Sl.may_later(w, m, w2, m2, Low(l, Y), la, lY), e2))))

def fits_u(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +l: U32, +D: Bk.Term, +y: Ch.Ex, +Y: Bk.Term, py: B.ExIs(c, w, y, Y), +lD: St.May<m, Low(l, D)>, +lY: St.May<m, Low(l, Y)>, -r: S.St & U32, p: RealT(c, w, m, r, D)
) -> St.Said<c, w, m, Ch.Fits.u(r, l, y), TD.FitsD<St.Ctx.ds(c), D, Y>>:
  match p:
    case St.Ran{w2, +m2, +u, +X0, er, +ok, +la, pu, _, tu, e1}:
      %Equal.sym(S.St & U32, r, (St.st(m2), u), er) : St.Said<c, w, m, Ch.Fits.u(_, l, y), TD.FitsD<St.Ctx.ds(c), D, Y>>
      said_after(c, w, m, w2, m2, la, Ch.Fits.t(Ch.Real.term(St.st(m2), l, y), l, u), TD.FitsD<St.Ctx.ds(c), D, Y>,
        fits_t(c, hc, ba, w2, m2, l, u, X0, pu, tu, D, Y, e1, Sl.may_later(w, m, w2, m2, Low(l, D), la, lD), Sl.may_later(w, m, w2, m2, Low(l, Y), la, lY), Ch.Real.term(St.st(m2), l, y),
          real(c, hc, w2, m2, ok, l, y, Y, B.ex_later(c, w, m, w2, m2, la, y, Y, py), Sl.may_later(w, m, w2, m2, Low(l, Y), la, lY))))

def fits_ty(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +t: U32, +e: List<&2, U32>, +D: Bk.Term, pd: B.Valued<c, w, t, e, D>, +y: Ch.Ex, +Y: Bk.Term, py: B.ExIs(c, w, y, Y),
  lD: St.May<m, FT.Below(U32.to_nat(l), D)>, lY: St.May<m, FT.Below(U32.to_nat(l), Y)>
) -> St.Said<c, w, m, Ch.Fits.ty(St.st(m), l, t, e, y), TD.FitsD<St.Ctx.ds(c), D, Y>>:
  fits_u(c, hc, ba, w, m, l, D, y, Y, py, lD, lY, E.Inst.of(St.st(m), t, e), valued_inst(c, w, m, ok, hc, t, e, D, pd))
