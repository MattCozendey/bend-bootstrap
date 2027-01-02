import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B



import ./store_mk.bend as Mk

import ./known_terms.bend as KT
import ./store_raw.bend as Rw
import ./store_loose.bend as Lo
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/table.bend as Tb
import ./rows_base.bend as Ro

# Terms are made
# ==============

# Kinds
# -----
type KindOk<-k: Nat> is Data:
  KindOk{fi: K.Yes(N.fits(32n, k)), f5: K.Yes(B.Fits(5n, U.U(k))), no: K.No(U32.is_eq(U.U(k), 24))}

def kind_ok(k: Nat, f: K.No(Nat.is_eq(Mg.Form(k), 7n))) -> KindOk<k>:
  match k:
    case 0n:
      K.ff(KindOk<0n>, Equal.sym(Bool, True{}, False{}, f))
    case 1n:
      KindOk{{==}, {==}, {==}}
    case 2n:
      KindOk{{==}, {==}, {==}}
    case 3n:
      KindOk{{==}, {==}, {==}}
    case 4n:
      KindOk{{==}, {==}, {==}}
    case 5n:
      KindOk{{==}, {==}, {==}}
    case 6n:
      KindOk{{==}, {==}, {==}}
    case 7n:
      KindOk{{==}, {==}, {==}}
    case 8n:
      KindOk{{==}, {==}, {==}}
    case 9n:
      KindOk{{==}, {==}, {==}}
    case 10n:
      KindOk{{==}, {==}, {==}}
    case 11n:
      KindOk{{==}, {==}, {==}}
    case 12n:
      KindOk{{==}, {==}, {==}}
    case 13n:
      KindOk{{==}, {==}, {==}}
    case 14n:
      KindOk{{==}, {==}, {==}}
    case 15n:
      KindOk{{==}, {==}, {==}}
    case 16n:
      KindOk{{==}, {==}, {==}}
    case 17n:
      KindOk{{==}, {==}, {==}}
    case 18n:
      KindOk{{==}, {==}, {==}}
    case 19n:
      KindOk{{==}, {==}, {==}}
    case 20n:
      KindOk{{==}, {==}, {==}}
    case 21n:
      KindOk{{==}, {==}, {==}}
    case 22n:
      KindOk{{==}, {==}, {==}}
    case 23n:
      KindOk{{==}, {==}, {==}}
    case 24n+j:
      K.ff(KindOk<24n+j>, Equal.sym(Bool, True{}, False{}, f))

def loose_two(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, +Y: Bk.Term, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Nat.max(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))) : Nat}:
  +t3 = K.sub.zero(Mg.Term.loose(Y))
  -t2 = Nat.max(Mg.Term.loose(X), Mg.Term.loose(Y))
  -t1 = Nat.sub(Mg.Term.loose(Y), 0n)
  Tb.of(~Mg.Form, 3n, k => {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Nat.max(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))) : Nat}, k, f, m => {==}, (Equal.cong(Nat, Nat, y => Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Y), t1, Equal.sym(Nat, t1, Mg.Term.loose(Y), t3)), (%Equal.sym(Nat, t1, Mg.Term.loose(Y), t3) : {t2 == Nat.max(Mg.Term.loose(X), _) : Nat}; {==}), (%Equal.sym(Nat, t1, Mg.Term.loose(Y), t3) : {t2 == Nat.max(Mg.Term.loose(X), _) : Nat}; {==}), {==}, (%Equal.sym(Nat, t1, Mg.Term.loose(Y), t3) : {t2 == Nat.max(Mg.Term.loose(X), _) : Nat}; {==}), (%Equal.sym(Nat, t1, Mg.Term.loose(Y), t3) : {t2 == Nat.max(Mg.Term.loose(X), _) : Nat}; {==}), {==}, {==}, Unit{}))

def loose_one(k: Nat, -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(k)) : Nat}:
  Tb.of(~Mg.Form, 1n, k => {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(k)) : Nat}, k, f, m => {==}, ({==}, Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X))), Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X))), Unit{}))

def loose_three(k: Nat, -X: Bk.Term, +Y: Bk.Term, -Z: Bk.Term, f: {Mg.Form(k) == 5n : Nat}) -> {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Nat.max(Nat.max(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))), Mg.Term.loose(Z)) : Nat}:
  Tb.of(~Mg.Form, 5n, k => {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Nat.max(Nat.max(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))), Mg.Term.loose(Z)) : Nat}, k, f, m => {==}, ({==}, Equal.cong(Nat, Nat, y => Nat.max(Nat.max(Mg.Term.loose(X), y), Mg.Term.loose(Z)), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y)))), Unit{}))

def below_two(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -l: Nat, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}:
  Tb.of(~Mg.Form, 3n, k => {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, k, f, m => {==}, ({==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}))

def below_one(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -l: Nat, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}:
  Tb.of(~Mg.Form, 1n, k => {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}, k, f, m => {==}, ({==}, {==}, {==}, Unit{}))

def below_three(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -l: Nat, f: {Mg.Form(k) == 5n : Nat}) -> {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}:
  Tb.of(~Mg.Form, 5n, k => {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, k, f, m => {==}, ({==}, {==}, Unit{}))

def quan_two(k: Nat, -N: Mg.Names, +m: U32, +q: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, +e: {S.Quan.of(m) == S.Quan.of(q) : U32}, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Made2(N, k, q, a, X, Y) == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}:
  Tb.of(~Mg.Form, 3n, k => {Mg.Made2(N, k, q, a, X, Y) == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}, k, f, m => {==}, (Equal.cong(U32, Bk.Term, z => Bk.Term.App{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), Equal.cong(U32, Bk.Term, z => Bk.Term.App{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), {==}, Equal.cong(U32, Bk.Term, z => Bk.Term.Let{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), {==}, Equal.cong(U32, Bk.Term, z => Bk.Term.Tup{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), Equal.cong(U32, Bk.Term, z => Bk.Term.All{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), Equal.cong(U32, Bk.Term, z => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), Unit{}))

def quan_one(k: Nat, -N: Mg.Names, +m: U32, +q: U32, -a: U32, -X: Bk.Term, e: {S.Quan.of(m) == S.Quan.of(q) : U32}, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Made1(N, k, q, a, X) == Mg.Made1(N, k, m, a, X) : Bk.Term}:
  Tb.of(~Mg.Form, 1n, k => {Mg.Made1(N, k, q, a, X) == Mg.Made1(N, k, m, a, X) : Bk.Term}, k, f, m => {==}, (Equal.cong(U32, Bk.Term, z => Bk.Term.Lam{Mg.Quan.up(U32.to_nat(z)), X}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), {==}, {==}, Unit{}))

def ab_named(k: Nat, -m: U32, -q: U32, -a: U32, -Y: Bk.Term, e: {S.Mask.named(m) == S.Mask.named(q) : Bool}, h: K.Yes(Mg.Row.ab.ok(k, q, a, Y))) -> K.Yes(Mg.Row.ab.ok(k, m, a, Y)):
  match k:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n:
      h
    case 6n:
      h
    case 7n:
      h
    case 8n:
      h
    case 9n:
      h
    case 10n:
      h
    case 11n:
      h
    case 12n:
      h
    case 13n:
      h
    case 14n:
      h
    case 15n:
      h
    case 16n:
      h
    case 17n:
      (%Equal.sym(Bool, S.Mask.named(m), S.Mask.named(q), e) : K.Yes(Bool.or(_, Mg.Term.lacks(Y, 0n))); h)
    case 18n:
      (%Equal.sym(Bool, S.Mask.named(m), S.Mask.named(q), e) : K.Yes(Bool.or(_, Mg.Term.lacks(Y, 0n))); h)
    case 19n:
      h
    case 20n:
      h
    case 21n:
      h
    case 22n:
      h
    case 23n:
      h
    case 24n+j:
      h

# Bit 31
# ------

# with no bit 31, no free variable is in T
def Old(-t: U32, -T: Bk.Term) -> Data:
  K.Yes(Bool.or(Mg.Ref.is_new(t), Mg.Term.below(T, 0n)))
# of two numbers
def old_or(+x: U32, +y: U32, -a: Bool, -b: Bool, h: K.Yes(Bool.or(Mg.Ref.is_new(x), a)), g: K.Yes(Bool.or(Mg.Ref.is_new(y), b))) -> K.Yes(Bool.or(Mg.Ref.is_new(U32.or(x, y)), Bool.and(a, b))):
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), Mg.or.is_new(x, y), Ro.new_or(x, y)) : K.Yes(Bool.or(_, Bool.and(a, b)))
  By.bool(Mg.Ref.is_new(x), p => @h2: K.Yes(Bool.or(p, a)) -> K.Yes(Bool.or(Bool.or(p, Mg.Ref.is_new(y)), Bool.and(a, b))), h2 => {==}, h2 => (%Equal.sym(Bool, a, True{}, h2) : K.Yes(Bool.or(Mg.Ref.is_new(y), Bool.and(_, b))); g))(h)

def older_or(+x: U32, +y: U32, -k: Bool, h: K.Yes(Bool.or(k, Bool.not(Mg.Ref.is_new(x)))), g: K.Yes(Bool.or(k, Bool.not(Mg.Ref.is_new(y))))) -> K.Yes(Bool.or(k, Bool.not(Mg.Ref.is_new(U32.or(x, y))))):
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), Mg.or.is_new(x, y), Ro.new_or(x, y)) : K.Yes(Bool.or(k, Bool.not(_)))
  By.bool(Mg.Ref.is_new(x), p => @h2: K.Yes(Bool.or(k, Bool.not(p))) -> K.Yes(Bool.or(k, Bool.not(Bool.or(p, Mg.Ref.is_new(y))))), h2 => h2, h2 => g)(h)

# a part that is 0
def older_zero(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>) -> St.Older(c, 0):
  match kn:
    case Mk.Knows{x, e}:
      %e : K.Yes(Bool.or(_, True{}))
      K.or.t(x)

# or with 0
def old_right(+b: U32, -d: Bool, h: K.Yes(Bool.or(Mg.Ref.is_new(b), d))) -> K.Yes(Bool.or(Mg.Ref.is_new(U32.or(b, 0)), d)):
  +t1 = Mg.Ref.is_new(b)
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(b, 0)), Bool.or(t1, Mg.Ref.is_new(0)), Ro.new_or(b, 0)) : K.Yes(Bool.or(_, d))
  %Equal.sym(Bool, Bool.or(t1, False{}), t1, K.or.f(t1)) : K.Yes(Bool.or(_, d))
  h

# A term that S.Mk makes
# ----------------------

# the number is one of X; or no step is left
type Done<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -X: Bk.Term> is Data:
  Done.dead{-w2: Mg.Rows, m2: St.M, e: {r == (St.st(m2), S.RFL()) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, S.RFL()), el: K.Yes(U32.is_zero(St.M.left(m2)))}
  Done.yes{-w2: Mg.Rows, m2: St.M, t: U32, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, t), pt: St.Is(c, w2, t, X)}

# the row of X, whose mask has the quantity of q
type Row<-w: Mg.Rows, -t: U32, -q: U32, -k: Nat, -a: U32, -b: U32, -c: U32, -X: Bk.Term> is Data:
  Row{mm: U32, ek: {Mg.Knd(t) == k : Nat}, eq: {S.Quan.of(mm) == S.Quan.of(q) : U32}, en: {S.Mask.named(mm) == S.Mask.named(q) : Bool}, r: Mg.Rowed<w, t, mm, a, b, c, X>}

type Built<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -q: U32, -k: Nat, -a: U32, -b: U32, -c3: U32, -X: Bk.Term> is Data:
  Built.dead{-w2: Mg.Rows, m2: St.M, e: {r == (St.st(m2), S.RFL()) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, S.RFL()), el: K.Yes(U32.is_zero(St.M.left(m2)))}
  Built.yes{-w2: Mg.Rows, m2: St.M, t: U32, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, t), g: Row<w2, t, q, k, a, b, c3, X>}

def built(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: U32, -k: Nat, +ku: U32, eku: {U32.to_nat(ku) == k : Nat}, +a: U32, +b: U32, +c3: U32, +l: U32, -X: Bk.Term,
  nl: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}, bl: Old(U32.or(a, U32.or(b, c3)), X), mi: B.MaskIs<B.Mask.of(q, l, ku), q, l, ku>, w1: Rw.Raw<c, w, m, r, B.Mask.of(q, l, ku), ku, l, a, b, c3>
) -> Built<c, w, m, r, q, k, a, b, c3, X>:
  match mi w1:
    case _ Rw.Raw{w2, m2, _, e, ok, la, ol, Rw.Gave.dead{+et, el}, _}:
      Built.dead{w2, m2, (%et : {r == (St.st(m2), _) : S.St & U32}; e), ok, la, (%et : St.Older(c, _); ol), el}
    case B.MaskIs{ek, +em, eq, en} Rw.Raw{w2, m2, +t, e, ok, la, ol, Rw.Gave.yes{_, in, +km, lm, nw}, _}:
      +t2 = B.Mask.of(q, l, ku)
      -t1 = Mg.Term.below(X, 0n)
      Built.yes{w2, m2, t, e, ok, la, ol,
        Row{t2, (%Equal.sym(U32, S.Ref.kind(t), ku, km) : {U32.to_nat(_) == k : Nat}; eku), eq, en,
          Mg.Rowed{in, (%Equal.sym(U32, S.Ref.kind(t), ku, km) : {U32.shrn(t2, 27n) == _ : U32}; ek),
            (%Equal.sym(U32, S.Mask.loose(t2), l, em) : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm),
            (%Equal.sym(U32, S.Mask.loose(t2), l, em) : {U32.to_nat(_) == Mg.Term.loose(X) : Nat}; nl),
            By.bool(Mg.Ref.is_new(t), p => @h: K.Yes(Bool.or(p, Bool.not(Mg.is_new.of2(a, b, c3)))) -> K.Yes(Bool.or(p, t1)), h => {==}, h => By.bool(Mg.is_new.of2(a, b, c3), q2 => @h2: K.Yes(Bool.not(q2)) -> @g2: K.Yes(Bool.or(q2, t1)) -> K.Yes(t1), h2 => g2 => K.ff(K.Yes(t1), h2), h2 => g2 => g2)(h)(bl))(nw)}}}

def build(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +c3: U32, +l: U32, -X: Bk.Term, hq: {S.Mask.keep(q) == q : U32}, kp: KindOk<k>,
  nl: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}, +fl: K.Yes(B.Fits(24n, l)), hn: St.Older(c, U32.or(a, U32.or(b, c3))), bl: Old(U32.or(a, U32.or(b, c3)), X)
) -> Built<c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, c3, l), q, k, a, b, c3, X>:
  match kp:
    case KindOk{fi, +f5, no}:
      +hq2 = hq
      built(c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, c3, l), q, k, U.U(k), U321.to.from(k, fi), a, b, c3, l, X, nl, bl,
        B.mask_is(q, l, U.U(k), hq2, B.shape24(l, fl, B.bits(l)), B.shape5(U.U(k), f5, B.bits(U.U(k)))),
        Rw.raw(c, w, m, ok, q, a, b, c3, U.U(k), l, hq2, f5, fl, hn, (%Equal.sym(Bool, U32.is_eq(U.U(k), 24), False{}, no) : K.Yes(Bool.or(Bool.not(_), S.Ref.is_closed(b))); {==})))

def up(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> St.Is(c, w2, t, T):
  match a:
    case St.Later{x, _, _, _, _}:
      Mg.Is.up(St.Ctx.N(c), w, w2, x, t, T, p)

def not7(-k: Nat, -j: Nat, f: {Mg.Form(k) == j : Nat}, e: K.No(Nat.is_eq(j, 7n))) -> K.No(Nat.is_eq(Mg.Form(k), 7n)):
  %Equal.sym(Nat, Mg.Form(k), j, f) : K.No(Nat.is_eq(_, 7n))
  e

# Two parts
# ---------

def dep_fits(k: Nat) -> K.Yes(N.fits(32n, Mg.Dep(k))):
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n+j:
      {==}

def two(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +f: {Mg.Form(k) == 3n : Nat}, hq: {S.Mask.keep(q) == q : U32},
  +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Old(a, A), nb: Old(b, D), hb: K.Yes(Mg.Row.ab.ok(k, q, a, D))
) -> Done<c, w, m, S.Mk.two(St.st(m), U.U(k), q, a, b, U.U(Mg.Dep(k))), Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>:
  -t3 = Nat.max(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), Mg.Dep(k)))
  -t2 = S.Loose.pair(St.st(m), a, b, U.U(Mg.Dep(k)))
  -t1 = Mg.Made2(St.Ctx.N(c), k, q, a, A, D)
  {\{Lo.Loosed: +l2 => e => nl => fl => (%Equal.sym(S.St & U32, t2, (St.st(m), l2), e) : Done<c, w, m, S.Mk.two.at(_, U.U(k), q, a, b), t1>; {\{Built.dead: w2 => m2 => e2 => ok2 => la => ol => el => Done.dead{w2, m2, e2, ok2, la, ol, el}; \{Built.yes: w2 => +m2 => +t => e2 => ok2 => +la => ol => g3 => Done.yes{w2, m2, t, e2, ok2, la, ol, {\{Row: +mm => +ek => eq => en => r2 => Mg.Is.ab{mm, a, b, 0, A, D, (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Form(_) == 3n : Nat}; f), r2, up(c, w, m, w2, m2, la, a, A, pa), up(c, w, m, w2, m2, la, b, D, pb), (%Equal.sym(Nat, Mg.Knd(t), k, ek) : K.Yes(Mg.Row.ab.ok(_, mm, a, D)); ab_named(k, mm, q, a, D, en, hb)), (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {t1 == Mg.Made2(St.Ctx.N(c), _, mm, a, A, D) : Bk.Term}; quan_two(k, St.Ctx.N(c), mm, q, a, A, D, eq, f))}; \{}} : @g2: Row<w2, t, q, k, a, b, 0, t1> -> St.Is(c, w2, t, t1)}(g3)}; \{}}} : @g4: Built<c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, 0, l2), q, k, a, b, 0, t1> -> Done<c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, 0, l2), t1>}(build(c, w, m, ok, k, q, a, b, 0, l2, t1, hq, kind_ok(k, not7(k, 3n, f, {==})), (%Equal.sym(Nat, Mg.Term.loose(t1), t3, loose_two(k, St.Ctx.N(c), q, a, A, D, f)) : {U32.to_nat(l2) == _ : Nat}; nl), fl, older_or(a, U32.or(b, 0), St.Ctx.checks(c), oa, older_or(b, 0, St.Ctx.checks(c), ob, older_zero(c, Mk.knows(c, w, m, ok)))), (%Equal.sym(Bool, Mg.Term.below(t1, 0n), Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(D, 0n)), below_two(k, St.Ctx.N(c), q, a, A, D, 0n, f)) : K.Yes(Bool.or(Mg.Ref.is_new(U32.or(a, U32.or(b, 0))), _)); old_or(a, U32.or(b, 0), Mg.Term.below(A, 0n), Mg.Term.below(D, 0n), na, old_right(b, Mg.Term.below(D, 0n), nb)))))); \{}} : @l3: Lo.Loosed<m, t2, t3> -> Done<c, w, m, S.Mk.two.at(t2, U.U(k), q, a, b), t1>}(Lo.pair(m, a, b, Mg.Dep(k), dep_fits(k), Mg.Term.loose(A), Mg.Term.loose(D), Lo.weigh(c, w, m, ok, a, A, pa), Lo.weigh(c, w, m, ok, b, D, pb)))

# The names of a good state
# -------------------------

type Names<-N: Mg.Names> is Data:
  Names{M: Mg.Names, e: {M == N : Mg.Names}}

def names(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Names<St.Ctx.N(c)>:
  match ok:
    case St.Ok{St.NamesOk{k0, more, eq, _, _}, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Names{Con{k0, KT.append.of2(more)}, Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, KT.append.of2(more)}, eq)}

# a term of these names
type Term<-X: Bk.Term> is Data:
  Term{T: Bk.Term, e: {T == X : Bk.Term}}

def term_two(-N: Mg.Names, n: Names<N>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term, +B: Bk.Term) -> Term<Mg.Made2(N, k, q, a, A, B)>:
  match n:
    case Names{+M, e}:
      Term{Mg.Made2(M, k, q, a, A, B), Equal.cong(Mg.Names, Bk.Term, z => Mg.Made2(z, k, q, a, A, B), M, N, e)}

def term_one(-N: Mg.Names, n: Names<N>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term) -> Term<Mg.Made1(N, k, q, a, A)>:
  match n:
    case Names{+M, e}:
      Term{Mg.Made1(M, k, q, a, A), Equal.cong(Mg.Names, Bk.Term, z => Mg.Made1(z, k, q, a, A), M, N, e)}
