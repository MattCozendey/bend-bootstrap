import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B

import ./store_mk.bend as Mk

import ./known_terms.bend as KT
import ./store_raw.bend as Rw
import ./store_loose.bend as Lo
import ../../../Shared/proofs/u32.bend as U321
import ./kind_view.bend as Kv

# Terms are made
# ==============

# Kinds
# -----

def form_no(-G: Type, +x: Nat, +y: Nat, f: {x == y : Nat}, e: {Nat.is_eq(x, y) == False{} : Bool}) -> G:
  Ar.no(G, Equal.trans(Bool, False{}, Nat.is_eq(x, y), True{}, Equal.sym(Bool, Nat.is_eq(x, y), False{}, e), (%f : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))))

type KindOk<-k: Nat> is Data:
  KindOk{fi: {N.fits(32n, k) == True{} : Bool}, f5: {B.Fits(5n, U.U(k)) == True{} : Bool}, no: {U32.is_eq(U.U(k), 24) == False{} : Bool}}

def kind_ok_v(-k: Nat, v: Kv.KView<k>, f: {Nat.is_eq(Mg.Form(k), 7n) == False{} : Bool}) -> KindOk<k>:
  match v:
    case Kv.KV.f0{w, _}: Kv.elim_k0(k, k0 => KindOk<k0>, w, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}})
    case Kv.KV.f1{w, _}: Kv.elim_k1(k, k0 => KindOk<k0>, w, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}})
    case Kv.KV.f2{w, _}: Kv.elim_k2(k, k0 => KindOk<k0>, w, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}})
    case Kv.KV.f3{w, _}: Kv.elim_k3(k, k0 => KindOk<k0>, w, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}})
    case Kv.KV.f4{e, _}: %Equal.sym(Nat, k, 11n, e) : KindOk<_>; KindOk{{==}, {==}, {==}}
    case Kv.KV.f5{w, _}: Kv.elim_k5(k, k0 => KindOk<k0>, w, KindOk{{==}, {==}, {==}}, KindOk{{==}, {==}, {==}})
    case Kv.KV.f6{e, _}: %Equal.sym(Nat, k, 20n, e) : KindOk<_>; KindOk{{==}, {==}, {==}}
    case Kv.KV.f7{_, ef}: Ar.no(KindOk<k>, Equal.sym(Bool, True{}, False{}, (%ef : {Nat.is_eq(_, 7n) == False{} : Bool}; f)))

def kind_ok(+k: Nat, f: {Nat.is_eq(Mg.Form(k), 7n) == False{} : Bool}) -> KindOk<k>:
  kind_ok_v(k, Kv.k_view(k), f)

def loose_two(+k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, +Y: Bk.Term, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))) : Nat}:
  +z = Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
  Kv.on_form3(k, k => {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))) : Nat}, f, z, z, z, {==}, z, z, {==}, {==})

def loose_one(+k: Nat, -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(k)) : Nat}:
  +z = Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X)))
  Kv.on_form1_eq(k, k => {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(k)) : Nat}, f, {==}, z, z)

def loose_three(+k: Nat, -X: Bk.Term, +Y: Bk.Term, -Z: Bk.Term, f: {Mg.Form(k) == 5n : Nat}) -> {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))), Mg.Term.loose(Z)) :
  Nat}: Kv.on_form5_eq(k, k => {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))), Mg.Term.loose(Z)) : Nat}, f, {==}, Equal.cong(Nat, Nat, y => Mg.Most(Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Z)), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y)))))

def below_two(+k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -l: Nat, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) :
  Bool}: Kv.on_form3(k, k => {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, f, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def below_one(+k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -l: Nat, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) :
  Bool}: Kv.on_form1_eq(k, k => {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}, f, {==}, {==}, {==})

def below_three(+k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -l: Nat, f: {Mg.Form(k) == 5n : Nat}) -> {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) :
  Bool}: Kv.on_form5_eq(k, k => {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, f, {==}, {==})

def quan_two(+k: Nat, -N: Mg.Names, +m: U32, +q: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, +e: {S.Quan.of(m) == S.Quan.of(q) : U32}, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Made2(N, k, q, a, X, Y) == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}:
  +s = Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)
  Kv.on_form3(k, k => {Mg.Made2(N, k, q, a, X, Y) == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}, f, Equal.cong(U32, Bk.Term, z => Bk.Term.App{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), s), Equal.cong(U32, Bk.Term, z => Bk.Term.App{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), s), {==}, Equal.cong(U32, Bk.Term, z => Bk.Term.Let{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), s), {==}, Equal.cong(U32, Bk.Term, z => Bk.Term.Tup{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), s), Equal.cong(U32, Bk.Term, z => Bk.Term.All{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), s), Equal.cong(U32, Bk.Term, z => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), s))

def quan_one(+k: Nat, -N: Mg.Names, +m: U32, +q: U32, -a: U32, -X: Bk.Term, e: {S.Quan.of(m) == S.Quan.of(q) : U32}, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Made1(N, k, q, a, X) == Mg.Made1(N, k, m, a, X) :
  Bk.Term}: Kv.on_form1_eq(k, k => {Mg.Made1(N, k, q, a, X) == Mg.Made1(N, k, m, a, X) : Bk.Term}, f, Equal.cong(U32, Bk.Term, z => Bk.Term.Lam{Mg.Quan.up(U32.to_nat(z)), X}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e)), {==}, {==})

def ab_named_v(-k: Nat, v: Kv.KView<k>, -m: U32, -q: U32, -a: U32, -Y: Bk.Term, +e: {S.Mask.named(m) == S.Mask.named(q) : Bool}, h: {Mg.Row.ab.ok(k, q, a, Y) == True{} : Bool}) -> {Mg.Row.ab.ok(k, m, a, Y) == True{} : Bool}:
  match v:
    case Kv.KV.f0{w, _}: Kv.elim_k0(k, k0 => {Mg.Row.ab.ok(k0, q, a, Y) == True{} : Bool} -> {Mg.Row.ab.ok(k0, m, a, Y) == True{} : Bool}, w, h0 => h0, h0 => h0, h0 => h0, h0 => h0, h0 => h0, h0 => h0)(h)
    case Kv.KV.f1{w, _}: Kv.elim_k1(k, k0 => {Mg.Row.ab.ok(k0, q, a, Y) == True{} : Bool} -> {Mg.Row.ab.ok(k0, m, a, Y) == True{} : Bool}, w, h0 => h0, h0 => h0, h0 => h0)(h)
    case Kv.KV.f2{w, _}: Kv.elim_k2(k, k0 => {Mg.Row.ab.ok(k0, q, a, Y) == True{} : Bool} -> {Mg.Row.ab.ok(k0, m, a, Y) == True{} : Bool}, w, h0 => h0, h0 => h0)(h)
    case Kv.KV.f3{w, _}: Kv.elim_k3(k, k0 => {Mg.Row.ab.ok(k0, q, a, Y) == True{} : Bool} -> {Mg.Row.ab.ok(k0, m, a, Y) == True{} : Bool}, w, h0 => h0, h0 => h0, h0 => h0, h0 => h0, h0 => h0, h0 => h0, h0 => (%Equal.sym(Bool, S.Mask.named(m), S.Mask.named(q), e) : {Bool.or(_, Mg.Term.lacks(Y, 0n)) == True{} : Bool}; h0), h0 => (%Equal.sym(Bool, S.Mask.named(m), S.Mask.named(q), e) : {Bool.or(_, Mg.Term.lacks(Y, 0n)) == True{} : Bool}; h0))(h)
    case Kv.KV.f4{+e0, _}: %Equal.sym(Nat, k, 11n, e0) : {Mg.Row.ab.ok(_, m, a, Y) == True{} : Bool}; (%e0 : {Mg.Row.ab.ok(_, q, a, Y) == True{} : Bool}; h)
    case Kv.KV.f5{w, _}: Kv.elim_k5(k, k0 => {Mg.Row.ab.ok(k0, q, a, Y) == True{} : Bool} -> {Mg.Row.ab.ok(k0, m, a, Y) == True{} : Bool}, w, h0 => h0, h0 => h0)(h)
    case Kv.KV.f6{+e0, _}: %Equal.sym(Nat, k, 20n, e0) : {Mg.Row.ab.ok(_, m, a, Y) == True{} : Bool}; (%e0 : {Mg.Row.ab.ok(_, q, a, Y) == True{} : Bool}; h)
    case Kv.KV.f7{w, _}:
      match w:
        case Kv.K7.k0{+e0}: %Equal.sym(Nat, k, 0n, e0) : {Mg.Row.ab.ok(_, m, a, Y) == True{} : Bool}; (%e0 : {Mg.Row.ab.ok(_, q, a, Y) == True{} : Bool}; h)
        case Kv.K7.k24{+j, +e0}: %Equal.sym(Nat, k, 24n+j, e0) : {Mg.Row.ab.ok(_, m, a, Y) == True{} : Bool}; (%e0 : {Mg.Row.ab.ok(_, q, a, Y) == True{} : Bool}; h)

def ab_named(+k: Nat, -m: U32, -q: U32, -a: U32, -Y: Bk.Term, +e: {S.Mask.named(m) == S.Mask.named(q) : Bool}, h: {Mg.Row.ab.ok(k, q, a, Y) == True{} : Bool}) -> {Mg.Row.ab.ok(k, m, a, Y) == True{} :
  Bool}: ab_named_v(k, Kv.k_view(k), m, q, a, Y, e, h)

# Bit 31
# ------

# with no bit 31, no free variable is in T
def Old(-t: U32, -T: Bk.Term) -> Data:
  {Bool.or(Mg.Ref.is_new(t), Mg.Term.below(T, 0n)) == True{} : Bool}

def new_or(+x: U32, +y: U32) -> {Mg.Ref.is_new(U32.or(x, y)) == Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)) :
  Bool}: %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), B.Top(U32.or(x, y)), B.is_top(U32.or(x, y))) : {_ == Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)) : Bool}; %Equal.sym(Bool, Mg.Ref.is_new(x), B.Top(x), B.is_top(x)) : {B.Top(U32.or(x, y)) == Bool.or(_, Mg.Ref.is_new(y)) : Bool}; %Equal.sym(Bool, Mg.Ref.is_new(y), B.Top(y), B.is_top(y)) : {B.Top(U32.or(x, y)) == Bool.or(B.Top(x), _) : Bool}; B.top_or(x, y)

def old_bits(p: Bool, -q: Bool, -a: Bool, -b: Bool, h: {Bool.or(p, a) == True{} : Bool}, g: {Bool.or(q, b) == True{} : Bool}) -> {Bool.or(Bool.or(p, q), Bool.and(a, b)) == True{} : Bool}:
  match p:
    case True{}: {==}
    case False{}: %Equal.sym(Bool, a, True{}, h) : {Bool.or(q, Bool.and(_, b)) == True{} : Bool}; g

# of two numbers
def old_or(+x: U32, +y: U32, -a: Bool, -b: Bool, h: {Bool.or(Mg.Ref.is_new(x), a) == True{} : Bool}, g: {Bool.or(Mg.Ref.is_new(y), b) == True{} : Bool}) -> {Bool.or(Mg.Ref.is_new(U32.or(x, y)), Bool.and(a, b)) == True{} :
  Bool}: %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)), new_or(x, y)) : {Bool.or(_, Bool.and(a, b)) == True{} : Bool}; old_bits(Mg.Ref.is_new(x), Mg.Ref.is_new(y), a, b, h, g)

def older_bits(p: Bool, -q: Bool, -k: Bool, h: {Bool.or(k, Bool.not(p)) == True{} : Bool}, g: {Bool.or(k, Bool.not(q)) == True{} : Bool}) -> {Bool.or(k, Bool.not(Bool.or(p, q))) == True{} : Bool}:
  match p:
    case True{}: h
    case False{}: g

def older_or(+x: U32, +y: U32, -k: Bool, h: {Bool.or(k, Bool.not(Mg.Ref.is_new(x))) == True{} : Bool}, g: {Bool.or(k, Bool.not(Mg.Ref.is_new(y))) == True{} : Bool}) -> {Bool.or(k, Bool.not(Mg.Ref.is_new(U32.or(x, y)))) == True{} :
  Bool}: %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)), new_or(x, y)) : {Bool.or(k, Bool.not(_)) == True{} : Bool}; older_bits(Mg.Ref.is_new(x), Mg.Ref.is_new(y), k, h, g)

# a part that is 0
def older_zero(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>) -> St.Older(c, 0):
  match kn:
    case Mk.Knows{x, e}: %e : {Bool.or(_, True{}) == True{} : Bool}; Mk.or_true(x)

def new_no(q: Bool, -r: Bool, h: {Bool.not(q) == True{} : Bool}, g: {Bool.or(q, r) == True{} : Bool}) -> {r == True{} : Bool}:
  match q:
    case True{}: Ar.no({r == True{} : Bool}, h)
    case False{}: g

def new_go(p: Bool, +q: Bool, -r: Bool, h: {Bool.or(p, Bool.not(q)) == True{} : Bool}, g: {Bool.or(q, r) == True{} : Bool}) -> {Bool.or(p, r) == True{} : Bool}:
  match p:
    case True{}: {==}
    case False{}: new_no(q, r, h, g)

# or with 0
def old_right(+b: U32, -d: Bool, h: {Bool.or(Mg.Ref.is_new(b), d) == True{} : Bool}) -> {Bool.or(Mg.Ref.is_new(U32.or(b, 0)), d) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(b, 0)), Bool.or(Mg.Ref.is_new(b), Mg.Ref.is_new(0)), new_or(b, 0)) : {Bool.or(_, d) == True{} : Bool}
  %Equal.sym(Bool, Bool.or(Mg.Ref.is_new(b), False{}), Mg.Ref.is_new(b), K.or.f(Mg.Ref.is_new(b))) : {Bool.or(_, d) == True{} : Bool}
  h

# A term that S.Mk makes
# ----------------------

# the number is one of X; or no step is left
type Done<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -X: Bk.Term> is Data:
  Done.dead{-w2: Mg.Rows, m2: St.M, e: {r == (St.st(m2), S.RFL()) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, S.RFL()), el: {U32.is_zero(St.M.left(m2)) == True{} : Bool}}
  Done.yes{-w2: Mg.Rows, m2: St.M, t: U32, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, t), pt: St.Is(c, w2, t, X)}

# the row of X, whose mask has the quantity of q
type Row<-w: Mg.Rows, -t: U32, -q: U32, -k: Nat, -a: U32, -b: U32, -c: U32, -X: Bk.Term> is Data:
  Row{mm: U32, ek: {Mg.Knd(t) == k : Nat}, eq: {S.Quan.of(mm) == S.Quan.of(q) : U32}, en: {S.Mask.named(mm) == S.Mask.named(q) : Bool}, r: Mg.Rowed<w, t, mm, a, b, c, X>}

type Built<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -q: U32, -k: Nat, -a: U32, -b: U32, -c3: U32, -X: Bk.Term> is Data:
  Built.dead{-w2: Mg.Rows, m2: St.M, e: {r == (St.st(m2), S.RFL()) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, S.RFL()), el: {U32.is_zero(St.M.left(m2)) == True{} : Bool}}
  Built.yes{-w2: Mg.Rows, m2: St.M, t: U32, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, ol: St.Older(c, t), g: Row<w2, t, q, k, a, b, c3, X>}

def built(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: U32, -k: Nat, +ku: U32, eku: {U32.to_nat(ku) == k : Nat}, +a: U32, +b: U32, +c3: U32, +l: U32, -X: Bk.Term, nl: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}, bl: Old(U32.or(a, U32.or(b, c3)), X), mi: B.MaskIs<B.Mask.of(q, l, ku), q, l, ku>, w1: Rw.Raw<c, w, m, r, B.Mask.of(q, l, ku), ku, l, a, b, c3>) -> Built<c, w, m, r, q, k, a, b, c3, X>:
  match mi w1:
    case _ Rw.Raw{w2, m2, t, e, ok, la, ol, Rw.Gave.dead{+et, el}, _}: Built.dead{w2, m2, (%et : {r == (St.st(m2), _) : S.St & U32}; e), ok, la, (%et : St.Older(c, _); ol), el}
    case B.MaskIs{ek, +em, eq, en} Rw.Raw{w2, m2, +t, e, ok, la, ol, Rw.Gave.yes{nz, in, +km, lm, nw}, _}: Built.yes{w2, m2, t, e, ok, la, ol, Row{B.Mask.of(q, l, ku), (%Equal.sym(U32, S.Ref.kind(t), ku, km) : {U32.to_nat(_) == k : Nat}; eku), eq, en, Mg.Rowed{in, Equal.trans(U32, U32.shrn(B.Mask.of(q, l, ku), 27n), ku, S.Ref.kind(t), ek, Equal.sym(U32, S.Ref.kind(t), ku, km)), (%Equal.sym(U32, S.Mask.loose(B.Mask.of(q, l, ku)), l, em) : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm), (%Equal.sym(U32, S.Mask.loose(B.Mask.of(q, l, ku)), l, em) : {U32.to_nat(_) == Mg.Term.loose(X) : Nat}; nl), new_go(Mg.Ref.is_new(t), Mg.Ref.is_new(U32.or(a, U32.or(b, c3))), Mg.Term.below(X, 0n), nw, bl)}}}

def build(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +c3: U32, +l: U32, -X: Bk.Term, hq: {S.Mask.keep(q) == q : U32}, kp: KindOk<k>, nl: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}, +fl: {B.Fits(24n, l) == True{} : Bool}, hn: St.Older(c, U32.or(a, U32.or(b, c3))), bl: Old(U32.or(a, U32.or(b, c3)), X)) -> Built<c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, c3, l), q, k, a, b, c3, X>:
  match kp:
    case KindOk{fi, +f5, no}:
      +hq2 = hq
      built(c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, c3, l), q, k, U.U(k), U321.to.from(k, fi), a, b, c3, l, X, nl, bl, B.mask_is(q, l, U.U(k), hq2, B.shape24(l, fl, B.bits(l)), B.shape5(U.U(k), f5, B.bits(U.U(k)))), Rw.raw(c, w, m, ok, q, a, b, c3, U.U(k), l, hq2, f5, fl, hn, (%Equal.sym(Bool, U32.is_eq(U.U(k), 24), False{}, no) : {Bool.or(Bool.not(_), S.Ref.is_closed(b)) == True{} : Bool}; {==})))

def up(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> St.Is(c, w2, t, T):
  match a:
    case St.Later{x, dd, em, eo, ed}: Mg.Is.up(St.Ctx.N(c), w, w2, x, t, T, p)

def not7(-k: Nat, -j: Nat, f: {Mg.Form(k) == j : Nat}, e: {Nat.is_eq(j, 7n) == False{} : Bool}) -> {Nat.is_eq(Mg.Form(k), 7n) == False{} :
  Bool}: %Equal.sym(Nat, Mg.Form(k), j, f) : {Nat.is_eq(_, 7n) == False{} : Bool}; e

# Two parts
# ---------

def dep_fits_v(-k: Nat, v: Kv.KView<k>) -> {N.fits(32n, Mg.Dep(k)) == True{} : Bool}:
  match v:
    case Kv.KV.f0{w, _}: Kv.elim_k0(k, k0 => {N.fits(32n, Mg.Dep(k0)) == True{} : Bool}, w, {==}, {==}, {==}, {==}, {==}, {==})
    case Kv.KV.f1{w, _}: Kv.elim_k1(k, k0 => {N.fits(32n, Mg.Dep(k0)) == True{} : Bool}, w, {==}, {==}, {==})
    case Kv.KV.f2{w, _}: Kv.elim_k2(k, k0 => {N.fits(32n, Mg.Dep(k0)) == True{} : Bool}, w, {==}, {==})
    case Kv.KV.f3{w, _}: Kv.elim_k3(k, k0 => {N.fits(32n, Mg.Dep(k0)) == True{} : Bool}, w, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Kv.KV.f4{e, _}: %Equal.sym(Nat, k, 11n, e) : {N.fits(32n, Mg.Dep(_)) == True{} : Bool}; {==}
    case Kv.KV.f5{w, _}: Kv.elim_k5(k, k0 => {N.fits(32n, Mg.Dep(k0)) == True{} : Bool}, w, {==}, {==})
    case Kv.KV.f6{e, _}: %Equal.sym(Nat, k, 20n, e) : {N.fits(32n, Mg.Dep(_)) == True{} : Bool}; {==}
    case Kv.KV.f7{w, _}:
      match w:
        case Kv.K7.k0{e}: %Equal.sym(Nat, k, 0n, e) : {N.fits(32n, Mg.Dep(_)) == True{} : Bool}; {==}
        case Kv.K7.k24{+j, e}: %Equal.sym(Nat, k, 24n+j, e) : {N.fits(32n, Mg.Dep(_)) == True{} : Bool}; {==}

def dep_fits(+k: Nat) -> {N.fits(32n, Mg.Dep(k)) == True{} :
  Bool}: dep_fits_v(k, Kv.k_view(k))

def two_row(-c: St.Ctx, -w: Mg.Rows, +t: U32, +q: U32, +k: Nat, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +f: {Mg.Form(k) == 3n : Nat}, hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), g: Row<w, t, q, k, a, b, 0, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>) -> St.Is(c, w, t, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)):
  match g:
    case Row{+mm, +ek, eq, en, r}: Mg.Is.ab{mm, a, b, 0, A, D, (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Form(_) == 3n : Nat}; f), r, pa, pb, (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Row.ab.ok(_, mm, a, D) == True{} : Bool}; ab_named(k, mm, q, a, D, en, hb)), (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Made2(St.Ctx.N(c), k, q, a, A, D) == Mg.Made2(St.Ctx.N(c), _, mm, a, A, D) : Bk.Term}; quan_two(k, St.Ctx.N(c), mm, q, a, A, D, eq, f))}

def two_done(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: U32, +k: Nat, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, f: {Mg.Form(k) == 3n : Nat}, hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), g: Built<c, w, m, r, q, k, a, b, 0, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>) -> Done<c, w, m, r, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>:
  match g:
    case Built.dead{w2, m2, e, ok, la, ol, el}: Done.dead{w2, m2, e, ok, la, ol, el}
    case Built.yes{w2, +m2, +t, e, ok, +la, ol, g}: Done.yes{w2, m2, t, e, ok, la, ol, two_row(c, w2, t, q, k, a, b, A, D, f, hb, up(c, w, m, w2, m2, la, a, A, pa), up(c, w, m, w2, m2, la, b, D, pb), g)}

def two_pair(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +f: {Mg.Form(k) == 3n : Nat}, hq: {S.Mask.keep(q) == q : U32}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Old(a, A), nb: Old(b, D), hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool}, -r: S.St & U32, l: Lo.Loosed<m, r, Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), Mg.Dep(k)))>) -> Done<c, w, m, S.Mk.two.at(r, U.U(k), q, a, b), Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>:
  match l:
    case Lo.Loosed{+l, e, nl, fl}: %Equal.sym(S.St & U32, r, (St.st(m), l), e) : Done<c, w, m, S.Mk.two.at(_, U.U(k), q, a, b), Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>; two_done(c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, 0, l), q, k, a, b, A, D, f, hb, pa, pb, build(c, w, m, ok, k, q, a, b, 0, l, Mg.Made2(St.Ctx.N(c), k, q, a, A, D), hq, kind_ok(k, not7(k, 3n, f, {==})), (%Equal.sym(Nat, Mg.Term.loose(Mg.Made2(St.Ctx.N(c), k, q, a, A, D)), Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), Mg.Dep(k))), loose_two(k, St.Ctx.N(c), q, a, A, D, f)) : {U32.to_nat(l) == _ : Nat}; nl), fl, older_or(a, U32.or(b, 0), St.Ctx.checks(c), oa, older_or(b, 0, St.Ctx.checks(c), ob, older_zero(c, Mk.knows(c, w, m, ok)))), (%Equal.sym(Bool, Mg.Term.below(Mg.Made2(St.Ctx.N(c), k, q, a, A, D), 0n), Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(D, 0n)), below_two(k, St.Ctx.N(c), q, a, A, D, 0n, f)) : {Bool.or(Mg.Ref.is_new(U32.or(a, U32.or(b, 0))), _) == True{} : Bool}; old_or(a, U32.or(b, 0), Mg.Term.below(A, 0n), Mg.Term.below(D, 0n), na, old_right(b, Mg.Term.below(D, 0n), nb)))))

def two(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +f: {Mg.Form(k) == 3n : Nat}, hq: {S.Mask.keep(q) == q : U32}, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Old(a, A), nb: Old(b, D), hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool}) -> Done<c, w, m, S.Mk.two(St.st(m), U.U(k), q, a, b, U.U(Mg.Dep(k))), Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>:
  two_pair(c, w, m, ok, k, q, a, b, A, D, f, hq, pa, pb, oa, ob, na, nb, hb, S.Loose.pair(St.st(m), a, b, U.U(Mg.Dep(k))), Lo.pair(m, a, b, Mg.Dep(k), dep_fits(k), Mg.Term.loose(A), Mg.Term.loose(D), Lo.weigh(c, w, m, ok, a, A, pa), Lo.weigh(c, w, m, ok, b, D, pb)))

# The names of a good state
# -------------------------

type Names<-N: Mg.Names> is Data:
  Names{M: Mg.Names, e: {M == N : Mg.Names}}

def names(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Names<St.Ctx.N(c)>:
  match ok:
    case St.Ok{St.NamesOk{k0, more, eq, df, so}, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}: Names{Con{k0, List.append(&2, Mg.Name, KT.Kt.names(), more)}, Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, List.append(&2, Mg.Name, KT.Kt.names(), more)}, eq)}

# a term of these names
type Term<-X: Bk.Term> is Data:
  Term{T: Bk.Term, e: {T == X : Bk.Term}}

def term_two(-N: Mg.Names, n: Names<N>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term, +B: Bk.Term) -> Term<Mg.Made2(N, k, q, a, A, B)>:
  match n:
    case Names{+M, e}: Term{Mg.Made2(M, k, q, a, A, B), Equal.cong(Mg.Names, Bk.Term, z => Mg.Made2(z, k, q, a, A, B), M, N, e)}

def term_one(-N: Mg.Names, n: Names<N>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term) -> Term<Mg.Made1(N, k, q, a, A)>:
  match n:
    case Names{+M, e}: Term{Mg.Made1(M, k, q, a, A), Equal.cong(Mg.Names, Bk.Term, z => Mg.Made1(z, k, q, a, A), M, N, e)}
