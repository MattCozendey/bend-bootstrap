import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./store_chain.bend as Ch

import ./store_fill.bend as Fi

import ./store_grow.bend as Gr

import ./store_mk.bend as Mk

import ./known_terms.bend as KT
import ./store_raw.bend as Rw
import ./store_loose.bend as Lo

# Terms are made
# ==============

# Kinds
# -----

def form_no(-G: Type, +x: Nat, +y: Nat, f: {x == y : Nat}, e: {Nat.is_eq(x, y) == False{} : Bool}) -> G:
  Ar.no(G, Equal.trans(Bool, False{}, Nat.is_eq(x, y), True{}, Equal.sym(Bool, Nat.is_eq(x, y), False{}, e), (%f : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))))

type KindOk<-k: Nat> is Data:
  KindOk{fi: {N.fits(32n, k) == True{} : Bool}, f5: {B.Fits(5n, U.U(k)) == True{} : Bool}, no: {U32.is_eq(U.U(k), 24) == False{} : Bool}}

def kind_ok(k: Nat, f: {Nat.is_eq(Mg.Form(k), 7n) == False{} : Bool}) -> KindOk<k>:
  match k:
    case 0n:
      Ar.no(KindOk<0n>, Equal.sym(Bool, True{}, False{}, f))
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
      Ar.no(KindOk<24n+j>, Equal.sym(Bool, True{}, False{}, f))

def loose_two(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, +Y: Bk.Term, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Term.loose(Mg.Made2(N, k, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))) : Nat}:
  match k:
    case 0n:
      form_no({Mg.Term.loose(Mg.Made2(N, 0n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(0n))) : Nat}, 7n, 3n, f, {==})
    case 1n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 2n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 3n:
      form_no({Mg.Term.loose(Mg.Made2(N, 3n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(3n))) : Nat}, 0n, 3n, f, {==})
    case 4n:
      form_no({Mg.Term.loose(Mg.Made2(N, 4n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(4n))) : Nat}, 2n, 3n, f, {==})
    case 5n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 6n:
      {==}
    case 7n:
      form_no({Mg.Term.loose(Mg.Made2(N, 7n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(7n))) : Nat}, 5n, 3n, f, {==})
    case 8n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 9n:
      form_no({Mg.Term.loose(Mg.Made2(N, 9n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(9n))) : Nat}, 1n, 3n, f, {==})
    case 10n:
      form_no({Mg.Term.loose(Mg.Made2(N, 10n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(10n))) : Nat}, 1n, 3n, f, {==})
    case 11n:
      form_no({Mg.Term.loose(Mg.Made2(N, 11n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(11n))) : Nat}, 4n, 3n, f, {==})
    case 12n:
      form_no({Mg.Term.loose(Mg.Made2(N, 12n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(12n))) : Nat}, 0n, 3n, f, {==})
    case 13n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 14n:
      form_no({Mg.Term.loose(Mg.Made2(N, 14n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(14n))) : Nat}, 2n, 3n, f, {==})
    case 15n:
      form_no({Mg.Term.loose(Mg.Made2(N, 15n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(15n))) : Nat}, 0n, 3n, f, {==})
    case 16n:
      form_no({Mg.Term.loose(Mg.Made2(N, 16n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(16n))) : Nat}, 0n, 3n, f, {==})
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      form_no({Mg.Term.loose(Mg.Made2(N, 19n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(19n))) : Nat}, 1n, 3n, f, {==})
    case 20n:
      form_no({Mg.Term.loose(Mg.Made2(N, 20n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(20n))) : Nat}, 6n, 3n, f, {==})
    case 21n:
      form_no({Mg.Term.loose(Mg.Made2(N, 21n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(21n))) : Nat}, 5n, 3n, f, {==})
    case 22n:
      form_no({Mg.Term.loose(Mg.Made2(N, 22n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(22n))) : Nat}, 0n, 3n, f, {==})
    case 23n:
      form_no({Mg.Term.loose(Mg.Made2(N, 23n, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(23n))) : Nat}, 0n, 3n, f, {==})
    case 24n+j:
      form_no({Mg.Term.loose(Mg.Made2(N, 24n+j, m, a, X, Y)) == Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(24n+j))) : Nat}, 7n, 3n, f, {==})

def loose_one(k: Nat, -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Term.loose(Mg.Made1(N, k, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(k)) : Nat}:
  match k:
    case 0n:
      form_no({Mg.Term.loose(Mg.Made1(N, 0n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(0n)) : Nat}, 7n, 1n, f, {==})
    case 1n:
      form_no({Mg.Term.loose(Mg.Made1(N, 1n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(1n)) : Nat}, 3n, 1n, f, {==})
    case 2n:
      form_no({Mg.Term.loose(Mg.Made1(N, 2n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(2n)) : Nat}, 3n, 1n, f, {==})
    case 3n:
      form_no({Mg.Term.loose(Mg.Made1(N, 3n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(3n)) : Nat}, 0n, 1n, f, {==})
    case 4n:
      form_no({Mg.Term.loose(Mg.Made1(N, 4n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(4n)) : Nat}, 2n, 1n, f, {==})
    case 5n:
      form_no({Mg.Term.loose(Mg.Made1(N, 5n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(5n)) : Nat}, 3n, 1n, f, {==})
    case 6n:
      form_no({Mg.Term.loose(Mg.Made1(N, 6n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(6n)) : Nat}, 3n, 1n, f, {==})
    case 7n:
      form_no({Mg.Term.loose(Mg.Made1(N, 7n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(7n)) : Nat}, 5n, 1n, f, {==})
    case 8n:
      form_no({Mg.Term.loose(Mg.Made1(N, 8n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(8n)) : Nat}, 3n, 1n, f, {==})
    case 9n:
      {==}
    case 10n:
      Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X)))
    case 11n:
      form_no({Mg.Term.loose(Mg.Made1(N, 11n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(11n)) : Nat}, 4n, 1n, f, {==})
    case 12n:
      form_no({Mg.Term.loose(Mg.Made1(N, 12n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(12n)) : Nat}, 0n, 1n, f, {==})
    case 13n:
      form_no({Mg.Term.loose(Mg.Made1(N, 13n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(13n)) : Nat}, 3n, 1n, f, {==})
    case 14n:
      form_no({Mg.Term.loose(Mg.Made1(N, 14n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(14n)) : Nat}, 2n, 1n, f, {==})
    case 15n:
      form_no({Mg.Term.loose(Mg.Made1(N, 15n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(15n)) : Nat}, 0n, 1n, f, {==})
    case 16n:
      form_no({Mg.Term.loose(Mg.Made1(N, 16n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(16n)) : Nat}, 0n, 1n, f, {==})
    case 17n:
      form_no({Mg.Term.loose(Mg.Made1(N, 17n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(17n)) : Nat}, 3n, 1n, f, {==})
    case 18n:
      form_no({Mg.Term.loose(Mg.Made1(N, 18n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(18n)) : Nat}, 3n, 1n, f, {==})
    case 19n:
      Equal.sym(Nat, Nat.sub(Mg.Term.loose(X), 0n), Mg.Term.loose(X), K.sub.zero(Mg.Term.loose(X)))
    case 20n:
      form_no({Mg.Term.loose(Mg.Made1(N, 20n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(20n)) : Nat}, 6n, 1n, f, {==})
    case 21n:
      form_no({Mg.Term.loose(Mg.Made1(N, 21n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(21n)) : Nat}, 5n, 1n, f, {==})
    case 22n:
      form_no({Mg.Term.loose(Mg.Made1(N, 22n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(22n)) : Nat}, 0n, 1n, f, {==})
    case 23n:
      form_no({Mg.Term.loose(Mg.Made1(N, 23n, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(23n)) : Nat}, 0n, 1n, f, {==})
    case 24n+j:
      form_no({Mg.Term.loose(Mg.Made1(N, 24n+j, m, a, X)) == Nat.sub(Mg.Term.loose(X), Mg.Dep(24n+j)) : Nat}, 7n, 1n, f, {==})

def loose_three(k: Nat, -X: Bk.Term, +Y: Bk.Term, -Z: Bk.Term, f: {Mg.Form(k) == 5n : Nat}) -> {Mg.Term.loose(Mg.Made3(k, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(k))), Mg.Term.loose(Z)) : Nat}:
  match k:
    case 0n:
      form_no({Mg.Term.loose(Mg.Made3(0n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(0n))), Mg.Term.loose(Z)) : Nat}, 7n, 5n, f, {==})
    case 1n:
      form_no({Mg.Term.loose(Mg.Made3(1n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(1n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 2n:
      form_no({Mg.Term.loose(Mg.Made3(2n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(2n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 3n:
      form_no({Mg.Term.loose(Mg.Made3(3n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(3n))), Mg.Term.loose(Z)) : Nat}, 0n, 5n, f, {==})
    case 4n:
      form_no({Mg.Term.loose(Mg.Made3(4n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(4n))), Mg.Term.loose(Z)) : Nat}, 2n, 5n, f, {==})
    case 5n:
      form_no({Mg.Term.loose(Mg.Made3(5n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(5n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 6n:
      form_no({Mg.Term.loose(Mg.Made3(6n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(6n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 7n:
      {==}
    case 8n:
      form_no({Mg.Term.loose(Mg.Made3(8n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(8n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 9n:
      form_no({Mg.Term.loose(Mg.Made3(9n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(9n))), Mg.Term.loose(Z)) : Nat}, 1n, 5n, f, {==})
    case 10n:
      form_no({Mg.Term.loose(Mg.Made3(10n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(10n))), Mg.Term.loose(Z)) : Nat}, 1n, 5n, f, {==})
    case 11n:
      form_no({Mg.Term.loose(Mg.Made3(11n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(11n))), Mg.Term.loose(Z)) : Nat}, 4n, 5n, f, {==})
    case 12n:
      form_no({Mg.Term.loose(Mg.Made3(12n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(12n))), Mg.Term.loose(Z)) : Nat}, 0n, 5n, f, {==})
    case 13n:
      form_no({Mg.Term.loose(Mg.Made3(13n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(13n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 14n:
      form_no({Mg.Term.loose(Mg.Made3(14n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(14n))), Mg.Term.loose(Z)) : Nat}, 2n, 5n, f, {==})
    case 15n:
      form_no({Mg.Term.loose(Mg.Made3(15n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(15n))), Mg.Term.loose(Z)) : Nat}, 0n, 5n, f, {==})
    case 16n:
      form_no({Mg.Term.loose(Mg.Made3(16n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(16n))), Mg.Term.loose(Z)) : Nat}, 0n, 5n, f, {==})
    case 17n:
      form_no({Mg.Term.loose(Mg.Made3(17n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(17n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 18n:
      form_no({Mg.Term.loose(Mg.Made3(18n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(18n))), Mg.Term.loose(Z)) : Nat}, 3n, 5n, f, {==})
    case 19n:
      form_no({Mg.Term.loose(Mg.Made3(19n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(19n))), Mg.Term.loose(Z)) : Nat}, 1n, 5n, f, {==})
    case 20n:
      form_no({Mg.Term.loose(Mg.Made3(20n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(20n))), Mg.Term.loose(Z)) : Nat}, 6n, 5n, f, {==})
    case 21n:
      Equal.cong(Nat, Nat, y => Mg.Most(Mg.Most(Mg.Term.loose(X), y), Mg.Term.loose(Z)), Mg.Term.loose(Y), Nat.sub(Mg.Term.loose(Y), 0n), Equal.sym(Nat, Nat.sub(Mg.Term.loose(Y), 0n), Mg.Term.loose(Y), K.sub.zero(Mg.Term.loose(Y))))
    case 22n:
      form_no({Mg.Term.loose(Mg.Made3(22n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(22n))), Mg.Term.loose(Z)) : Nat}, 0n, 5n, f, {==})
    case 23n:
      form_no({Mg.Term.loose(Mg.Made3(23n, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(23n))), Mg.Term.loose(Z)) : Nat}, 0n, 5n, f, {==})
    case 24n+j:
      form_no({Mg.Term.loose(Mg.Made3(24n+j, X, Y, Z)) == Mg.Most(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Mg.Dep(24n+j))), Mg.Term.loose(Z)) : Nat}, 7n, 5n, f, {==})

def below_two(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -l: Nat, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}:
  match k:
    case 0n:
      form_no({Mg.Term.below(Mg.Made2(N, 0n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 7n, 3n, f, {==})
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      form_no({Mg.Term.below(Mg.Made2(N, 3n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 0n, 3n, f, {==})
    case 4n:
      form_no({Mg.Term.below(Mg.Made2(N, 4n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 2n, 3n, f, {==})
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      form_no({Mg.Term.below(Mg.Made2(N, 7n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 5n, 3n, f, {==})
    case 8n:
      {==}
    case 9n:
      form_no({Mg.Term.below(Mg.Made2(N, 9n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 1n, 3n, f, {==})
    case 10n:
      form_no({Mg.Term.below(Mg.Made2(N, 10n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 1n, 3n, f, {==})
    case 11n:
      form_no({Mg.Term.below(Mg.Made2(N, 11n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 4n, 3n, f, {==})
    case 12n:
      form_no({Mg.Term.below(Mg.Made2(N, 12n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 0n, 3n, f, {==})
    case 13n:
      {==}
    case 14n:
      form_no({Mg.Term.below(Mg.Made2(N, 14n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 2n, 3n, f, {==})
    case 15n:
      form_no({Mg.Term.below(Mg.Made2(N, 15n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 0n, 3n, f, {==})
    case 16n:
      form_no({Mg.Term.below(Mg.Made2(N, 16n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 0n, 3n, f, {==})
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      form_no({Mg.Term.below(Mg.Made2(N, 19n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 1n, 3n, f, {==})
    case 20n:
      form_no({Mg.Term.below(Mg.Made2(N, 20n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 6n, 3n, f, {==})
    case 21n:
      form_no({Mg.Term.below(Mg.Made2(N, 21n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 5n, 3n, f, {==})
    case 22n:
      form_no({Mg.Term.below(Mg.Made2(N, 22n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 0n, 3n, f, {==})
    case 23n:
      form_no({Mg.Term.below(Mg.Made2(N, 23n, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 0n, 3n, f, {==})
    case 24n+j:
      form_no({Mg.Term.below(Mg.Made2(N, 24n+j, m, a, X, Y), l) == Bool.and(Mg.Term.below(X, l), Mg.Term.below(Y, l)) : Bool}, 7n, 3n, f, {==})

def below_one(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -l: Nat, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Term.below(Mg.Made1(N, k, m, a, X), l) == Mg.Term.below(X, l) : Bool}:
  match k:
    case 0n:
      form_no({Mg.Term.below(Mg.Made1(N, 0n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 7n, 1n, f, {==})
    case 1n:
      form_no({Mg.Term.below(Mg.Made1(N, 1n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 2n:
      form_no({Mg.Term.below(Mg.Made1(N, 2n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 3n:
      form_no({Mg.Term.below(Mg.Made1(N, 3n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 0n, 1n, f, {==})
    case 4n:
      form_no({Mg.Term.below(Mg.Made1(N, 4n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 2n, 1n, f, {==})
    case 5n:
      form_no({Mg.Term.below(Mg.Made1(N, 5n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 6n:
      form_no({Mg.Term.below(Mg.Made1(N, 6n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 7n:
      form_no({Mg.Term.below(Mg.Made1(N, 7n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 5n, 1n, f, {==})
    case 8n:
      form_no({Mg.Term.below(Mg.Made1(N, 8n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      form_no({Mg.Term.below(Mg.Made1(N, 11n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 4n, 1n, f, {==})
    case 12n:
      form_no({Mg.Term.below(Mg.Made1(N, 12n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 0n, 1n, f, {==})
    case 13n:
      form_no({Mg.Term.below(Mg.Made1(N, 13n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 14n:
      form_no({Mg.Term.below(Mg.Made1(N, 14n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 2n, 1n, f, {==})
    case 15n:
      form_no({Mg.Term.below(Mg.Made1(N, 15n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 0n, 1n, f, {==})
    case 16n:
      form_no({Mg.Term.below(Mg.Made1(N, 16n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 0n, 1n, f, {==})
    case 17n:
      form_no({Mg.Term.below(Mg.Made1(N, 17n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 18n:
      form_no({Mg.Term.below(Mg.Made1(N, 18n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 3n, 1n, f, {==})
    case 19n:
      {==}
    case 20n:
      form_no({Mg.Term.below(Mg.Made1(N, 20n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 6n, 1n, f, {==})
    case 21n:
      form_no({Mg.Term.below(Mg.Made1(N, 21n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 5n, 1n, f, {==})
    case 22n:
      form_no({Mg.Term.below(Mg.Made1(N, 22n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 0n, 1n, f, {==})
    case 23n:
      form_no({Mg.Term.below(Mg.Made1(N, 23n, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 0n, 1n, f, {==})
    case 24n+j:
      form_no({Mg.Term.below(Mg.Made1(N, 24n+j, m, a, X), l) == Mg.Term.below(X, l) : Bool}, 7n, 1n, f, {==})

def below_three(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -l: Nat, f: {Mg.Form(k) == 5n : Nat}) -> {Mg.Term.below(Mg.Made3(k, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}:
  match k:
    case 0n:
      form_no({Mg.Term.below(Mg.Made3(0n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 7n, 5n, f, {==})
    case 1n:
      form_no({Mg.Term.below(Mg.Made3(1n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 2n:
      form_no({Mg.Term.below(Mg.Made3(2n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 3n:
      form_no({Mg.Term.below(Mg.Made3(3n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 0n, 5n, f, {==})
    case 4n:
      form_no({Mg.Term.below(Mg.Made3(4n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 2n, 5n, f, {==})
    case 5n:
      form_no({Mg.Term.below(Mg.Made3(5n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 6n:
      form_no({Mg.Term.below(Mg.Made3(6n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 7n:
      {==}
    case 8n:
      form_no({Mg.Term.below(Mg.Made3(8n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 9n:
      form_no({Mg.Term.below(Mg.Made3(9n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 1n, 5n, f, {==})
    case 10n:
      form_no({Mg.Term.below(Mg.Made3(10n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 1n, 5n, f, {==})
    case 11n:
      form_no({Mg.Term.below(Mg.Made3(11n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 4n, 5n, f, {==})
    case 12n:
      form_no({Mg.Term.below(Mg.Made3(12n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 0n, 5n, f, {==})
    case 13n:
      form_no({Mg.Term.below(Mg.Made3(13n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 14n:
      form_no({Mg.Term.below(Mg.Made3(14n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 2n, 5n, f, {==})
    case 15n:
      form_no({Mg.Term.below(Mg.Made3(15n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 0n, 5n, f, {==})
    case 16n:
      form_no({Mg.Term.below(Mg.Made3(16n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 0n, 5n, f, {==})
    case 17n:
      form_no({Mg.Term.below(Mg.Made3(17n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 18n:
      form_no({Mg.Term.below(Mg.Made3(18n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 3n, 5n, f, {==})
    case 19n:
      form_no({Mg.Term.below(Mg.Made3(19n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 1n, 5n, f, {==})
    case 20n:
      form_no({Mg.Term.below(Mg.Made3(20n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 6n, 5n, f, {==})
    case 21n:
      {==}
    case 22n:
      form_no({Mg.Term.below(Mg.Made3(22n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 0n, 5n, f, {==})
    case 23n:
      form_no({Mg.Term.below(Mg.Made3(23n, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 0n, 5n, f, {==})
    case 24n+j:
      form_no({Mg.Term.below(Mg.Made3(24n+j, X, Y, Z), l) == Bool.and(Mg.Term.below(X, l), Bool.and(Mg.Term.below(Y, l), Mg.Term.below(Z, l))) : Bool}, 7n, 5n, f, {==})

def quan_two(k: Nat, -N: Mg.Names, +m: U32, +q: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, e: {S.Quan.of(m) == S.Quan.of(q) : U32}, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Made2(N, k, q, a, X, Y) == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}:
  match k:
    case 0n:
      form_no({Mg.Made2(N, 0n, q, a, X, Y) == Mg.Made2(N, 0n, m, a, X, Y) : Bk.Term}, 7n, 3n, f, {==})
    case 1n:
      Equal.cong(U32, Bk.Term, z => Bk.Term.App{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e))
    case 2n:
      Equal.cong(U32, Bk.Term, z => Bk.Term.App{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e))
    case 3n:
      form_no({Mg.Made2(N, 3n, q, a, X, Y) == Mg.Made2(N, 3n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 4n:
      form_no({Mg.Made2(N, 4n, q, a, X, Y) == Mg.Made2(N, 4n, m, a, X, Y) : Bk.Term}, 2n, 3n, f, {==})
    case 5n:
      {==}
    case 6n:
      Equal.cong(U32, Bk.Term, z => Bk.Term.Let{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e))
    case 7n:
      form_no({Mg.Made2(N, 7n, q, a, X, Y) == Mg.Made2(N, 7n, m, a, X, Y) : Bk.Term}, 5n, 3n, f, {==})
    case 8n:
      {==}
    case 9n:
      form_no({Mg.Made2(N, 9n, q, a, X, Y) == Mg.Made2(N, 9n, m, a, X, Y) : Bk.Term}, 1n, 3n, f, {==})
    case 10n:
      form_no({Mg.Made2(N, 10n, q, a, X, Y) == Mg.Made2(N, 10n, m, a, X, Y) : Bk.Term}, 1n, 3n, f, {==})
    case 11n:
      form_no({Mg.Made2(N, 11n, q, a, X, Y) == Mg.Made2(N, 11n, m, a, X, Y) : Bk.Term}, 4n, 3n, f, {==})
    case 12n:
      form_no({Mg.Made2(N, 12n, q, a, X, Y) == Mg.Made2(N, 12n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 13n:
      Equal.cong(U32, Bk.Term, z => Bk.Term.Tup{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e))
    case 14n:
      form_no({Mg.Made2(N, 14n, q, a, X, Y) == Mg.Made2(N, 14n, m, a, X, Y) : Bk.Term}, 2n, 3n, f, {==})
    case 15n:
      form_no({Mg.Made2(N, 15n, q, a, X, Y) == Mg.Made2(N, 15n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 16n:
      form_no({Mg.Made2(N, 16n, q, a, X, Y) == Mg.Made2(N, 16n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 17n:
      Equal.cong(U32, Bk.Term, z => Bk.Term.All{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e))
    case 18n:
      Equal.cong(U32, Bk.Term, z => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(z)), X, Y}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e))
    case 19n:
      form_no({Mg.Made2(N, 19n, q, a, X, Y) == Mg.Made2(N, 19n, m, a, X, Y) : Bk.Term}, 1n, 3n, f, {==})
    case 20n:
      form_no({Mg.Made2(N, 20n, q, a, X, Y) == Mg.Made2(N, 20n, m, a, X, Y) : Bk.Term}, 6n, 3n, f, {==})
    case 21n:
      form_no({Mg.Made2(N, 21n, q, a, X, Y) == Mg.Made2(N, 21n, m, a, X, Y) : Bk.Term}, 5n, 3n, f, {==})
    case 22n:
      form_no({Mg.Made2(N, 22n, q, a, X, Y) == Mg.Made2(N, 22n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 23n:
      form_no({Mg.Made2(N, 23n, q, a, X, Y) == Mg.Made2(N, 23n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 24n+j:
      form_no({Mg.Made2(N, 24n+j, q, a, X, Y) == Mg.Made2(N, 24n+j, m, a, X, Y) : Bk.Term}, 7n, 3n, f, {==})

def quan_one(k: Nat, -N: Mg.Names, +m: U32, +q: U32, -a: U32, -X: Bk.Term, e: {S.Quan.of(m) == S.Quan.of(q) : U32}, f: {Mg.Form(k) == 1n : Nat}) -> {Mg.Made1(N, k, q, a, X) == Mg.Made1(N, k, m, a, X) : Bk.Term}:
  match k:
    case 0n:
      form_no({Mg.Made1(N, 0n, q, a, X) == Mg.Made1(N, 0n, m, a, X) : Bk.Term}, 7n, 1n, f, {==})
    case 1n:
      form_no({Mg.Made1(N, 1n, q, a, X) == Mg.Made1(N, 1n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 2n:
      form_no({Mg.Made1(N, 2n, q, a, X) == Mg.Made1(N, 2n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 3n:
      form_no({Mg.Made1(N, 3n, q, a, X) == Mg.Made1(N, 3n, m, a, X) : Bk.Term}, 0n, 1n, f, {==})
    case 4n:
      form_no({Mg.Made1(N, 4n, q, a, X) == Mg.Made1(N, 4n, m, a, X) : Bk.Term}, 2n, 1n, f, {==})
    case 5n:
      form_no({Mg.Made1(N, 5n, q, a, X) == Mg.Made1(N, 5n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 6n:
      form_no({Mg.Made1(N, 6n, q, a, X) == Mg.Made1(N, 6n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 7n:
      form_no({Mg.Made1(N, 7n, q, a, X) == Mg.Made1(N, 7n, m, a, X) : Bk.Term}, 5n, 1n, f, {==})
    case 8n:
      form_no({Mg.Made1(N, 8n, q, a, X) == Mg.Made1(N, 8n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 9n:
      Equal.cong(U32, Bk.Term, z => Bk.Term.Lam{Mg.Quan.up(U32.to_nat(z)), X}, S.Quan.of(q), S.Quan.of(m), Equal.sym(U32, S.Quan.of(m), S.Quan.of(q), e))
    case 10n:
      {==}
    case 11n:
      form_no({Mg.Made1(N, 11n, q, a, X) == Mg.Made1(N, 11n, m, a, X) : Bk.Term}, 4n, 1n, f, {==})
    case 12n:
      form_no({Mg.Made1(N, 12n, q, a, X) == Mg.Made1(N, 12n, m, a, X) : Bk.Term}, 0n, 1n, f, {==})
    case 13n:
      form_no({Mg.Made1(N, 13n, q, a, X) == Mg.Made1(N, 13n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 14n:
      form_no({Mg.Made1(N, 14n, q, a, X) == Mg.Made1(N, 14n, m, a, X) : Bk.Term}, 2n, 1n, f, {==})
    case 15n:
      form_no({Mg.Made1(N, 15n, q, a, X) == Mg.Made1(N, 15n, m, a, X) : Bk.Term}, 0n, 1n, f, {==})
    case 16n:
      form_no({Mg.Made1(N, 16n, q, a, X) == Mg.Made1(N, 16n, m, a, X) : Bk.Term}, 0n, 1n, f, {==})
    case 17n:
      form_no({Mg.Made1(N, 17n, q, a, X) == Mg.Made1(N, 17n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 18n:
      form_no({Mg.Made1(N, 18n, q, a, X) == Mg.Made1(N, 18n, m, a, X) : Bk.Term}, 3n, 1n, f, {==})
    case 19n:
      {==}
    case 20n:
      form_no({Mg.Made1(N, 20n, q, a, X) == Mg.Made1(N, 20n, m, a, X) : Bk.Term}, 6n, 1n, f, {==})
    case 21n:
      form_no({Mg.Made1(N, 21n, q, a, X) == Mg.Made1(N, 21n, m, a, X) : Bk.Term}, 5n, 1n, f, {==})
    case 22n:
      form_no({Mg.Made1(N, 22n, q, a, X) == Mg.Made1(N, 22n, m, a, X) : Bk.Term}, 0n, 1n, f, {==})
    case 23n:
      form_no({Mg.Made1(N, 23n, q, a, X) == Mg.Made1(N, 23n, m, a, X) : Bk.Term}, 0n, 1n, f, {==})
    case 24n+j:
      form_no({Mg.Made1(N, 24n+j, q, a, X) == Mg.Made1(N, 24n+j, m, a, X) : Bk.Term}, 7n, 1n, f, {==})

def ab_named(k: Nat, -m: U32, -q: U32, -a: U32, -Y: Bk.Term, e: {S.Mask.named(m) == S.Mask.named(q) : Bool}, h: {Mg.Row.ab.ok(k, q, a, Y) == True{} : Bool}) -> {Mg.Row.ab.ok(k, m, a, Y) == True{} : Bool}:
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
      (%Equal.sym(Bool, S.Mask.named(m), S.Mask.named(q), e) : {Bool.or(_, Mg.Term.lacks(Y, 0n)) == True{} : Bool}; h)
    case 18n:
      (%Equal.sym(Bool, S.Mask.named(m), S.Mask.named(q), e) : {Bool.or(_, Mg.Term.lacks(Y, 0n)) == True{} : Bool}; h)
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
  {Bool.or(Mg.Ref.is_new(t), Mg.Term.below(T, 0n)) == True{} : Bool}

def new_or(+x: U32, +y: U32) -> {Mg.Ref.is_new(U32.or(x, y)) == Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)) : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), B.Top(U32.or(x, y)), B.is_top(U32.or(x, y))) : {_ == Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)) : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(x), B.Top(x), B.is_top(x)) : {B.Top(U32.or(x, y)) == Bool.or(_, Mg.Ref.is_new(y)) : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(y), B.Top(y), B.is_top(y)) : {B.Top(U32.or(x, y)) == Bool.or(B.Top(x), _) : Bool}
  B.top_or(x, y)

def old_bits(p: Bool, -q: Bool, -a: Bool, -b: Bool, h: {Bool.or(p, a) == True{} : Bool}, g: {Bool.or(q, b) == True{} : Bool}) -> {Bool.or(Bool.or(p, q), Bool.and(a, b)) == True{} : Bool}:
  match p:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, a, True{}, h) : {Bool.or(q, Bool.and(_, b)) == True{} : Bool}
      g

# of two numbers
def old_or(+x: U32, +y: U32, -a: Bool, -b: Bool, h: {Bool.or(Mg.Ref.is_new(x), a) == True{} : Bool}, g: {Bool.or(Mg.Ref.is_new(y), b) == True{} : Bool}) -> {Bool.or(Mg.Ref.is_new(U32.or(x, y)), Bool.and(a, b)) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)), new_or(x, y)) : {Bool.or(_, Bool.and(a, b)) == True{} : Bool}
  old_bits(Mg.Ref.is_new(x), Mg.Ref.is_new(y), a, b, h, g)

def older_bits(p: Bool, -q: Bool, -k: Bool, h: {Bool.or(k, Bool.not(p)) == True{} : Bool}, g: {Bool.or(k, Bool.not(q)) == True{} : Bool}) -> {Bool.or(k, Bool.not(Bool.or(p, q))) == True{} : Bool}:
  match p:
    case True{}:
      h
    case False{}:
      g

def older_or(+x: U32, +y: U32, -k: Bool, h: {Bool.or(k, Bool.not(Mg.Ref.is_new(x))) == True{} : Bool}, g: {Bool.or(k, Bool.not(Mg.Ref.is_new(y))) == True{} : Bool}) -> {Bool.or(k, Bool.not(Mg.Ref.is_new(U32.or(x, y)))) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)), new_or(x, y)) : {Bool.or(k, Bool.not(_)) == True{} : Bool}
  older_bits(Mg.Ref.is_new(x), Mg.Ref.is_new(y), k, h, g)

# a part that is 0
def older_zero(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>) -> St.Older(c, 0):
  match kn:
    case Mk.Knows{x, e}:
      %e : {Bool.or(_, True{}) == True{} : Bool}
      Mk.or_true(x)

def new_no(q: Bool, -r: Bool, h: {Bool.not(q) == True{} : Bool}, g: {Bool.or(q, r) == True{} : Bool}) -> {r == True{} : Bool}:
  match q:
    case True{}:
      Ar.no({r == True{} : Bool}, h)
    case False{}:
      g

def new_go(p: Bool, +q: Bool, -r: Bool, h: {Bool.or(p, Bool.not(q)) == True{} : Bool}, g: {Bool.or(q, r) == True{} : Bool}) -> {Bool.or(p, r) == True{} : Bool}:
  match p:
    case True{}:
      {==}
    case False{}:
      new_no(q, r, h, g)

# or with 0
def old_right(+b: U32, -d: Bool, h: {Bool.or(Mg.Ref.is_new(b), d) == True{} : Bool}) -> {Bool.or(Mg.Ref.is_new(U32.or(b, 0)), d) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(b, 0)), Bool.or(Mg.Ref.is_new(b), Mg.Ref.is_new(0)), new_or(b, 0)) : {Bool.or(_, d) == True{} : Bool}
  %Equal.sym(Bool, Bool.or(Mg.Ref.is_new(b), False{}), Mg.Ref.is_new(b), B.bit2(Mg.Ref.is_new(b))) : {Bool.or(_, d) == True{} : Bool}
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

def built(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: U32, -k: Nat, +ku: U32, eku: {U32.to_nat(ku) == k : Nat}, +a: U32, +b: U32, +c3: U32, +l: U32, -X: Bk.Term,
  nl: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}, bl: Old(U32.or(a, U32.or(b, c3)), X), mi: B.MaskIs<B.Mask.of(q, l, ku), q, l, ku>, w1: Rw.Raw<c, w, m, r, B.Mask.of(q, l, ku), ku, l, a, b, c3>
) -> Built<c, w, m, r, q, k, a, b, c3, X>:
  match mi w1:
    case _ Rw.Raw{w2, m2, t, e, ok, la, ol, Rw.Gave.dead{+et, el}, _}:
      Built.dead{w2, m2, (%et : {r == (St.st(m2), _) : S.St & U32}; e), ok, la, (%et : St.Older(c, _); ol), el}
    case B.MaskIs{ek, +em, eq, en} Rw.Raw{w2, m2, +t, e, ok, la, ol, Rw.Gave.yes{nz, in, +km, lm, nw}, _}:
      Built.yes{w2, m2, t, e, ok, la, ol,
        Row{B.Mask.of(q, l, ku), (%Equal.sym(U32, S.Ref.kind(t), ku, km) : {U32.to_nat(_) == k : Nat}; eku), eq, en,
          Mg.Rowed{in, Equal.trans(U32, U32.shrn(B.Mask.of(q, l, ku), 27n), ku, S.Ref.kind(t), ek, Equal.sym(U32, S.Ref.kind(t), ku, km)),
            (%Equal.sym(U32, S.Mask.loose(B.Mask.of(q, l, ku)), l, em) : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm),
            (%Equal.sym(U32, S.Mask.loose(B.Mask.of(q, l, ku)), l, em) : {U32.to_nat(_) == Mg.Term.loose(X) : Nat}; nl),
            new_go(Mg.Ref.is_new(t), Mg.Ref.is_new(U32.or(a, U32.or(b, c3))), Mg.Term.below(X, 0n), nw, bl)}}}

def build(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +c3: U32, +l: U32, -X: Bk.Term, hq: {S.Mask.keep(q) == q : U32}, kp: KindOk<k>,
  nl: {U32.to_nat(l) == Mg.Term.loose(X) : Nat}, +fl: {B.Fits(24n, l) == True{} : Bool}, hn: St.Older(c, U32.or(a, U32.or(b, c3))), bl: Old(U32.or(a, U32.or(b, c3)), X)
) -> Built<c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, c3, l), q, k, a, b, c3, X>:
  match kp:
    case KindOk{fi, +f5, no}:
      +hq2 = hq
      built(c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, c3, l), q, k, U.U(k), Ix.to.from(k, fi), a, b, c3, l, X, nl, bl,
        B.mask_is(q, l, U.U(k), hq2, B.shape24(l, fl, B.bits(l)), B.shape5(U.U(k), f5, B.bits(U.U(k)))),
        Rw.raw(c, w, m, ok, q, a, b, c3, U.U(k), l, hq2, f5, fl, hn, (%Equal.sym(Bool, U32.is_eq(U.U(k), 24), False{}, no) : {Bool.or(Bool.not(_), S.Ref.is_closed(b)) == True{} : Bool}; {==})))

def up(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> St.Is(c, w2, t, T):
  match a:
    case St.Later{x, dd, em, eo, ed}:
      Mg.Is.up(St.Ctx.N(c), w, w2, x, t, T, p)

def not7(-k: Nat, -j: Nat, f: {Mg.Form(k) == j : Nat}, e: {Nat.is_eq(j, 7n) == False{} : Bool}) -> {Nat.is_eq(Mg.Form(k), 7n) == False{} : Bool}:
  %Equal.sym(Nat, Mg.Form(k), j, f) : {Nat.is_eq(_, 7n) == False{} : Bool}
  e

# Two parts
# ---------

def dep_fits(k: Nat) -> {N.fits(32n, Mg.Dep(k)) == True{} : Bool}:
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

def two_row(
  -c: St.Ctx, -w: Mg.Rows, +t: U32, +q: U32, +k: Nat, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +f: {Mg.Form(k) == 3n : Nat}, hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), g: Row<w, t, q, k, a, b, 0, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>
) -> St.Is(c, w, t, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)):
  match g:
    case Row{+mm, +ek, eq, en, r}:
      Mg.Is.ab{mm, a, b, 0, A, D, (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Form(_) == 3n : Nat}; f), r, pa, pb,
        (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Row.ab.ok(_, mm, a, D) == True{} : Bool}; ab_named(k, mm, q, a, D, en, hb)),
        (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Made2(St.Ctx.N(c), k, q, a, A, D) == Mg.Made2(St.Ctx.N(c), _, mm, a, A, D) : Bk.Term}; quan_two(k, St.Ctx.N(c), mm, q, a, A, D, eq, f))}

def two_done(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: U32, +k: Nat, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, f: {Mg.Form(k) == 3n : Nat}, hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), g: Built<c, w, m, r, q, k, a, b, 0, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>
) -> Done<c, w, m, r, Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>:
  match g:
    case Built.dead{w2, m2, e, ok, la, ol, el}:
      Done.dead{w2, m2, e, ok, la, ol, el}
    case Built.yes{w2, +m2, +t, e, ok, +la, ol, g}:
      Done.yes{w2, m2, t, e, ok, la, ol, two_row(c, w2, t, q, k, a, b, A, D, f, hb, up(c, w, m, w2, m2, la, a, A, pa), up(c, w, m, w2, m2, la, b, D, pb), g)}

def two_pair(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +f: {Mg.Form(k) == 3n : Nat}, hq: {S.Mask.keep(q) == q : U32},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Old(a, A), nb: Old(b, D), hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool},
  -r: S.St & U32, l: Lo.Loosed<m, r, Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), Mg.Dep(k)))>
) -> Done<c, w, m, S.Mk.two.at(r, U.U(k), q, a, b), Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>:
  match l:
    case Lo.Loosed{+l, e, nl, fl}:
      %Equal.sym(S.St & U32, r, (St.st(m), l), e) : Done<c, w, m, S.Mk.two.at(_, U.U(k), q, a, b), Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>
      two_done(c, w, m, S.Mk(St.st(m), U.U(k), q, a, b, 0, l), q, k, a, b, A, D, f, hb, pa, pb,
        build(c, w, m, ok, k, q, a, b, 0, l, Mg.Made2(St.Ctx.N(c), k, q, a, A, D), hq, kind_ok(k, not7(k, 3n, f, {==})),
          (%Equal.sym(Nat, Mg.Term.loose(Mg.Made2(St.Ctx.N(c), k, q, a, A, D)), Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), Mg.Dep(k))), loose_two(k, St.Ctx.N(c), q, a, A, D, f)) : {U32.to_nat(l) == _ : Nat}; nl),
          fl, older_or(a, U32.or(b, 0), St.Ctx.checks(c), oa, older_or(b, 0, St.Ctx.checks(c), ob, older_zero(c, Mk.knows(c, w, m, ok)))),
          (%Equal.sym(Bool, Mg.Term.below(Mg.Made2(St.Ctx.N(c), k, q, a, A, D), 0n), Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(D, 0n)), below_two(k, St.Ctx.N(c), q, a, A, D, 0n, f)) : {Bool.or(Mg.Ref.is_new(U32.or(a, U32.or(b, 0))), _) == True{} : Bool};
           old_or(a, U32.or(b, 0), Mg.Term.below(A, 0n), Mg.Term.below(D, 0n), na, old_right(b, Mg.Term.below(D, 0n), nb)))))

def two(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +f: {Mg.Form(k) == 3n : Nat}, hq: {S.Mask.keep(q) == q : U32},
  +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Old(a, A), nb: Old(b, D), hb: {Mg.Row.ab.ok(k, q, a, D) == True{} : Bool}
) -> Done<c, w, m, S.Mk.two(St.st(m), U.U(k), q, a, b, U.U(Mg.Dep(k))), Mg.Made2(St.Ctx.N(c), k, q, a, A, D)>:
  two_pair(c, w, m, ok, k, q, a, b, A, D, f, hq, pa, pb, oa, ob, na, nb, hb, S.Loose.pair(St.st(m), a, b, U.U(Mg.Dep(k))),
    Lo.pair(m, a, b, Mg.Dep(k), dep_fits(k), Mg.Term.loose(A), Mg.Term.loose(D), Lo.weigh(c, w, m, ok, a, A, pa), Lo.weigh(c, w, m, ok, b, D, pb)))

# The names of a good state
# -------------------------

type Names<-N: Mg.Names> is Data:
  Names{M: Mg.Names, e: {M == N : Mg.Names}}

def names(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Names<St.Ctx.N(c)>:
  match ok:
    case St.Ok{St.NamesOk{k0, more, eq, df, so}, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      Names{Con{k0, List.append(&2, Mg.Name, KT.Kt.names(), more)}, Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, List.append(&2, Mg.Name, KT.Kt.names(), more)}, eq)}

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
