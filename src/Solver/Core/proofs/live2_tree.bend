import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../store.bend as S
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./live_called.bend as Cl
import ./live_ref.bend as Rf
import ./live_walk.bend as W

# The case tree in the walk of the live check
# ===========================================

# The head of a call
# ------------------

# a number of the kind kd takes an argument, or is a call whose head does
def TakesK(+kd: U32) -> Bool:
  Bool.or(U32.is_lt(U32.sub(kd, 9), 4), U32.is_eq(kd, S.K.APL()))

def Hd(T: Bk.Term) -> Bool:
  Ev.Term.takes(Ev.Term.head(T))

def nat_same(+a: Nat, -b: Nat, e: {a == b : Nat}) -> R.Tr(Nat.is_eq(a, b)):
  %e : R.Tr(Nat.is_eq(a, _))
  K.eq.refl(a)

def form_no(-G: Data, +a: Nat, -b: Nat, e: {a == b : Nat}, h: R.Fa(Nat.is_eq(a, b))) -> G:
  K.ft(G, (%nat_same(a, b, e) : R.Fa(_); h))

def hd_leaf(k: Nat, -N: Mg.Names, -x: U32, f: {Mg.Form(k) == 0n : Nat}, h: R.Tr(TakesK(U.U(k)))) -> R.Tr(Hd(Mg.Leaf(N, k, x))):
  match k:
    case 0n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 0n, x))), h)
    case 1n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 1n, x))), h)
    case 2n:
      form_no(R.Tr(Hd(Mg.Leaf(N, 2n, x))), 3n, 0n, f, {==})
    case 3n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 3n, x))), h)
    case 4n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 4n, x))), h)
    case 5n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 5n, x))), h)
    case 6n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 6n, x))), h)
    case 7n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 7n, x))), h)
    case 8n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 8n, x))), h)
    case 9n:
      form_no(R.Tr(Hd(Mg.Leaf(N, 9n, x))), 1n, 0n, f, {==})
    case 10n:
      form_no(R.Tr(Hd(Mg.Leaf(N, 10n, x))), 1n, 0n, f, {==})
    case 11n:
      form_no(R.Tr(Hd(Mg.Leaf(N, 11n, x))), 4n, 0n, f, {==})
    case 12n:
      {==}
    case 13n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 13n, x))), h)
    case 14n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 14n, x))), h)
    case 15n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 15n, x))), h)
    case 16n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 16n, x))), h)
    case 17n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 17n, x))), h)
    case 18n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 18n, x))), h)
    case 19n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 19n, x))), h)
    case 20n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 20n, x))), h)
    case 21n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 21n, x))), h)
    case 22n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 22n, x))), h)
    case 23n:
      K.ff(R.Tr(Hd(Mg.Leaf(N, 23n, x))), h)
    case 24n+j:
      form_no(R.Tr(Hd(Mg.Leaf(N, 24n+j, x))), 7n, 0n, f, {==})

def hd_a(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, f: {Mg.Form(k) == 1n : Nat}, h: R.Tr(TakesK(U.U(k)))) -> R.Tr(Hd(Mg.Made1(N, k, m, a, X))):
  match k:
    case 0n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 0n, m, a, X))), h)
    case 1n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 1n, m, a, X))), h)
    case 2n:
      form_no(R.Tr(Hd(Mg.Made1(N, 2n, m, a, X))), 3n, 1n, f, {==})
    case 3n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 3n, m, a, X))), h)
    case 4n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 4n, m, a, X))), h)
    case 5n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 5n, m, a, X))), h)
    case 6n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 6n, m, a, X))), h)
    case 7n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 7n, m, a, X))), h)
    case 8n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 8n, m, a, X))), h)
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      form_no(R.Tr(Hd(Mg.Made1(N, 11n, m, a, X))), 4n, 1n, f, {==})
    case 12n:
      form_no(R.Tr(Hd(Mg.Made1(N, 12n, m, a, X))), 0n, 1n, f, {==})
    case 13n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 13n, m, a, X))), h)
    case 14n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 14n, m, a, X))), h)
    case 15n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 15n, m, a, X))), h)
    case 16n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 16n, m, a, X))), h)
    case 17n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 17n, m, a, X))), h)
    case 18n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 18n, m, a, X))), h)
    case 19n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 19n, m, a, X))), h)
    case 20n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 20n, m, a, X))), h)
    case 21n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 21n, m, a, X))), h)
    case 22n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 22n, m, a, X))), h)
    case 23n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 23n, m, a, X))), h)
    case 24n+j:
      form_no(R.Tr(Hd(Mg.Made1(N, 24n+j, m, a, X))), 7n, 1n, f, {==})

def hd_b(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, f: {Mg.Form(k) == 2n : Nat}, h: R.Tr(TakesK(U.U(k)))) -> R.Tr(Hd(Mg.Made1(N, k, m, a, X))):
  match k:
    case 0n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 0n, m, a, X))), h)
    case 1n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 1n, m, a, X))), h)
    case 2n:
      form_no(R.Tr(Hd(Mg.Made1(N, 2n, m, a, X))), 3n, 2n, f, {==})
    case 3n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 3n, m, a, X))), h)
    case 4n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 4n, m, a, X))), h)
    case 5n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 5n, m, a, X))), h)
    case 6n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 6n, m, a, X))), h)
    case 7n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 7n, m, a, X))), h)
    case 8n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 8n, m, a, X))), h)
    case 9n:
      form_no(R.Tr(Hd(Mg.Made1(N, 9n, m, a, X))), 1n, 2n, f, {==})
    case 10n:
      form_no(R.Tr(Hd(Mg.Made1(N, 10n, m, a, X))), 1n, 2n, f, {==})
    case 11n:
      form_no(R.Tr(Hd(Mg.Made1(N, 11n, m, a, X))), 4n, 2n, f, {==})
    case 12n:
      form_no(R.Tr(Hd(Mg.Made1(N, 12n, m, a, X))), 0n, 2n, f, {==})
    case 13n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 13n, m, a, X))), h)
    case 14n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 14n, m, a, X))), h)
    case 15n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 15n, m, a, X))), h)
    case 16n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 16n, m, a, X))), h)
    case 17n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 17n, m, a, X))), h)
    case 18n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 18n, m, a, X))), h)
    case 19n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 19n, m, a, X))), h)
    case 20n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 20n, m, a, X))), h)
    case 21n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 21n, m, a, X))), h)
    case 22n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 22n, m, a, X))), h)
    case 23n:
      K.ff(R.Tr(Hd(Mg.Made1(N, 23n, m, a, X))), h)
    case 24n+j:
      form_no(R.Tr(Hd(Mg.Made1(N, 24n+j, m, a, X))), 7n, 2n, f, {==})

def hd_ab(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, ok: R.Tr(Mg.Row.ab.ok(k, m, a, Y)), ih: R.Tr(TakesK(S.Ref.kind(a))) -> R.Tr(Hd(X)), f: {Mg.Form(k) == 3n : Nat}, h: R.Tr(TakesK(U.U(k)))) -> R.Tr(Hd(Mg.Made2(N, k, m, a, X, Y))):
  match k:
    case 0n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 0n, m, a, X, Y))), h)
    case 1n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 1n, m, a, X, Y))), h)
    case 2n:
      ih(ok)
    case 3n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 3n, m, a, X, Y))), h)
    case 4n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 4n, m, a, X, Y))), h)
    case 5n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 5n, m, a, X, Y))), h)
    case 6n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 6n, m, a, X, Y))), h)
    case 7n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 7n, m, a, X, Y))), h)
    case 8n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 8n, m, a, X, Y))), h)
    case 9n:
      form_no(R.Tr(Hd(Mg.Made2(N, 9n, m, a, X, Y))), 1n, 3n, f, {==})
    case 10n:
      form_no(R.Tr(Hd(Mg.Made2(N, 10n, m, a, X, Y))), 1n, 3n, f, {==})
    case 11n:
      form_no(R.Tr(Hd(Mg.Made2(N, 11n, m, a, X, Y))), 4n, 3n, f, {==})
    case 12n:
      form_no(R.Tr(Hd(Mg.Made2(N, 12n, m, a, X, Y))), 0n, 3n, f, {==})
    case 13n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 13n, m, a, X, Y))), h)
    case 14n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 14n, m, a, X, Y))), h)
    case 15n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 15n, m, a, X, Y))), h)
    case 16n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 16n, m, a, X, Y))), h)
    case 17n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 17n, m, a, X, Y))), h)
    case 18n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 18n, m, a, X, Y))), h)
    case 19n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 19n, m, a, X, Y))), h)
    case 20n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 20n, m, a, X, Y))), h)
    case 21n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 21n, m, a, X, Y))), h)
    case 22n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 22n, m, a, X, Y))), h)
    case 23n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 23n, m, a, X, Y))), h)
    case 24n+j:
      form_no(R.Tr(Hd(Mg.Made2(N, 24n+j, m, a, X, Y))), 7n, 3n, f, {==})

def hd_bc(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, f: {Mg.Form(k) == 4n : Nat}, h: R.Tr(TakesK(U.U(k)))) -> R.Tr(Hd(Mg.Made2(N, k, m, a, X, Y))):
  match k:
    case 0n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 0n, m, a, X, Y))), h)
    case 1n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 1n, m, a, X, Y))), h)
    case 2n:
      form_no(R.Tr(Hd(Mg.Made2(N, 2n, m, a, X, Y))), 3n, 4n, f, {==})
    case 3n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 3n, m, a, X, Y))), h)
    case 4n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 4n, m, a, X, Y))), h)
    case 5n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 5n, m, a, X, Y))), h)
    case 6n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 6n, m, a, X, Y))), h)
    case 7n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 7n, m, a, X, Y))), h)
    case 8n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 8n, m, a, X, Y))), h)
    case 9n:
      form_no(R.Tr(Hd(Mg.Made2(N, 9n, m, a, X, Y))), 1n, 4n, f, {==})
    case 10n:
      form_no(R.Tr(Hd(Mg.Made2(N, 10n, m, a, X, Y))), 1n, 4n, f, {==})
    case 11n:
      {==}
    case 12n:
      form_no(R.Tr(Hd(Mg.Made2(N, 12n, m, a, X, Y))), 0n, 4n, f, {==})
    case 13n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 13n, m, a, X, Y))), h)
    case 14n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 14n, m, a, X, Y))), h)
    case 15n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 15n, m, a, X, Y))), h)
    case 16n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 16n, m, a, X, Y))), h)
    case 17n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 17n, m, a, X, Y))), h)
    case 18n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 18n, m, a, X, Y))), h)
    case 19n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 19n, m, a, X, Y))), h)
    case 20n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 20n, m, a, X, Y))), h)
    case 21n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 21n, m, a, X, Y))), h)
    case 22n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 22n, m, a, X, Y))), h)
    case 23n:
      K.ff(R.Tr(Hd(Mg.Made2(N, 23n, m, a, X, Y))), h)
    case 24n+j:
      form_no(R.Tr(Hd(Mg.Made2(N, 24n+j, m, a, X, Y))), 7n, 4n, f, {==})

def hd_abc(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, f: {Mg.Form(k) == 5n : Nat}, h: R.Tr(TakesK(U.U(k)))) -> R.Tr(Hd(Mg.Made3(k, X, Y, Z))):
  match k:
    case 0n:
      K.ff(R.Tr(Hd(Mg.Made3(0n, X, Y, Z))), h)
    case 1n:
      K.ff(R.Tr(Hd(Mg.Made3(1n, X, Y, Z))), h)
    case 2n:
      form_no(R.Tr(Hd(Mg.Made3(2n, X, Y, Z))), 3n, 5n, f, {==})
    case 3n:
      K.ff(R.Tr(Hd(Mg.Made3(3n, X, Y, Z))), h)
    case 4n:
      K.ff(R.Tr(Hd(Mg.Made3(4n, X, Y, Z))), h)
    case 5n:
      K.ff(R.Tr(Hd(Mg.Made3(5n, X, Y, Z))), h)
    case 6n:
      K.ff(R.Tr(Hd(Mg.Made3(6n, X, Y, Z))), h)
    case 7n:
      K.ff(R.Tr(Hd(Mg.Made3(7n, X, Y, Z))), h)
    case 8n:
      K.ff(R.Tr(Hd(Mg.Made3(8n, X, Y, Z))), h)
    case 9n:
      form_no(R.Tr(Hd(Mg.Made3(9n, X, Y, Z))), 1n, 5n, f, {==})
    case 10n:
      form_no(R.Tr(Hd(Mg.Made3(10n, X, Y, Z))), 1n, 5n, f, {==})
    case 11n:
      form_no(R.Tr(Hd(Mg.Made3(11n, X, Y, Z))), 4n, 5n, f, {==})
    case 12n:
      form_no(R.Tr(Hd(Mg.Made3(12n, X, Y, Z))), 0n, 5n, f, {==})
    case 13n:
      K.ff(R.Tr(Hd(Mg.Made3(13n, X, Y, Z))), h)
    case 14n:
      K.ff(R.Tr(Hd(Mg.Made3(14n, X, Y, Z))), h)
    case 15n:
      K.ff(R.Tr(Hd(Mg.Made3(15n, X, Y, Z))), h)
    case 16n:
      K.ff(R.Tr(Hd(Mg.Made3(16n, X, Y, Z))), h)
    case 17n:
      K.ff(R.Tr(Hd(Mg.Made3(17n, X, Y, Z))), h)
    case 18n:
      K.ff(R.Tr(Hd(Mg.Made3(18n, X, Y, Z))), h)
    case 19n:
      K.ff(R.Tr(Hd(Mg.Made3(19n, X, Y, Z))), h)
    case 20n:
      K.ff(R.Tr(Hd(Mg.Made3(20n, X, Y, Z))), h)
    case 21n:
      K.ff(R.Tr(Hd(Mg.Made3(21n, X, Y, Z))), h)
    case 22n:
      K.ff(R.Tr(Hd(Mg.Made3(22n, X, Y, Z))), h)
    case 23n:
      K.ff(R.Tr(Hd(Mg.Made3(23n, X, Y, Z))), h)
    case 24n+j:
      form_no(R.Tr(Hd(Mg.Made3(24n+j, X, Y, Z))), 7n, 5n, f, {==})

def hd_labs(k: Nat, -T: Bk.Term, f: {Mg.Form(k) == 6n : Nat}, h: R.Tr(TakesK(U.U(k)))) -> R.Tr(Hd(T)):
  match k:
    case 0n:
      K.ff(R.Tr(Hd(T)), h)
    case 1n:
      K.ff(R.Tr(Hd(T)), h)
    case 2n:
      form_no(R.Tr(Hd(T)), 3n, 6n, f, {==})
    case 3n:
      K.ff(R.Tr(Hd(T)), h)
    case 4n:
      K.ff(R.Tr(Hd(T)), h)
    case 5n:
      K.ff(R.Tr(Hd(T)), h)
    case 6n:
      K.ff(R.Tr(Hd(T)), h)
    case 7n:
      K.ff(R.Tr(Hd(T)), h)
    case 8n:
      K.ff(R.Tr(Hd(T)), h)
    case 9n:
      form_no(R.Tr(Hd(T)), 1n, 6n, f, {==})
    case 10n:
      form_no(R.Tr(Hd(T)), 1n, 6n, f, {==})
    case 11n:
      form_no(R.Tr(Hd(T)), 4n, 6n, f, {==})
    case 12n:
      form_no(R.Tr(Hd(T)), 0n, 6n, f, {==})
    case 13n:
      K.ff(R.Tr(Hd(T)), h)
    case 14n:
      K.ff(R.Tr(Hd(T)), h)
    case 15n:
      K.ff(R.Tr(Hd(T)), h)
    case 16n:
      K.ff(R.Tr(Hd(T)), h)
    case 17n:
      K.ff(R.Tr(Hd(T)), h)
    case 18n:
      K.ff(R.Tr(Hd(T)), h)
    case 19n:
      K.ff(R.Tr(Hd(T)), h)
    case 20n:
      K.ff(R.Tr(Hd(T)), h)
    case 21n:
      K.ff(R.Tr(Hd(T)), h)
    case 22n:
      K.ff(R.Tr(Hd(T)), h)
    case 23n:
      K.ff(R.Tr(Hd(T)), h)
    case 24n+j:
      form_no(R.Tr(Hd(T)), 7n, 6n, f, {==})

# a term of such a kind has a head that takes an argument
def hd_takes(-N: Mg.Names, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +kd: U32, +ek: {kd == S.Ref.kind(t) : U32}, h: R.Tr(TakesK(kd))) -> R.Tr(Hd(T)):
  match p:
    case Mg.Is.leaf{f, ok, eq, cu}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq) : R.Tr(Hd(_))
      %ek : R.Tr(Hd(Mg.Leaf(N, U32.to_nat(_), S.Ref.at(t))))
      hd_leaf(U32.to_nat(kd), N, S.Ref.at(t), (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 0n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, R.u_to(kd)) : R.Tr(TakesK(_)); h))
    case Mg.Is.a{m, +a, b, c, X, f, r, px, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), eq) : R.Tr(Hd(_))
      %ek : R.Tr(Hd(Mg.Made1(N, U32.to_nat(_), m, a, X)))
      hd_a(U32.to_nat(kd), N, m, a, X, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 1n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, R.u_to(kd)) : R.Tr(TakesK(_)); h))
    case Mg.Is.b{m, a, b, c, X, f, r, px, ok, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), eq) : R.Tr(Hd(_))
      %ek : R.Tr(Hd(Mg.Made1(N, U32.to_nat(_), m, a, X)))
      hd_b(U32.to_nat(kd), N, m, a, X, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 2n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, R.u_to(kd)) : R.Tr(TakesK(_)); h))
    case Mg.Is.ab{m, +a, b, c, X, Y, f, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), eq) : R.Tr(Hd(_))
      %ek : R.Tr(Hd(Mg.Made2(N, U32.to_nat(_), m, a, X, Y)))
      hd_ab(U32.to_nat(kd), N, m, a, X, Y, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : R.Tr(Mg.Row.ab.ok(U32.to_nat(_), m, a, Y)); ok), z => hd_takes(N, w, a, X, px, S.Ref.kind(a), {==}, z), (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 3n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, R.u_to(kd)) : R.Tr(TakesK(_)); h))
    case Mg.Is.bc{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), eq) : R.Tr(Hd(_))
      %ek : R.Tr(Hd(Mg.Made2(N, U32.to_nat(_), m, a, X, Y)))
      hd_bc(U32.to_nat(kd), N, m, a, X, Y, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 4n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, R.u_to(kd)) : R.Tr(TakesK(_)); h))
    case Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, px, py, pz, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made3(Mg.Knd(t), X, Y, Z), eq) : R.Tr(Hd(_))
      %ek : R.Tr(Hd(Mg.Made3(U32.to_nat(_), X, Y, Z)))
      hd_abc(U32.to_nat(kd), X, Y, Z, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 5n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, R.u_to(kd)) : R.Tr(TakesK(_)); h))
    case Mg.Is.labs{ks, f, ok, p, eq}:
      hd_labs(U32.to_nat(kd), T, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 6n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, R.u_to(kd)) : R.Tr(TakesK(_)); h))

# The next argument
# -----------------

def cols_turn(xs: List<&2, Bool>, +acc: List<&2, Bool>, +l: Bool) -> {Lv.Cols.add(L.Bools.turn(xs, acc), l) == L.Bools.turn(xs, Lv.Cols.add(acc, l)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      cols_turn(rest, Con{x, acc}, l)

def cols_len(xs: List<&2, Bool>, +l: Bool) -> {List.length(&2, Bool, Lv.Cols.add(xs, l)) == 1n+List.length(&2, Bool, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bool, Lv.Cols.add(rest, l)), 1n+List.length(&2, Bool, rest), cols_len(rest, l))

# one more column
def cols_more(+cols: List<&2, Bool>, +l: Bool) -> {List.length(&2, Bool, L.Bools.turn(cols, Con{l, Nil{}})) == 1n+List.length(&2, Bool, L.Bools.turn(cols, Nil{})) : Nat}:
  %cols_turn(cols, Nil{}, l) : {List.length(&2, Bool, _) == 1n+List.length(&2, Bool, L.Bools.turn(cols, Nil{})) : Nat}
  cols_len(L.Bools.turn(cols, Nil{}), l)

# the next argument of the core is the one of the kernel, under a guard that is good for one turn less
type Nexted<-c: St.Ctx, -i: Nat, -d: Nat, -most: Nat, -p: Nat, -g: L.Guard, -ps: List<&2, L.Tag>, -lv: Bool, -l: U32, -r: L.Next> is Data:
  Nexted{
    tag: L.Tag, g2: L.Guard, ps2: List<&2, L.Tag>, e: {r == L.Next{tag, g2, ps2} : L.Next},
    en: {Lv.Next{R.tg(tag), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), R.tgs(ps2)} == Lv.Guard.next(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), lv) : Lv.Next},
    ok: W.GuardOk<St.Ctx.N(c), d, most, p, g2, 0n, l>}

def next_new(-c: St.Ctx, -i: Nat, -d: Nat, +most: Nat, +fm: R.Tr(N.fits(32n, most)), +p: Nat, +depth: U32, +tags: List<&2, L.Tag>, +cols: List<&2, Bool>, +n: U32, +hits: L.Hits, +live: Bool, -lv: Bool, el: R.Bl(live, lv), -l: U32,
  gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, L.Guard{depth, tags, cols, n, hits}, 0n, l>
) -> Nexted<c, i, d, most, p, L.Guard{depth, tags, cols, n, hits}, Nil{}, lv, l, L.Next{L.Tag.at{n, L.Path.nil{}}, L.Guard{depth, tags, Con{live, cols}, U32.inc(n), hits}, Nil{}}>:
  match gg:
    case W.GuardOk{hu, ho, +hn, +hm, hl}:
      +len = List.length(&2, Bool, L.Bools.turn(cols, Nil{}))
      +hs: R.Tr(Nat.is_le(Nat.add(1n+len, p), most)) = (%K.add.succ(len, p) : R.Tr(Nat.is_le(_, most)); hm)
      +hi: {U32.to_nat(U32.inc(n)) == 1n+U32.to_nat(n) : Nat} = Cl.inc_to(n, (%Equal.sym(Nat, U32.to_nat(n), len, hn) : R.Tr(N.fits(32n, 1n+_)); N.fits.le(32n, 1n+len, most, K.le.trans(1n+len, Nat.add(1n+len, p), most, K.le.add(1n+len, p), hs), fm)))
      Nexted{L.Tag.at{n, L.Path.nil{}}, L.Guard{depth, tags, Con{live, cols}, U32.inc(n), hits}, Nil{}, {==},
        (%el : {Lv.Next{Some{Lv.Piece{U32.to_nat(n), Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, L.Bools.turn(cols, Con{live, Nil{}}), R.tgs(tags), R.hs(St.Ctx.N(c), hits)}, Nil{}} == Lv.Next{Some{Lv.Piece{len, Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, Lv.Cols.add(L.Bools.turn(cols, Nil{}), _), R.tgs(tags), R.hs(St.Ctx.N(c), hits)}, Nil{}} : Lv.Next};
        (%hn : {Lv.Next{Some{Lv.Piece{U32.to_nat(n), Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, L.Bools.turn(cols, Con{live, Nil{}}), R.tgs(tags), R.hs(St.Ctx.N(c), hits)}, Nil{}} == Lv.Next{Some{Lv.Piece{_, Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, Lv.Cols.add(L.Bools.turn(cols, Nil{}), live), R.tgs(tags), R.hs(St.Ctx.N(c), hits)}, Nil{}} : Lv.Next};
        (%cols_turn(cols, Nil{}, live) : {Lv.Next{Some{Lv.Piece{U32.to_nat(n), Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, _, R.tgs(tags), R.hs(St.Ctx.N(c), hits)}, Nil{}} == Lv.Next{Some{Lv.Piece{U32.to_nat(n), Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, Lv.Cols.add(L.Bools.turn(cols, Nil{}), live), R.tgs(tags), R.hs(St.Ctx.N(c), hits)}, Nil{}} : Lv.Next}; {==}))),
        W.GuardOk{hu, ho,
          (%Equal.sym(Nat, List.length(&2, Bool, L.Bools.turn(cols, Con{live, Nil{}})), 1n+len, cols_more(cols, live)) : {U32.to_nat(U32.inc(n)) == _ : Nat}; (%hn : {U32.to_nat(U32.inc(n)) == 1n+_ : Nat}; hi)),
          (%Equal.sym(Nat, List.length(&2, Bool, L.Bools.turn(cols, Con{live, Nil{}})), 1n+len, cols_more(cols, live)) : R.Tr(Nat.is_le(Nat.add(_, p), most)); hs), hl}}

def next_is(-c: St.Ctx, -i: Nat, -d: Nat, +most: Nat, +fm: R.Tr(N.fits(32n, most)), +p: Nat, +ps: List<&2, L.Tag>, +g: L.Guard, +live: Bool, -lv: Bool, el: R.Bl(live, lv), -l: U32,
  gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>
) -> Nexted<c, i, d, most, p, g, ps, lv, l, L.Guard.next(ps, g, live)>:
  match ps g:
    case Con{+x, +rest} L.Guard{+depth, +tags, +cols, +n, +hits}:
      Nexted{x, L.Guard{depth, tags, cols, n, hits}, rest, {==}, {==}, W.guard_less(St.Ctx.N(c), d, most, p, L.Guard{depth, tags, cols, n, hits}, 0n, l, gg)}
    case Nil{} L.Guard{+depth, +tags, +cols, +n, +hits}:
      next_new(c, i, d, most, fm, p, depth, tags, cols, n, hits, live, lv, el, l, gg)

# a field of a piece
def field_is(p: L.Tag, -b: Bool) -> {R.tg(L.Tag.in(b, p)) == Lv.Piece.field(R.tg(p), b) : Maybe<&2, Lv.Piece>}:
  match p:
    case L.Tag.none{}:
      {==}
    case L.Tag.at{j, q}:
      {==}

def hit_is(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, p: L.Tag, -k: U32) -> {R.gd(N, ds, i, L.Guard.hit(p, k, g), 0n) == Lv.Guard.hit(R.gd(N, ds, i, g, 0n), R.tg(p), Mg.Names.get(N, k)) : Lv.Guard}:
  match g p:
    case L.Guard{depth, tags, cols, n, hits} L.Tag.none{}:
      {==}
    case L.Guard{depth, tags, cols, n, hits} L.Tag.at{j, q}:
      {==}

def guard_hit(-N: Mg.Names, -d: Nat, -most: Nat, -p: Nat, g: L.Guard, x: L.Tag, -k: U32, -l: U32, hk: R.Tr(Mg.Names.has(N, k)), y: W.GuardOk<N, d, most, p, g, 0n, l>) -> W.GuardOk<N, d, most, p, L.Guard.hit(x, k, g), 0n, l>:
  match g x y:
    case L.Guard{depth, tags, cols, n, hits} L.Tag.none{} y:
      y
    case L.Guard{depth, tags, cols, n, hits} L.Tag.at{j, q} W.GuardOk{hu, ho, hn, hm, hl}:
      W.GuardOk{hu, Ar.Both{hk, ho}, hn, hm, hl}

# the guard under a binder of the tree
def depth_up(+depth: U32, +l: U32, e: {U32.to_nat(l) == Nat.add(U32.to_nat(depth), 0n) : Nat}) -> {U32.to_nat(U32.inc(l)) == Nat.add(U32.to_nat(U32.inc(depth)), 0n) : Nat}:
  %Equal.trans(U32, U.U(U32.to_nat(l)), U.U(U32.to_nat(depth)), depth, Equal.cong(Nat, U32, x => U.U(x), U32.to_nat(l), U32.to_nat(depth), Equal.trans(Nat, U32.to_nat(l), Nat.add(U32.to_nat(depth), 0n), U32.to_nat(depth), e, K.add.zero(U32.to_nat(depth)))), R.u_to(depth)) : {U32.to_nat(U32.inc(l)) == Nat.add(U32.to_nat(U32.inc(_)), 0n) : Nat}
  %Equal.sym(U32, U.U(U32.to_nat(l)), l, R.u_to(l)) : {U32.to_nat(U32.inc(l)) == Nat.add(U32.to_nat(U32.inc(_)), 0n) : Nat}
  Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(l)), 0n), U32.to_nat(U32.inc(l)), K.add.zero(U32.to_nat(U32.inc(l))))

def tree_bind(-c: St.Ctx, +d: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -most: Nat, -p: Nat, g: L.Guard, -x: L.Tag, +l: U32, +h: R.Tr(U32.is_lt(l, L.USES())), y: W.GuardOk<St.Ctx.N(c), d, most, p, g, 0n, l>) -> W.GuardOk<St.Ctx.N(c), d, most, p, L.Guard.bind(g, x), 0n, U32.inc(l)>:
  match g y:
    case L.Guard{+depth, tags, cols, n, hits} W.GuardOk{hu, ho, hn, hm, hl}:
      W.GuardOk{depth_up(depth, l, hu), ho, hn, hm,
        (%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), W.inc_level(d, hd, ud, l, h)) : R.Tr(Nat.is_le(_, P.Pow(d))); K.lt.le(U32.to_nat(l), P.Pow(d), W.lt_uses(d, hd, ud, l, h)))}

# Turns
# -----

def add_tree(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, -g: L.Guard, -ps: List<&2, L.Tag>, -t: U32, -T: Bk.Term, -es: W.Ens,
  pt: St.Is(c, w, t, T), x: W.TermOk<T, U32.to_nat(l)>, y: W.GuardOk<St.Ctx.N(c), d, most, p, g, 0n, l>, +r: W.Rest(c, d, most, w, p, U32.to_nat(l), es)) ->
  W.Rest(c, d, most, w, p, U32.to_nat(l), Con{W.En.tree{l, g, ps, t, T}, es}):
  Ar.Both{
    Lt.and2(Nat.is_le(U32.to_nat(l), U32.to_nat(l)), W.Es.le(es, U32.to_nat(l)), K.le.refl(U32.to_nat(l)), R.fst(R.Tr(W.Es.le(es, U32.to_nat(l))), W.EsOk(c, d, most, w, p, es), r)),
    Ar.Both{Ar.Both{pt, Ar.Both{x, y}}, r}}

# L.Tree.way of a number of the kind kd
def Tway(+kd: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(kd, S.K.EFQ()), 1n, Bool.pick(Nat, TakesK(kd), 0n, 2n))

def leaf_on(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +leaf: Bool, +T: Bk.Term, pt: St.Is(c, w, t, T), gt: W.TermOk<T, U32.to_nat(l)>, lok: W.Leaf.ok(leaf, True{}, t), hl: W.Front(Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest}) -> R.Tr(Lt.Leafy(T))) -> W.Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, True{}, t, W.td(rest)}), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  W.Turn.go{w, m, us, Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest}, {==}, ok, Sl.later_refl(w, m), fu,
    Ar.Both{Ar.Both{pt, Ar.Both{gt, Ar.Both{W.guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, gg), lok}}}, gr},
    +x => St.May.yes{Ar.Both{Lt.Tr.leaf{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), T, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, hl(R.snd(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest})>, W.Front(Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest}), x)), R.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest})>, W.Front(Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest}), x)}, Unit{}}}}

def tree_12(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +ek: {U.U(12n) == S.Ref.kind(t) : U32}) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Efq{}}, rest}>:
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Efq{}}, rest}>
  W.Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(W.Es.le(rest, U32.to_nat(l))), W.EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.efq{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, R.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, W.Front(rest), x)}, Unit{}}}}

def lam_next(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +gt: W.TermOk<Bk.Term.Lam{Mg.Quan.of(mm), X}, U32.to_nat(l)>, -r: L.Next, z: Nexted<c, i, d, most, p, g, ps, Ev.Quan.live(Mg.Quan.of(mm)), l, r>) -> W.Step<c, d, most, i, w, m, p, L.Tree.lam(r, St.st(m), Ar.arr(U32, us), l, S.Quan.of(mm), a, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>:
  match z:
    case Nexted{+tag, +g2, +ps2, er, +en, +gn}:
      %Equal.sym(L.Next, r, L.Next{tag, g2, ps2}, er) : W.Step<c, d, most, i, w, m, p, L.Tree.lam(_, St.st(m), Ar.arr(U32, us), l, S.Quan.of(mm), a, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>
      W.bind_go(U32.is_lt(l, L.USES()), c, d, most, i, w, m, ok, p, us, fu, l, {==}, S.Quan.of(mm), Con{W.En.tree{U32.inc(l), L.Guard.bind(g2, tag), ps2, a, X}, rest}, Con{W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest},
        +h => Ar.Both{Ar.Both{px, Ar.Both{(%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), W.inc_level(d, hd, ud, l, h)) : W.TermOk<X, _>; W.of_lam(Mg.Quan.of(mm), X, U32.to_nat(l), gt)), tree_bind(c, d, hd, ud, most, p, g2, tag, l, h, gn)}},
          Ar.Both{W.le_inc(rest, l, W.inc_level(d, hd, ud, l, h), R.fst(R.Tr(W.Es.le(rest, U32.to_nat(l))), W.EsOk(c, d, most, w, p, rest), gr)), R.snd(R.Tr(W.Es.le(rest, U32.to_nat(l))), W.EsOk(c, d, most, w, p, rest), gr)}},
        +h => x => St.May.yes{Ar.Both{Lt.Tr.tlam{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), S.Quan.of(mm), X, Lv.Next{R.tg(tag), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), R.tgs(ps2)}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, en, W.lt_uses(d, hd, ud, l, h), (%W.its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : R.Tr(_); R.fst(R.Tr(W.Es.le(rest, U32.to_nat(l))), W.EsOk(c, d, most, w, p, rest), gr)),
          (%Equal.sym(Lv.Guard, Lv.Guard.bind(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), R.tg(tag)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, L.Guard.bind(g2, tag), 0n), R.gd_tag(St.Ctx.N(c), St.Ctx.ds(c), i, g2, tag)) : Lt.Trace<d, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), Con{Lt.It.tree{1n+U32.to_nat(l), _, R.tgs(ps2), X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)}>;
          (%W.inc_level(d, hd, ud, l, h) : Lt.Trace<d, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), Con{Lt.It.tree{_, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, L.Guard.bind(g2, tag), 0n), R.tgs(ps2), X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)}>; R.fst(Lt.Trace<d, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.tree{U32.inc(l), L.Guard.bind(g2, tag), ps2, a, X}, rest})>, W.Front(Con{W.En.tree{U32.inc(l), L.Guard.bind(g2, tag), ps2, a, X}, rest}), x)))}, Unit{}}})

def tree_9(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +ek: {U.U(9n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View}, +gt: W.TermOk<Bk.Term.Lam{Mg.Quan.of(mm), X}, U32.to_nat(l)>) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>:
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : W.Step<c, d, most, i, w, m, p, L.Tree.row(9n, _, Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>
  lam_next(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, px, gt, L.Guard.next(ps, g, S.Quan.live(S.Quan.of(mm))), next_is(c, i, d, most, fm, p, ps, g, S.Quan.live(S.Quan.of(mm)), Ev.Quan.live(Mg.Quan.of(mm)), W.live_of(mm), l, gg))

def prj_next(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +gt: W.TermOk<Bk.Term.Prj{X}, U32.to_nat(l)>, -r: L.Next, z: Nexted<c, i, d, most, p, g, ps, True{}, l, r>) -> W.Step<c, d, most, i, w, m, p, L.Tree.prj(r, St.st(m), Ar.arr(U32, us), l, a, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Prj{X}}, rest}>:
  match z:
    case Nexted{+tag, +g2, +ps2, er, +en, +gn}:
      %Equal.sym(L.Next, r, L.Next{tag, g2, ps2}, er) : W.Step<c, d, most, i, w, m, p, L.Tree.prj(_, St.st(m), Ar.arr(U32, us), l, a, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Prj{X}}, rest}>
      W.Turn.go{w, m, us, Con{W.En.tree{l, g2, Con{L.Tag.in(False{}, tag), Con{L.Tag.in(True{}, tag), ps2}}, a, X}, rest}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(W.Es.le(Con{W.En.tree{l, g2, Con{L.Tag.in(False{}, tag), Con{L.Tag.in(True{}, tag), ps2}}, a, X}, rest}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{W.En.tree{l, g2, Con{L.Tag.in(False{}, tag), Con{L.Tag.in(True{}, tag), ps2}}, a, X}, rest}), add_tree(c, d, most, w, p, l, g2, Con{L.Tag.in(False{}, tag), Con{L.Tag.in(True{}, tag), ps2}}, a, X, rest, px, W.of_same(X, Bk.Term.Prj{X}, U32.to_nat(l), {==}, {==}, gt), gn, gr)),
        x => St.May.yes{Ar.Both{Lt.Tr.tprj{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), X, Lv.Next{R.tg(tag), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), R.tgs(ps2)}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, en,
          (%field_is(tag, False{}) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), Con{_, Con{Lv.Piece.field(R.tg(tag), True{}), R.tgs(ps2)}}, X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)}>;
          (%field_is(tag, True{}) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), Con{R.tg(L.Tag.in(False{}, tag)), Con{_, R.tgs(ps2)}}, X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)}>; R.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.tree{l, g2, Con{L.Tag.in(False{}, tag), Con{L.Tag.in(True{}, tag), ps2}}, a, X}, rest})>, W.Front(Con{W.En.tree{l, g2, Con{L.Tag.in(False{}, tag), Con{L.Tag.in(True{}, tag), ps2}}, a, X}, rest}), x)))}, Unit{}}}}

def tree_10(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +ek: {U.U(10n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View}, +gt: W.TermOk<Bk.Term.Prj{X}, U32.to_nat(l)>) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Prj{X}}, rest}>:
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Prj{X}}, rest}>
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Prj{X}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : W.Step<c, d, most, i, w, m, p, L.Tree.row(10n, _, Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Prj{X}}, rest}>
  prj_next(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, px, gt, L.Guard.next(ps, g, True{}), next_is(c, i, d, most, fm, p, ps, g, True{}, True{}, {==}, l, gg))

def mat_next(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, b, X), +py: St.Is(c, w, e, Y), +ha: R.Tr(Mg.Names.has(St.Ctx.N(c), a)), +gt: W.TermOk<Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}, U32.to_nat(l)>, -r: L.Next, z: Nexted<c, i, d, most, p, g, ps, True{}, l, r>) -> W.Step<c, d, most, i, w, m, p, L.Tree.mat(r, St.st(m), Ar.arr(U32, us), l, a, b, e, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}}, rest}>:
  match z:
    case Nexted{+tag, +g2, +ps2, er, +en, +gn}:
      %Equal.sym(L.Next, r, L.Next{tag, g2, ps2}, er) : W.Step<c, d, most, i, w, m, p, L.Tree.mat(_, St.st(m), Ar.arr(U32, us), l, a, b, e, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}}, rest}>
      W.Turn.go{w, m, us, Con{W.En.tree{l, L.Guard.hit(tag, a, g2), ps2, b, X}, Con{W.En.tree{l, g2, Con{tag, ps2}, e, Y}, rest}}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(W.Es.le(Con{W.En.tree{l, L.Guard.hit(tag, a, g2), ps2, b, X}, Con{W.En.tree{l, g2, Con{tag, ps2}, e, Y}, rest}}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{W.En.tree{l, L.Guard.hit(tag, a, g2), ps2, b, X}, Con{W.En.tree{l, g2, Con{tag, ps2}, e, Y}, rest}}), add_tree(c, d, most, w, p, l, L.Guard.hit(tag, a, g2), ps2, b, X, Con{W.En.tree{l, g2, Con{tag, ps2}, e, Y}, rest}, px, R.fst(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, W.of_two(X, Y, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}, U32.to_nat(l), {==}, {==}, gt)), guard_hit(St.Ctx.N(c), d, most, p, g2, tag, a, l, ha, gn), add_tree(c, d, most, w, p, l, g2, Con{tag, ps2}, e, Y, rest, py, R.snd(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, W.of_two(X, Y, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gn, gr))),
        x => St.May.yes{Ar.Both{Lt.Tr.tmat{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), Mg.Names.get(St.Ctx.N(c), a), X, Y, Lv.Next{R.tg(tag), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), R.tgs(ps2)}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, en,
          (%hit_is(St.Ctx.N(c), St.Ctx.ds(c), i, g2, tag, a) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), _, R.tgs(ps2), X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.tree{l, g2, Con{tag, ps2}, e, Y}, rest})}>; R.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.tree{l, L.Guard.hit(tag, a, g2), ps2, b, X}, Con{W.En.tree{l, g2, Con{tag, ps2}, e, Y}, rest}})>, W.Front(Con{W.En.tree{l, L.Guard.hit(tag, a, g2), ps2, b, X}, Con{W.En.tree{l, g2, Con{tag, ps2}, e, Y}, rest}}), x))}, Unit{}}}}

def tree_11(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, b, X), +py: St.Is(c, w, e, Y), +ha: R.Tr(Mg.Names.has(St.Ctx.N(c), a)), +ek: {U.U(11n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View}, +gt: W.TermOk<Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}, U32.to_nat(l)>) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}}, rest}>:
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}}, rest}>
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : W.Step<c, d, most, i, w, m, p, L.Tree.row(11n, _, Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}}, rest}>
  mat_next(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, Y, px, py, ha, gt, L.Guard.next(ps, g, True{}), next_is(c, i, d, most, fm, p, ps, g, True{}, True{}, {==}, l, gg))

# Calls
# -----

def NotVar(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.Var{_}:
      False{}
    case _:
      True{}

def leafy_not(-q: Bk.Quan, -X: Bk.Term, Y: Bk.Term, h: R.Tr(NotVar(Y))) -> R.Tr(Lt.Leafy(Bk.Term.App{q, X, Y})):
  match Y:
    case Bk.Term.Var{a0}:
      K.ff(R.Tr(Lt.Leafy(Bk.Term.App{q, X, Bk.Term.Var{a0}})), h)
    case Bk.Term.Ref{a0}:
      {==}
    case Bk.Term.Ann{a0, a1}:
      {==}
    case Bk.Term.Let{a0, a1, a2}:
      {==}
    case Bk.Term.Typ{a0}:
      {==}
    case Bk.Term.Min{a0, a1}:
      {==}
    case Bk.Term.All{a0, a1, a2}:
      {==}
    case Bk.Term.Lam{a0, a1}:
      {==}
    case Bk.Term.App{a0, a1, a2}:
      {==}
    case Bk.Term.Sig{a0, a1, a2}:
      {==}
    case Bk.Term.Tup{a0, a1, a2}:
      {==}
    case Bk.Term.Prj{a0}:
      {==}
    case Bk.Term.Enu{a0}:
      {==}
    case Bk.Term.Lab{a0}:
      {==}
    case Bk.Term.Mat{a0, a1, a2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a0, a1, a2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{a0, a1, a2}:
      {==}

def shut_not(Y: Bk.Term, h: R.Tr(Nat.is_eq(Mg.Term.loose(Y), 0n))) -> R.Tr(NotVar(Y)):
  match Y:
    case Bk.Term.Var{a0}:
      h
    case Bk.Term.Ref{a0}:
      {==}
    case Bk.Term.Ann{a0, a1}:
      {==}
    case Bk.Term.Let{a0, a1, a2}:
      {==}
    case Bk.Term.Typ{a0}:
      {==}
    case Bk.Term.Min{a0, a1}:
      {==}
    case Bk.Term.All{a0, a1, a2}:
      {==}
    case Bk.Term.Lam{a0, a1}:
      {==}
    case Bk.Term.App{a0, a1, a2}:
      {==}
    case Bk.Term.Sig{a0, a1, a2}:
      {==}
    case Bk.Term.Tup{a0, a1, a2}:
      {==}
    case Bk.Term.Prj{a0}:
      {==}
    case Bk.Term.Enu{a0}:
      {==}
    case Bk.Term.Lab{a0}:
      {==}
    case Bk.Term.Mat{a0, a1, a2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a0, a1, a2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{a0, a1, a2}:
      {==}

def sucs_not(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, z: R.Fa(Nat.is_eq(n, 0n))) -> R.Tr(NotVar(Mg.Sucs(n, s, u, X))):
  match n:
    case 0n:
      K.ft(R.Tr(NotVar(X)), z)
    case 1n+p:
      {==}

# only a term of the kind of the variables is a variable
def not_var(k: Nat, -N: Mg.Names, -w: Mg.Rows, -t: U32, +Y: Bk.Term, v: Mg.Viewed(N, w, t, Mg.Form(k), k, Y)) -> R.Tr(Bool.or(Nat.is_eq(k, 23n), NotVar(Y))):
  match k v:
    case 0n v:
      Empty.absurd(R.Tr(NotVar(Y)), v)
    case 1n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 1n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 2n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 2n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 3n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 3n, S.Ref.at(t)), eq) : R.Tr(NotVar(_))
      {==}
    case 4n Mg.View1b{m, +a, b, e, X, r, px, ok, eq}:
      shut_not(Y, K.and.l(Nat.is_eq(Mg.Term.loose(Y), 0n), Mg.Term.below(Y, U32.to_nat(a)), (%Equal.sym(Bk.Term, Y, X, eq) : R.Tr(Bool.and(Nat.is_eq(Mg.Term.loose(_), 0n), Mg.Term.below(_, U32.to_nat(a)))); ok)))
    case 5n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 5n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 6n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 6n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 7n Mg.View3{m, a, b, e, X, Y1, Z, r, px, py, pz, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made3(7n, X, Y1, Z), eq) : R.Tr(NotVar(_))
      {==}
    case 8n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 8n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 9n Mg.View1{m, a, b, e, X, r, px, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 9n, m, a, X), eq) : R.Tr(NotVar(_))
      {==}
    case 10n Mg.View1{m, a, b, e, X, r, px, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 10n, m, a, X), eq) : R.Tr(NotVar(_))
      {==}
    case 11n Mg.View2b{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 11n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 12n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 12n, S.Ref.at(t)), eq) : R.Tr(NotVar(_))
      {==}
    case 13n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 13n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 14n Mg.View1b{m, +a, b, e, X, r, px, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 14n, m, a, X), eq) : R.Tr(NotVar(_))
      sucs_not(U32.to_nat(a), Mg.Names.get(N, 5), Mg.Names.get(N, 4), X, Cp.nz(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok))))
    case 15n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 15n, S.Ref.at(t)), eq) : R.Tr(NotVar(_))
      {==}
    case 16n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 16n, S.Ref.at(t)), eq) : R.Tr(NotVar(_))
      {==}
    case 17n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 17n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 18n Mg.View2{m, a, b, e, X, Y1, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 18n, m, a, X, Y1), eq) : R.Tr(NotVar(_))
      {==}
    case 19n Mg.View1{m, a, b, e, X, r, px, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 19n, m, a, X), eq) : R.Tr(NotVar(_))
      {==}
    case 20n Mg.ViewL{ks, ok, p, eq}:
      %Equal.sym(Bk.Term, Y, Bk.Term.Enu{ks}, eq) : R.Tr(NotVar(_))
      {==}
    case 21n Mg.View3{m, a, b, e, X, Y1, Z, r, px, py, pz, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made3(21n, X, Y1, Z), eq) : R.Tr(NotVar(_))
      {==}
    case 22n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 22n, S.Ref.at(t)), eq) : R.Tr(NotVar(_))
      {==}
    case 23n Mg.View0{ok, eq, cu0}:
      {==}
    case 24n+j v:
      Empty.absurd(R.Tr(NotVar(Y)), v)

def or_r(-a: Bool, -b: Bool, e: R.Fa(a), h: R.Tr(Bool.or(a, b))) -> R.Tr(b):
  (%e : R.Tr(Bool.or(_, b)); h)

def arg_not(-N: Mg.Names, -w: Mg.Rows, +t: U32, +Y: Bk.Term, p: Mg.Is<N, w, t, Y>, e: R.Fa(S.Ref.is(t, S.K.VAR()))) -> R.Tr(NotVar(Y)):
  or_r(Nat.is_eq(Mg.Knd(t), 23n), NotVar(Y), (%R.eq_u(S.Ref.kind(t), 23) : R.Fa(_); e), not_var(Mg.Knd(t), N, w, t, Y, Mg.Is.view.at(N, w, t, Y, p)))

# the tag of a variable
def tag0(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, -d: Nat, -most: Nat, -p: Nat, g: L.Guard, +l: U32, +x: U32, gg: W.GuardOk<N, d, most, p, g, 0n, l>) -> {R.tg(L.Guard.tag(g, l, x)) == Lv.Tags.at(Lv.Guard.tags(R.gd(N, ds, i, g, 0n)), U32.to_nat(x)) : Maybe<&2, Lv.Piece>}:
  match gg:
    case W.GuardOk{hu, ho, hn, hm, hl}:
      R.tag_at(N, ds, i, g, 0n, l, x, hu)

def node_var(live: Bool, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +el: R.Bl(live, Ev.Quan.live(Mg.Quan.of(mm))), +xo: W.TermOk<X, U32.to_nat(l)>, +lo: R.Tr(Nat.is_le(1n+U32.to_nat(S.Ref.at(b)), U32.to_nat(l))), +hh: R.Tr(Hd(X))) -> W.Step<c, d, most, i, w, m, p, L.Tree.node.if(live, St.st(m), Ar.arr(U32, us), U32.sub(l, U32.inc(S.Ref.at(b))), L.Todo.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, W.td(rest)}), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Bk.Term.Var{U32.to_nat(S.Ref.at(b))}}}, rest}>:
  match live:
    case True{}:
      %Equal.sym(U32, U32.sub(l, U32.inc(S.Ref.at(b))), U.U(Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b)))), W.level_at(l, S.Ref.at(b), lo)) : W.Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), _, L.Todo.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, W.td(rest)}), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Bk.Term.Var{U32.to_nat(S.Ref.at(b))}}}, rest}>
      W.use_of(c, d, most, i, w, m, ok, p, us, fu, Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b))), Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}, R.snd(R.Tr(W.Es.le(Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}), add_tree(c, d, most, w, p, l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X, rest, px, xo, W.guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, gg), gr)), Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Bk.Term.Var{U32.to_nat(S.Ref.at(b))}}}, rest},
        us2 => sp => x => St.May.yes{Ar.Both{Lt.Tr.node{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), Mg.Quan.of(mm), X, U32.to_nat(S.Ref.at(b)), Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b))), W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), us2, {==}, hh, W.level_is(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), lo),
      W.level_lt(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), P.Pow(d), lo, W.guard_l(St.Ctx.N(c), d, most, 1n+p, g, 0n, l, gg)), Lt.Taken.live{R.sym_b(True{}, Ev.Quan.live(Mg.Quan.of(mm)), el), sp},
      (%tag0(St.Ctx.N(c), St.Ctx.ds(c), i, d, most, 1n+p, g, l, S.Ref.at(b), gg) : Lt.Trace<d, us2, Con{Lt.It.tree{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), Con{_, R.tgs(ps)}, X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)}>; R.fst(Lt.Trace<d, us2, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest})>, W.Front(Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}), x))}, Unit{}}})
    case False{}:
      W.Turn.go{w, m, us, Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(W.Es.le(Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}), add_tree(c, d, most, w, p, l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X, rest, px, xo, W.guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, gg), gr)),
        x => St.May.yes{Ar.Both{Lt.Tr.node{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), Mg.Quan.of(mm), X, U32.to_nat(S.Ref.at(b)), Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b))), W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), us, {==}, hh, W.level_is(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), lo),
      W.level_lt(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), P.Pow(d), lo, W.guard_l(St.Ctx.N(c), d, most, 1n+p, g, 0n, l, gg)), Lt.Taken.dead{R.sym_b(False{}, Ev.Quan.live(Mg.Quan.of(mm)), el), {==}},
      (%tag0(St.Ctx.N(c), St.Ctx.ds(c), i, d, most, 1n+p, g, l, S.Ref.at(b), gg) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), Con{_, R.tgs(ps)}, X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)}>; R.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest})>, W.Front(Con{W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}, rest}), x))}, Unit{}}}}

def var_view(-N: Mg.Names, -w: Mg.Rows, -t: U32, -Y: Bk.Term, v: Mg.View0<N, t, 23n, Y>) -> {Y == Bk.Term.Var{U32.to_nat(S.Ref.at(t))} : Bk.Term}:
  match v:
    case Mg.View0{ok, eq, cu0}:
      eq

def var_is(-N: Mg.Names, -w: Mg.Rows, +t: U32, -Y: Bk.Term, p: Mg.Is<N, w, t, Y>, h: R.Tr(S.Ref.is(t, S.K.VAR()))) -> {Y == Bk.Term.Var{U32.to_nat(S.Ref.at(t))} : Bk.Term}:
  var_view(N, w, t, Y, Mg.Is.view(N, w, t, Y, p, 23n, Equal.cong(U32, Nat, z => U32.to_nat(z), S.Ref.kind(t), 23, Q.eq.of(S.Ref.kind(t), 23, h))))

def app_parts(+X: Bk.Term, +Y: Bk.Term, -q: Bk.Quan, +l: Nat, x: W.TermOk<Bk.Term.App{q, X, Y}, l>) -> Ar.Both<W.TermOk<X, l>, W.TermOk<Y, l>>:
  W.of_two(X, Y, Bk.Term.App{q, X, Y}, l, {==}, {==}, x)

def node_at(v: Bool, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +pt: St.Is(c, w, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}), +ev: {S.Ref.is(b, S.K.VAR()) == v : Bool}, +gt: W.TermOk<Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l)>, +hh: R.Tr(Hd(X))) -> W.Step<c, d, most, i, w, m, p, L.Tree.node(v, St.st(m), Ar.arr(U32, us), l, g, ps, mm, a, b, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>:
  match v:
    case True{}:
      +eY = var_is(St.Ctx.N(c), w, b, Y, py, ev)
      %Equal.sym(Bk.Term, Y, Bk.Term.Var{U32.to_nat(S.Ref.at(b))}, eY) : W.Step<c, d, most, i, w, m, p, L.Tree.node(True{}, St.st(m), Ar.arr(U32, us), l, g, ps, mm, a, b, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, _}}, rest}>
      node_var(S.Quan.live(S.Quan.of(mm)), c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, px, W.live_of(mm), R.fst(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, app_parts(X, Y, Mg.Quan.of(mm), U32.to_nat(l), gt)),
        W.term_lo(Bk.Term.Var{U32.to_nat(S.Ref.at(b))}, U32.to_nat(l), W.term_is(Y, Bk.Term.Var{U32.to_nat(S.Ref.at(b))}, U32.to_nat(l), eY, R.snd(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, app_parts(X, Y, Mg.Quan.of(mm), U32.to_nat(l), gt)))), hh)
    case False{}:
      leaf_on(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, Bk.Term.App{Mg.Quan.of(mm), X, Y}, pt, gt, Unit{}, x => leafy_not(Mg.Quan.of(mm), X, Y, arg_not(St.Ctx.N(c), w, b, Y, py, ev)))

def tree_2(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +pt: St.Is(c, w, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}), +ek: {U.U(2n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View}, +gt: W.TermOk<Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l)>, +hh: R.Tr(Hd(X))) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>:
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : W.Step<c, d, most, i, w, m, p, L.Tree.row(2n, _, Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  node_at(S.Ref.is(b, S.K.VAR()), c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, Y, px, py, pt, {==}, gt, hh)

def sucs_leafy(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, z: R.Fa(Nat.is_eq(n, 0n))) -> R.Tr(Lt.Leafy(Mg.Sucs(n, s, u, X))):
  match n:
    case 0n:
      K.ft(R.Tr(Lt.Leafy(X)), z)
    case 1n+p:
      {==}

# Any part of the case tree
# -------------------------

def way_leaf(-t: U32, -k: Nat, ek: {U.U(k) == S.Ref.kind(t) : U32}, h: {Tway(U.U(k)) == 2n : Nat}) -> {L.Tree.way(t) == 2n : Nat}:
  %ek : {Tway(_) == 2n : Nat}
  h

def tree_leaf(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +leaf: Bool, +T: Bk.Term, pt: St.Is(c, w, t, T), gt: W.TermOk<T, U32.to_nat(l)>, ew: {L.Tree.way(t) == 2n : Nat}, lok: W.Leaf.ok(leaf, True{}, t), hl: W.Front(Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest}) -> R.Tr(Lt.Leafy(T))) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  %Equal.sym(Nat, L.Tree.way(t), 2n, ew) : W.Step<c, d, most, i, w, m, p, L.Tree.go(_, St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>
  leaf_on(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, leaf, T, pt, gt, lok, hl)

# the kinds that are not told by the kind alone
def leaf_open(-t: U32, -k: Nat, ek: {U.U(k) == S.Ref.kind(t) : U32}, h: R.Tr(Bool.or(U32.is_eq(U.U(k), S.K.APP()), U32.is_eq(U.U(k), S.K.FLT())))) -> W.Leaf.ok(True{}, True{}, t):
  Ar.Both{{==}, (%ek : R.Tr(Bool.or(U32.is_eq(_, S.K.APP()), U32.is_eq(_, S.K.FLT()))); h)}

def tree_at(k: Nat, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: R.Tr(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +T: Bk.Term, +pt: St.Is(c, w, t, T), +ek: {U.U(k) == S.Ref.kind(t) : U32}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T), +gt: W.TermOk<T, U32.to_nat(l)>) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  match k v:
    case 0n v:
      Empty.absurd(W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>, v)
    case 1n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, True{}, T, pt, gt, way_leaf(t, 1n, ek, {==}), leaf_open(t, 1n, ek, {==}), x => x)
    case 2n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 2n, mm, a, X, Y), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      tree_2(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, Y, px, py, (%eq : St.Is(c, w, t, _); pt), ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), W.term_is(T, Mg.Made2(St.Ctx.N(c), 2n, mm, a, X, Y), U32.to_nat(l), eq, gt), hd_takes(St.Ctx.N(c), w, a, X, px, S.Ref.kind(a), {==}, ok1))
    case 3n Mg.View0{ok1, +eq, cu0}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 3n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 3n, S.Ref.at(t)), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 4n Mg.View1b{+mm, +a, +b, +e, +X, r, +px, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, True{}, T, pt, gt, way_leaf(t, 4n, ek, {==}), leaf_open(t, 4n, ek, {==}), x => x)
    case 5n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 5n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 5n, mm, a, X, Y), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 6n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 6n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 6n, mm, a, X, Y), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 7n Mg.View3{+mm, +a, +b, +e, +X, +Y, +Z, r, +px, +py, +pz, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 7n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made3(7n, X, Y, Z), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 8n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 8n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 8n, mm, a, X, Y), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 9n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      %Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 9n, mm, a, X), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      tree_9(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, px, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), W.term_is(T, Mg.Made1(St.Ctx.N(c), 9n, mm, a, X), U32.to_nat(l), eq, gt))
    case 10n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      %Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 10n, mm, a, X), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      tree_10(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, px, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), W.term_is(T, Mg.Made1(St.Ctx.N(c), 10n, mm, a, X), U32.to_nat(l), eq, gt))
    case 11n Mg.View2b{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 11n, mm, a, X, Y), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      tree_11(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, Y, px, py, ok1, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), W.term_is(T, Mg.Made2(St.Ctx.N(c), 11n, mm, a, X, Y), U32.to_nat(l), eq, gt))
    case 12n Mg.View0{ok1, +eq, cu0}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 12n, S.Ref.at(t)), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      tree_12(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, ek)
    case 13n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 13n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 13n, mm, a, X, Y), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 14n Mg.View1b{+mm, +a, +b, +e, +X, r, +px, +ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 14n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 14n, mm, a, X), eq) : R.Tr(Lt.Leafy(_)); sucs_leafy(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X, Cp.nz(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok1))))))
    case 15n Mg.View0{ok1, +eq, cu0}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 15n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 15n, S.Ref.at(t)), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 16n Mg.View0{ok1, +eq, cu0}:
      Rf.free_no(S.Ref.at(t), (%eq : R.Tr(Mg.Term.below(_, 0n)); W.term_be(T, U32.to_nat(l), gt)), W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>)
    case 17n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 17n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 17n, mm, a, X, Y), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 18n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 18n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 18n, mm, a, X, Y), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 19n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 19n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 19n, mm, a, X), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 20n Mg.ViewL{+ks, ok1, p1, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 20n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 21n Mg.View3{+mm, +a, +b, +e, +X, +Y, +Z, r, +px, +py, +pz, +eq}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 21n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made3(21n, X, Y, Z), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 22n Mg.View0{ok1, +eq, cu0}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 22n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 22n, S.Ref.at(t)), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 23n Mg.View0{ok1, +eq, cu0}:
      tree_leaf(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 23n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 23n, S.Ref.at(t)), eq) : R.Tr(Lt.Leafy(_)); {==}))
    case 24n+j v:
      Empty.absurd(W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>, v)

# one turn of the walk at a part of the case tree
def tree_go(
  -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat,
  +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +T: Bk.Term, +rest: W.Ens,
  +no: St.NamesOk<St.Ctx.N(c)>, +fm: R.Tr(N.fits(32n, most)), +pt: St.Is(c, w, t, T), +gt: W.TermOk<T, U32.to_nat(l)>,
  +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest)
) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  tree_at(Mg.Knd(t), c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, T, pt, R.u_to(S.Ref.kind(t)), Mg.Is.view.at(St.Ctx.N(c), w, t, T, pt), gt)
