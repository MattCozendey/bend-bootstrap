import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./meaning.bend as Mg
import ./kind_way.bend as KW
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# Store node kind eliminators by Mg.Form(k) and KW.Shape.old(k)
# =============================================================

def form_eq_bool(+x: Nat, +y: Nat, e: {x == y : Nat}) -> Bo.True(Nat.is_eq(x, y)):
  %e : Bo.True(Nat.is_eq(x, _))
  K.eq.refl(x)

def form_ne(-G: Type, +x: Nat, +y: Nat, e: {x == y : Nat}, h: Bo.False(Nat.is_eq(x, y))) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(x, y), True{}, Equal.sym(Bool, Nat.is_eq(x, y), False{}, h), form_eq_bool(x, y, e)))

# Single 25-case partition of k: Nat by Mg.Form(k)
type K0<-k: Nat> is Data:
  K0.k3{e: {k == 3n : Nat}}
  K0.k12{e: {k == 12n : Nat}}
  K0.k15{e: {k == 15n : Nat}}
  K0.k16{e: {k == 16n : Nat}}
  K0.k22{e: {k == 22n : Nat}}
  K0.k23{e: {k == 23n : Nat}}

type K1<-k: Nat> is Data:
  K1.k9{e: {k == 9n : Nat}}
  K1.k10{e: {k == 10n : Nat}}
  K1.k19{e: {k == 19n : Nat}}

type K2<-k: Nat> is Data:
  K2.k4{e: {k == 4n : Nat}}
  K2.k14{e: {k == 14n : Nat}}

type K3<-k: Nat> is Data:
  K3.k1{e: {k == 1n : Nat}}
  K3.k2{e: {k == 2n : Nat}}
  K3.k5{e: {k == 5n : Nat}}
  K3.k6{e: {k == 6n : Nat}}
  K3.k8{e: {k == 8n : Nat}}
  K3.k13{e: {k == 13n : Nat}}
  K3.k17{e: {k == 17n : Nat}}
  K3.k18{e: {k == 18n : Nat}}

type K5<-k: Nat> is Data:
  K5.k7{e: {k == 7n : Nat}}
  K5.k21{e: {k == 21n : Nat}}

type K7<-k: Nat> is Data:
  K7.k0{e: {k == 0n : Nat}}
  K7.k24{j: Nat, e: {k == 24n+j : Nat}}

type KView<-k: Nat> is Data:
  KV.f0{w: K0<k>, ef: {Mg.Form(k) == 0n : Nat}}
  KV.f1{w: K1<k>, ef: {Mg.Form(k) == 1n : Nat}}
  KV.f2{w: K2<k>, ef: {Mg.Form(k) == 2n : Nat}}
  KV.f3{w: K3<k>, ef: {Mg.Form(k) == 3n : Nat}}
  KV.f4{e: {k == 11n : Nat}, ef: {Mg.Form(k) == 4n : Nat}}
  KV.f5{w: K5<k>, ef: {Mg.Form(k) == 5n : Nat}}
  KV.f6{e: {k == 20n : Nat}, ef: {Mg.Form(k) == 6n : Nat}}
  KV.f7{w: K7<k>, ef: {Mg.Form(k) == 7n : Nat}}

def k_view(k: Nat) -> KView<k>:
  match k:
    case 0n: KV.f7{K7.k0{{==}}, {==}}
    case 1n: KV.f3{K3.k1{{==}}, {==}}
    case 2n: KV.f3{K3.k2{{==}}, {==}}
    case 3n: KV.f0{K0.k3{{==}}, {==}}
    case 4n: KV.f2{K2.k4{{==}}, {==}}
    case 5n: KV.f3{K3.k5{{==}}, {==}}
    case 6n: KV.f3{K3.k6{{==}}, {==}}
    case 7n: KV.f5{K5.k7{{==}}, {==}}
    case 8n: KV.f3{K3.k8{{==}}, {==}}
    case 9n: KV.f1{K1.k9{{==}}, {==}}
    case 10n: KV.f1{K1.k10{{==}}, {==}}
    case 11n: KV.f4{{==}, {==}}
    case 12n: KV.f0{K0.k12{{==}}, {==}}
    case 13n: KV.f3{K3.k13{{==}}, {==}}
    case 14n: KV.f2{K2.k14{{==}}, {==}}
    case 15n: KV.f0{K0.k15{{==}}, {==}}
    case 16n: KV.f0{K0.k16{{==}}, {==}}
    case 17n: KV.f3{K3.k17{{==}}, {==}}
    case 18n: KV.f3{K3.k18{{==}}, {==}}
    case 19n: KV.f1{K1.k19{{==}}, {==}}
    case 20n: KV.f6{{==}, {==}}
    case 21n: KV.f5{K5.k21{{==}}, {==}}
    case 22n: KV.f0{K0.k22{{==}}, {==}}
    case 23n: KV.f0{K0.k23{{==}}, {==}}
    case 24n+j: KV.f7{K7.k24{j, {==}}, {==}}

def elim_k0(-k: Nat, -G: Nat -> Type, w: K0<k>, h3: G(3n), h12: G(12n), h15: G(15n), h16: G(Nu.n16()), h22: G(Nu.n22()), h23: G(Nu.n23())) -> G(k):
  match w:
    case K0.k3{e}: %Equal.sym(Nat, k, 3n, e) : G(_); h3
    case K0.k12{e}: %Equal.sym(Nat, k, 12n, e) : G(_); h12
    case K0.k15{e}: %Equal.sym(Nat, k, 15n, e) : G(_); h15
    case K0.k16{e}: %Equal.sym(Nat, k, Nu.n16(), e) : G(_); h16
    case K0.k22{e}: %Equal.sym(Nat, k, Nu.n22(), e) : G(_); h22
    case K0.k23{e}: %Equal.sym(Nat, k, Nu.n23(), e) : G(_); h23

def elim_k1(-k: Nat, -G: Nat -> Type, w: K1<k>, h9: G(9n), h10: G(10n), h19: G(Nu.n19())) -> G(k):
  match w:
    case K1.k9{e}: %Equal.sym(Nat, k, 9n, e) : G(_); h9
    case K1.k10{e}: %Equal.sym(Nat, k, 10n, e) : G(_); h10
    case K1.k19{e}: %Equal.sym(Nat, k, Nu.n19(), e) : G(_); h19

def elim_k2(-k: Nat, -G: Nat -> Type, w: K2<k>, h4: G(4n), h14: G(14n)) -> G(k):
  match w:
    case K2.k4{e}: %Equal.sym(Nat, k, 4n, e) : G(_); h4
    case K2.k14{e}: %Equal.sym(Nat, k, 14n, e) : G(_); h14

def elim_k3(-k: Nat, -G: Nat -> Type, w: K3<k>, h1: G(1n), h2: G(2n), h5: G(5n), h6: G(6n), h8: G(8n), h13: G(13n), h17: G(Nu.n17()), h18: G(Nu.n18())) -> G(k):
  match w:
    case K3.k1{e}: %Equal.sym(Nat, k, 1n, e) : G(_); h1
    case K3.k2{e}: %Equal.sym(Nat, k, 2n, e) : G(_); h2
    case K3.k5{e}: %Equal.sym(Nat, k, 5n, e) : G(_); h5
    case K3.k6{e}: %Equal.sym(Nat, k, 6n, e) : G(_); h6
    case K3.k8{e}: %Equal.sym(Nat, k, 8n, e) : G(_); h8
    case K3.k13{e}: %Equal.sym(Nat, k, 13n, e) : G(_); h13
    case K3.k17{e}: %Equal.sym(Nat, k, Nu.n17(), e) : G(_); h17
    case K3.k18{e}: %Equal.sym(Nat, k, Nu.n18(), e) : G(_); h18

def elim_k5(-k: Nat, -G: Nat -> Type, w: K5<k>, h7: G(7n), h21: G(Nu.n21())) -> G(k):
  match w:
    case K5.k7{e}: %Equal.sym(Nat, k, 7n, e) : G(_); h7
    case K5.k21{e}: %Equal.sym(Nat, k, Nu.n21(), e) : G(_); h21

def on_form0_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: Bo.True(Nat.is_eq(Mg.Form(k), 0n)), h3: G(3n), h12: G(12n), h15: G(15n), h16: G(Nu.n16()), h22: G(Nu.n22()), h23: G(Nu.n23())) -> G(k):
  match v:
    case KV.f0{w, _}: elim_k0(k, G, w, h3, h12, h15, h16, h22, h23)
    case KV.f1{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 0n)); f))
    case KV.f2{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 0n)); f))
    case KV.f3{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 0n)); f))
    case KV.f4{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 0n)); f))
    case KV.f5{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 0n)); f))
    case KV.f6{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 0n)); f))
    case KV.f7{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 0n)); f))

def on_form0(+k: Nat, -G: Nat -> Type, f: Bo.True(Nat.is_eq(Mg.Form(k), 0n)), h3: G(3n), h12: G(12n), h15: G(15n), h16: G(Nu.n16()), h22: G(Nu.n22()), h23: G(Nu.n23())) -> G(k):
  on_form0_v(k, G, k_view(k), f, h3, h12, h15, h16, h22, h23)

def on_form0_eq(+k: Nat, -G: Nat -> Type, f: {Mg.Form(k) == 0n : Nat}, h3: G(3n), h12: G(12n), h15: G(15n), h16: G(Nu.n16()), h22: G(Nu.n22()), h23: G(Nu.n23())) -> G(k):
  on_form0(k, G, form_eq_bool(Mg.Form(k), 0n, f), h3, h12, h15, h16, h22, h23)

def on_form1_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: Bo.True(Nat.is_eq(Mg.Form(k), 1n)), h9: G(9n), h10: G(10n), h19: G(Nu.n19())) -> G(k):
  match v:
    case KV.f1{w, _}: elim_k1(k, G, w, h9, h10, h19)
    case KV.f0{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 1n)); f))
    case KV.f2{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 1n)); f))
    case KV.f3{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 1n)); f))
    case KV.f4{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 1n)); f))
    case KV.f5{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 1n)); f))
    case KV.f6{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 1n)); f))
    case KV.f7{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 1n)); f))

def on_form1(+k: Nat, -G: Nat -> Type, f: Bo.True(Nat.is_eq(Mg.Form(k), 1n)), h9: G(9n), h10: G(10n), h19: G(Nu.n19())) -> G(k):
  on_form1_v(k, G, k_view(k), f, h9, h10, h19)

def on_form1_eq(+k: Nat, -G: Nat -> Type, f: {Mg.Form(k) == 1n : Nat}, h9: G(9n), h10: G(10n), h19: G(Nu.n19())) -> G(k):
  on_form1(k, G, form_eq_bool(Mg.Form(k), 1n, f), h9, h10, h19)

def on_form34_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: Bo.True(Bool.or(Nat.is_eq(Mg.Form(k), 3n), Nat.is_eq(Mg.Form(k), 4n))), h1: G(1n), h2: G(2n), h5: G(5n), h6: G(6n), h8: G(8n), h11: G(11n), h13: G(13n), h17: G(Nu.n17()), h18: G(Nu.n18())) -> G(k):
  match v:
    case KV.f3{w, _}: elim_k3(k, G, w, h1, h2, h5, h6, h8, h13, h17, h18)
    case KV.f4{e, _}: %Equal.sym(Nat, k, 11n, e) : G(_); h11
    case KV.f0{_, ef}: K.ff(G(k), (%ef : Bo.True(Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(_, 4n))); f))
    case KV.f1{_, ef}: K.ff(G(k), (%ef : Bo.True(Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(_, 4n))); f))
    case KV.f2{_, ef}: K.ff(G(k), (%ef : Bo.True(Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(_, 4n))); f))
    case KV.f5{_, ef}: K.ff(G(k), (%ef : Bo.True(Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(_, 4n))); f))
    case KV.f6{_, ef}: K.ff(G(k), (%ef : Bo.True(Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(_, 4n))); f))
    case KV.f7{_, ef}: K.ff(G(k), (%ef : Bo.True(Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(_, 4n))); f))

def on_form34(+k: Nat, -G: Nat -> Type, f: Bo.True(Bool.or(Nat.is_eq(Mg.Form(k), 3n), Nat.is_eq(Mg.Form(k), 4n))), h1: G(1n), h2: G(2n), h5: G(5n), h6: G(6n), h8: G(8n), h11: G(11n), h13: G(13n), h17: G(Nu.n17()), h18: G(Nu.n18())) -> G(k):
  on_form34_v(k, G, k_view(k), f, h1, h2, h5, h6, h8, h11, h13, h17, h18)

def on_form3_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: {Mg.Form(k) == 3n : Nat}, h1: G(1n), h2: G(2n), h5: G(5n), h6: G(6n), h8: G(8n), h13: G(13n), h17: G(Nu.n17()), h18: G(Nu.n18())) -> G(k):
  match v:
    case KV.f3{w, _}: elim_k3(k, G, w, h1, h2, h5, h6, h8, h13, h17, h18)
    case KV.f0{_, ef}: form_ne(G(k), 0n, 3n, (%ef : {_ == 3n : Nat}; f), {==})
    case KV.f1{_, ef}: form_ne(G(k), 1n, 3n, (%ef : {_ == 3n : Nat}; f), {==})
    case KV.f2{_, ef}: form_ne(G(k), 2n, 3n, (%ef : {_ == 3n : Nat}; f), {==})
    case KV.f4{_, ef}: form_ne(G(k), 4n, 3n, (%ef : {_ == 3n : Nat}; f), {==})
    case KV.f5{_, ef}: form_ne(G(k), 5n, 3n, (%ef : {_ == 3n : Nat}; f), {==})
    case KV.f6{_, ef}: form_ne(G(k), 6n, 3n, (%ef : {_ == 3n : Nat}; f), {==})
    case KV.f7{_, ef}: form_ne(G(k), 7n, 3n, (%ef : {_ == 3n : Nat}; f), {==})

def on_form3(+k: Nat, -G: Nat -> Type, f: {Mg.Form(k) == 3n : Nat}, h1: G(1n), h2: G(2n), h5: G(5n), h6: G(6n), h8: G(8n), h13: G(13n), h17: G(Nu.n17()), h18: G(Nu.n18())) -> G(k):
  on_form3_v(k, G, k_view(k), f, h1, h2, h5, h6, h8, h13, h17, h18)

def on_form5_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: Bo.True(Nat.is_eq(Mg.Form(k), 5n)), h7: G(7n), h21: G(Nu.n21())) -> G(k):
  match v:
    case KV.f5{w, _}: elim_k5(k, G, w, h7, h21)
    case KV.f0{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 5n)); f))
    case KV.f1{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 5n)); f))
    case KV.f2{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 5n)); f))
    case KV.f3{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 5n)); f))
    case KV.f4{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 5n)); f))
    case KV.f6{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 5n)); f))
    case KV.f7{_, ef}: K.ff(G(k), (%ef : Bo.True(Nat.is_eq(_, 5n)); f))

def on_form5(+k: Nat, -G: Nat -> Type, f: Bo.True(Nat.is_eq(Mg.Form(k), 5n)), h7: G(7n), h21: G(Nu.n21())) -> G(k):
  on_form5_v(k, G, k_view(k), f, h7, h21)

def on_form5_eq(+k: Nat, -G: Nat -> Type, f: {Mg.Form(k) == 5n : Nat}, h7: G(7n), h21: G(Nu.n21())) -> G(k):
  on_form5(k, G, form_eq_bool(Mg.Form(k), 5n, f), h7, h21)

def on_form2_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: {Mg.Form(k) == 2n : Nat}, h4: G(4n), h14: G(14n)) -> G(k):
  match v:
    case KV.f2{w, _}: elim_k2(k, G, w, h4, h14)
    case KV.f0{_, ef}: form_ne(G(k), 0n, 2n, (%ef : {_ == 2n : Nat}; f), {==})
    case KV.f1{_, ef}: form_ne(G(k), 1n, 2n, (%ef : {_ == 2n : Nat}; f), {==})
    case KV.f3{_, ef}: form_ne(G(k), 3n, 2n, (%ef : {_ == 2n : Nat}; f), {==})
    case KV.f4{_, ef}: form_ne(G(k), 4n, 2n, (%ef : {_ == 2n : Nat}; f), {==})
    case KV.f5{_, ef}: form_ne(G(k), 5n, 2n, (%ef : {_ == 2n : Nat}; f), {==})
    case KV.f6{_, ef}: form_ne(G(k), 6n, 2n, (%ef : {_ == 2n : Nat}; f), {==})
    case KV.f7{_, ef}: form_ne(G(k), 7n, 2n, (%ef : {_ == 2n : Nat}; f), {==})

def on_form2_eq(+k: Nat, -G: Nat -> Type, f: {Mg.Form(k) == 2n : Nat}, h4: G(4n), h14: G(14n)) -> G(k):
  on_form2_v(k, G, k_view(k), f, h4, h14)

def on_form4_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: {Mg.Form(k) == 4n : Nat}, h11: G(11n)) -> G(k):
  match v:
    case KV.f4{e, _}: %Equal.sym(Nat, k, 11n, e) : G(_); h11
    case KV.f0{_, ef}: form_ne(G(k), 0n, 4n, (%ef : {_ == 4n : Nat}; f), {==})
    case KV.f1{_, ef}: form_ne(G(k), 1n, 4n, (%ef : {_ == 4n : Nat}; f), {==})
    case KV.f2{_, ef}: form_ne(G(k), 2n, 4n, (%ef : {_ == 4n : Nat}; f), {==})
    case KV.f3{_, ef}: form_ne(G(k), 3n, 4n, (%ef : {_ == 4n : Nat}; f), {==})
    case KV.f5{_, ef}: form_ne(G(k), 5n, 4n, (%ef : {_ == 4n : Nat}; f), {==})
    case KV.f6{_, ef}: form_ne(G(k), 6n, 4n, (%ef : {_ == 4n : Nat}; f), {==})
    case KV.f7{_, ef}: form_ne(G(k), 7n, 4n, (%ef : {_ == 4n : Nat}; f), {==})

def on_form4_eq(+k: Nat, -G: Nat -> Type, f: {Mg.Form(k) == 4n : Nat}, h11: G(11n)) -> G(k):
  on_form4_v(k, G, k_view(k), f, h11)

def on_form6_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: {Mg.Form(k) == 6n : Nat}, h20: G(Nu.n20())) -> G(k):
  match v:
    case KV.f6{e, _}: %Equal.sym(Nat, k, Nu.n20(), e) : G(_); h20
    case KV.f0{_, ef}: form_ne(G(k), 0n, 6n, (%ef : {_ == 6n : Nat}; f), {==})
    case KV.f1{_, ef}: form_ne(G(k), 1n, 6n, (%ef : {_ == 6n : Nat}; f), {==})
    case KV.f2{_, ef}: form_ne(G(k), 2n, 6n, (%ef : {_ == 6n : Nat}; f), {==})
    case KV.f3{_, ef}: form_ne(G(k), 3n, 6n, (%ef : {_ == 6n : Nat}; f), {==})
    case KV.f4{_, ef}: form_ne(G(k), 4n, 6n, (%ef : {_ == 6n : Nat}; f), {==})
    case KV.f5{_, ef}: form_ne(G(k), 5n, 6n, (%ef : {_ == 6n : Nat}; f), {==})
    case KV.f7{_, ef}: form_ne(G(k), 7n, 6n, (%ef : {_ == 6n : Nat}; f), {==})

def on_form6_eq(+k: Nat, -G: Nat -> Type, f: {Mg.Form(k) == 6n : Nat}, h20: G(Nu.n20())) -> G(k):
  on_form6_v(k, G, k_view(k), f, h20)

# Name-table transport on Leaf / Leaf.ok (only k=3 and k=15 depend on N)
def leaf_has(-N: Mg.Names, +t: U32, +ok: Bo.True(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)))))) -> Bo.True(Mg.Names.has(N, S.Ref.at(t))):
  K.and.r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok))

def leaf_ok_step(-N: Mg.Names, -N2: Mg.Names, +t: U32, +ok: Bo.True(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))))), hhas: Bo.True(Mg.Names.has(N, S.Ref.at(t))) -> Bo.True(Mg.Names.has(N2, S.Ref.at(t)))) -> Bo.True(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N2, S.Ref.at(t))))):
  +p = Bool.not(Mg.Ref.is_new(t))
  -q = Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)))
  +r = K.and.r(p, q, ok)
  K.and.i(p, Bool.and(S.Ref.is_closed(t), Mg.Names.has(N2, S.Ref.at(t))), K.and.l(p, q, ok), K.and.i(S.Ref.is_closed(t), Mg.Names.has(N2, S.Ref.at(t)), K.and.l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), r), hhas(K.and.r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), r))))

def leaf_ok_v(-k: Nat, -N: Mg.Names, -N2: Mg.Names, +t: U32, v: KView<k>, +ok: Bo.True(Mg.Leaf.ok(N, k, t)), hhas: Bo.True(Mg.Names.has(N, S.Ref.at(t))) -> Bo.True(Mg.Names.has(N2, S.Ref.at(t)))) -> Bo.True(Mg.Leaf.ok(N2, k, t)):
  match v:
    case KV.f0{w, _}:
      match w:
        case K0.k3{+e}: %Equal.sym(Nat, k, 3n, e) : Bo.True(Mg.Leaf.ok(N2, _, t)); leaf_ok_step(N, N2, t, (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok), hhas)
        case K0.k12{+e}: %Equal.sym(Nat, k, 12n, e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)
        case K0.k15{+e}: %Equal.sym(Nat, k, 15n, e) : Bo.True(Mg.Leaf.ok(N2, _, t)); leaf_ok_step(N, N2, t, (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok), hhas)
        case K0.k16{+e}: %Equal.sym(Nat, k, Nu.n16(), e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)
        case K0.k22{+e}: %Equal.sym(Nat, k, Nu.n22(), e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)
        case K0.k23{+e}: %Equal.sym(Nat, k, Nu.n23(), e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)
    case KV.f1{w, _}: elim_k1(k, k => Bo.True(Mg.Leaf.ok(N, k, t)) -> Bo.True(Mg.Leaf.ok(N2, k, t)), w, ok => ok, ok => ok, ok => ok)(ok)
    case KV.f2{w, _}: elim_k2(k, k => Bo.True(Mg.Leaf.ok(N, k, t)) -> Bo.True(Mg.Leaf.ok(N2, k, t)), w, ok => ok, ok => ok)(ok)
    case KV.f3{w, _}: elim_k3(k, k => Bo.True(Mg.Leaf.ok(N, k, t)) -> Bo.True(Mg.Leaf.ok(N2, k, t)), w, ok => ok, ok => ok, ok => ok, ok => ok, ok => ok, ok => ok, ok => ok, ok => ok)(ok)
    case KV.f4{+e, _}: %Equal.sym(Nat, k, 11n, e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)
    case KV.f5{w, _}: elim_k5(k, k => Bo.True(Mg.Leaf.ok(N, k, t)) -> Bo.True(Mg.Leaf.ok(N2, k, t)), w, ok => ok, ok => ok)(ok)
    case KV.f6{+e, _}: %Equal.sym(Nat, k, Nu.n20(), e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)
    case KV.f7{w, _}:
      match w:
        case K7.k0{+e}: %Equal.sym(Nat, k, 0n, e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)
        case K7.k24{j, +e}: %Equal.sym(Nat, k, 24n+j, e) : Bo.True(Mg.Leaf.ok(N2, _, t)); (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)

def leaf_ok_map(+k: Nat, -N: Mg.Names, -N2: Mg.Names, +t: U32, +ok: Bo.True(Mg.Leaf.ok(N, k, t)), hhas: Bo.True(Mg.Names.has(N, S.Ref.at(t))) -> Bo.True(Mg.Names.has(N2, S.Ref.at(t)))) -> Bo.True(Mg.Leaf.ok(N2, k, t)):
  leaf_ok_v(k, N, N2, t, k_view(k), ok, hhas)

def leaf_eq_v(-k: Nat, -N: Mg.Names, -N2: Mg.Names, +t: U32, v: KView<k>, +ok: Bo.True(Mg.Leaf.ok(N, k, t)), hget: Bo.True(Mg.Names.has(N, S.Ref.at(t))) -> {Mg.Names.get(N2, S.Ref.at(t)) == Mg.Names.get(N, S.Ref.at(t)) : Mg.Name}) -> {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(N2, k, S.Ref.at(t)) : Bk.Term}:
  match v:
    case KV.f0{w, _}:
      match w:
        case K0.k3{+e}: %Equal.sym(Nat, k, 3n, e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Ref{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(N2, S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(N2, S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), hget(leaf_has(N, t, (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)))))
        case K0.k12{e}: %Equal.sym(Nat, k, 12n, e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}
        case K0.k15{+e}: %Equal.sym(Nat, k, 15n, e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Lab{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(N2, S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(N2, S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), hget(leaf_has(N, t, (%e : Bo.True(Mg.Leaf.ok(N, _, t)); ok)))))
        case K0.k16{e}: %Equal.sym(Nat, k, Nu.n16(), e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}
        case K0.k22{e}: %Equal.sym(Nat, k, Nu.n22(), e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}
        case K0.k23{e}: %Equal.sym(Nat, k, Nu.n23(), e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}
    case KV.f1{w, _}: elim_k1(k, k => {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(N2, k, S.Ref.at(t)) : Bk.Term}, w, {==}, {==}, {==})
    case KV.f2{w, _}: elim_k2(k, k => {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(N2, k, S.Ref.at(t)) : Bk.Term}, w, {==}, {==})
    case KV.f3{w, _}: elim_k3(k, k => {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(N2, k, S.Ref.at(t)) : Bk.Term}, w, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case KV.f4{e, _}: %Equal.sym(Nat, k, 11n, e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}
    case KV.f5{w, _}: elim_k5(k, k => {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(N2, k, S.Ref.at(t)) : Bk.Term}, w, {==}, {==})
    case KV.f6{e, _}: %Equal.sym(Nat, k, Nu.n20(), e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}
    case KV.f7{w, _}:
      match w:
        case K7.k0{e}: %Equal.sym(Nat, k, 0n, e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}
        case K7.k24{j, e}: %Equal.sym(Nat, k, 24n+j, e) : {Mg.Leaf(N, _, S.Ref.at(t)) == Mg.Leaf(N2, _, S.Ref.at(t)) : Bk.Term}; {==}

def leaf_eq_map(+k: Nat, -N: Mg.Names, -N2: Mg.Names, +t: U32, +ok: Bo.True(Mg.Leaf.ok(N, k, t)), hget: Bo.True(Mg.Names.has(N, S.Ref.at(t))) -> {Mg.Names.get(N2, S.Ref.at(t)) == Mg.Names.get(N, S.Ref.at(t)) : Mg.Name}) -> {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(N2, k, S.Ref.at(t)) : Bk.Term}:
  leaf_eq_v(k, N, N2, t, k_view(k), ok, hget)

# KW.Shape.old(k) eliminators (for subst_join / subst_map / subst_peek)
def shape_of_form0(-k: Nat, w: K0<k>) -> {KW.Shape.old(k) == 0n : Nat}:
  elim_k0(k, k => {KW.Shape.old(k) == 0n : Nat}, w, {==}, {==}, {==}, {==}, {==}, {==})

def shape_of_form7(-k: Nat, w: K7<k>) -> {KW.Shape.old(k) == 0n : Nat}:
  match w:
    case K7.k0{e}: %Equal.sym(Nat, k, 0n, e) : {KW.Shape.old(_) == 0n : Nat}; {==}
    case K7.k24{j, e}: %Equal.sym(Nat, k, 24n+j, e) : {KW.Shape.old(_) == 0n : Nat}; {==}

def on_shape2_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: {KW.Shape.old(k) == 2n : Nat}, h1: G(1n), h2: G(2n), h5: G(5n), h8: G(8n), h13: G(13n)) -> G(k):
  match v:
    case KV.f3{w, _}: elim_k3(k, k => {KW.Shape.old(k) == 2n : Nat} -> G(k), w, _ => h1, _ => h2, _ => h5, f => form_ne(G(6n), 3n, 2n, f, {==}), _ => h8, _ => h13, f => form_ne(G(Nu.n17()), 3n, 2n, f, {==}), f => form_ne(G(Nu.n18()), 3n, 2n, f, {==}))(f)
    case KV.f0{w, _}: form_ne(G(k), 0n, 2n, (%shape_of_form0(k, w) : {_ == 2n : Nat}; f), {==})
    case KV.f1{w, _}: elim_k1(k, k => {KW.Shape.old(k) == 2n : Nat} -> G(k), w, f => form_ne(G(9n), 4n, 2n, f, {==}), f => form_ne(G(10n), 5n, 2n, f, {==}), f => form_ne(G(Nu.n19()), 5n, 2n, f, {==}))(f)
    case KV.f2{w, _}: elim_k2(k, k => {KW.Shape.old(k) == 2n : Nat} -> G(k), w, f => form_ne(G(4n), 0n, 2n, f, {==}), f => form_ne(G(14n), 6n, 2n, f, {==}))(f)
    case KV.f4{e, _}: form_ne(G(k), 7n, 2n, (%e : {KW.Shape.old(_) == 2n : Nat}; f), {==})
    case KV.f5{w, _}: elim_k5(k, k => {KW.Shape.old(k) == 2n : Nat} -> G(k), w, f => form_ne(G(7n), 9n, 2n, f, {==}), f => form_ne(G(Nu.n21()), 8n, 2n, f, {==}))(f)
    case KV.f6{e, _}: form_ne(G(k), 0n, 2n, (%e : {KW.Shape.old(_) == 2n : Nat}; f), {==})
    case KV.f7{w, _}: form_ne(G(k), 0n, 2n, (%shape_of_form7(k, w) : {_ == 2n : Nat}; f), {==})

def on_shape2(+k: Nat, -G: Nat -> Type, f: {KW.Shape.old(k) == 2n : Nat}, h1: G(1n), h2: G(2n), h5: G(5n), h8: G(8n), h13: G(13n)) -> G(k):
  on_shape2_v(k, G, k_view(k), f, h1, h2, h5, h8, h13)

def on_shape3_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: {KW.Shape.old(k) == 3n : Nat}, h6: G(6n), h17: G(Nu.n17()), h18: G(Nu.n18())) -> G(k):
  match v:
    case KV.f3{w, _}: elim_k3(k, k => {KW.Shape.old(k) == 3n : Nat} -> G(k), w, f => form_ne(G(1n), 2n, 3n, f, {==}), f => form_ne(G(2n), 2n, 3n, f, {==}), f => form_ne(G(5n), 2n, 3n, f, {==}), _ => h6, f => form_ne(G(8n), 2n, 3n, f, {==}), f => form_ne(G(13n), 2n, 3n, f, {==}), _ => h17, _ => h18)(f)
    case KV.f0{w, _}: form_ne(G(k), 0n, 3n, (%shape_of_form0(k, w) : {_ == 3n : Nat}; f), {==})
    case KV.f1{w, _}: elim_k1(k, k => {KW.Shape.old(k) == 3n : Nat} -> G(k), w, f => form_ne(G(9n), 4n, 3n, f, {==}), f => form_ne(G(10n), 5n, 3n, f, {==}), f => form_ne(G(Nu.n19()), 5n, 3n, f, {==}))(f)
    case KV.f2{w, _}: elim_k2(k, k => {KW.Shape.old(k) == 3n : Nat} -> G(k), w, f => form_ne(G(4n), 0n, 3n, f, {==}), f => form_ne(G(14n), 6n, 3n, f, {==}))(f)
    case KV.f4{e, _}: form_ne(G(k), 7n, 3n, (%e : {KW.Shape.old(_) == 3n : Nat}; f), {==})
    case KV.f5{w, _}: elim_k5(k, k => {KW.Shape.old(k) == 3n : Nat} -> G(k), w, f => form_ne(G(7n), 9n, 3n, f, {==}), f => form_ne(G(Nu.n21()), 8n, 3n, f, {==}))(f)
    case KV.f6{e, _}: form_ne(G(k), 0n, 3n, (%e : {KW.Shape.old(_) == 3n : Nat}; f), {==})
    case KV.f7{w, _}: form_ne(G(k), 0n, 3n, (%shape_of_form7(k, w) : {_ == 3n : Nat}; f), {==})

def on_shape3(+k: Nat, -G: Nat -> Type, f: {KW.Shape.old(k) == 3n : Nat}, h6: G(6n), h17: G(Nu.n17()), h18: G(Nu.n18())) -> G(k):
  on_shape3_v(k, G, k_view(k), f, h6, h17, h18)

def on_shape5_v(-k: Nat, -G: Nat -> Type, v: KView<k>, f: {KW.Shape.old(k) == 5n : Nat}, h10: G(10n), h19: G(Nu.n19())) -> G(k):
  match v:
    case KV.f1{w, _}: elim_k1(k, k => {KW.Shape.old(k) == 5n : Nat} -> G(k), w, f => form_ne(G(9n), 4n, 5n, f, {==}), _ => h10, _ => h19)(f)
    case KV.f0{w, _}: form_ne(G(k), 0n, 5n, (%shape_of_form0(k, w) : {_ == 5n : Nat}; f), {==})
    case KV.f2{w, _}: elim_k2(k, k => {KW.Shape.old(k) == 5n : Nat} -> G(k), w, f => form_ne(G(4n), 0n, 5n, f, {==}), f => form_ne(G(14n), 6n, 5n, f, {==}))(f)
    case KV.f3{w, _}: elim_k3(k, k => {KW.Shape.old(k) == 5n : Nat} -> G(k), w, f => form_ne(G(1n), 2n, 5n, f, {==}), f => form_ne(G(2n), 2n, 5n, f, {==}), f => form_ne(G(5n), 2n, 5n, f, {==}), f => form_ne(G(6n), 3n, 5n, f, {==}), f => form_ne(G(8n), 2n, 5n, f, {==}), f => form_ne(G(13n), 2n, 5n, f, {==}), f => form_ne(G(Nu.n17()), 3n, 5n, f, {==}), f => form_ne(G(Nu.n18()), 3n, 5n, f, {==}))(f)
    case KV.f4{e, _}: form_ne(G(k), 7n, 5n, (%e : {KW.Shape.old(_) == 5n : Nat}; f), {==})
    case KV.f5{w, _}: elim_k5(k, k => {KW.Shape.old(k) == 5n : Nat} -> G(k), w, f => form_ne(G(7n), 9n, 5n, f, {==}), f => form_ne(G(Nu.n21()), 8n, 5n, f, {==}))(f)
    case KV.f6{e, _}: form_ne(G(k), 0n, 5n, (%e : {KW.Shape.old(_) == 5n : Nat}; f), {==})
    case KV.f7{w, _}: form_ne(G(k), 0n, 5n, (%shape_of_form7(k, w) : {_ == 5n : Nat}; f), {==})

def on_shape5(+k: Nat, -G: Nat -> Type, f: {KW.Shape.old(k) == 5n : Nat}, h10: G(10n), h19: G(Nu.n19())) -> G(k):
  on_shape5_v(k, G, k_view(k), f, h10, h19)

def on_rowy_v(-k: Nat, -G: Nat -> Type, v: KView<k>, rk: Bo.True(Bool.not(Nat.is_eq(KW.Shape.old(k), 0n))), h1: G(1n), h2: G(2n), h5: G(5n), h6: G(6n), h7: G(7n), h8: G(8n), h9: G(9n), h10: G(10n), h11: G(11n), h13: G(13n), h14: G(14n), h17: G(Nu.n17()), h18: G(Nu.n18()), h19: G(Nu.n19()), h21: G(Nu.n21())) -> G(k):
  match v:
    case KV.f0{w, _}: K.ff(G(k), (%shape_of_form0(k, w) : Bo.True(Bool.not(Nat.is_eq(_, 0n))); rk))
    case KV.f1{w, _}: elim_k1(k, G, w, h9, h10, h19)
    case KV.f2{w, _}: elim_k2(k, k => Bo.True(Bool.not(Nat.is_eq(KW.Shape.old(k), 0n))) -> G(k), w, rk => K.ff(G(4n), rk), _ => h14)(rk)
    case KV.f3{w, _}: elim_k3(k, G, w, h1, h2, h5, h6, h8, h13, h17, h18)
    case KV.f4{e, _}: %Equal.sym(Nat, k, 11n, e) : G(_); h11
    case KV.f5{w, _}: elim_k5(k, G, w, h7, h21)
    case KV.f6{e, _}: K.ff(G(k), (%e : Bo.True(Bool.not(Nat.is_eq(KW.Shape.old(_), 0n))); rk))
    case KV.f7{w, _}: K.ff(G(k), (%shape_of_form7(k, w) : Bo.True(Bool.not(Nat.is_eq(_, 0n))); rk))

def on_rowy(+k: Nat, -G: Nat -> Type, rk: Bo.True(Bool.not(Nat.is_eq(KW.Shape.old(k), 0n))), h1: G(1n), h2: G(2n), h5: G(5n), h6: G(6n), h7: G(7n), h8: G(8n), h9: G(9n), h10: G(10n), h11: G(11n), h13: G(13n), h14: G(14n), h17: G(Nu.n17()), h18: G(Nu.n18()), h19: G(Nu.n19()), h21: G(Nu.n21())) -> G(k):
  on_rowy_v(k, G, k_view(k), rk, h1, h2, h5, h6, h7, h8, h9, h10, h11, h13, h14, h17, h18, h19, h21)

def on_call_v(-k: Nat, -G: Nat -> Type, v: KView<k>, h: Bo.True(U32.is_lt(U32.sub(U.U(k), 1), 2)), h7: {Mg.Form(k) == 7n : Nat} -> G(k), h1: G(1n), h2: G(2n)) -> G(k):
  match v:
    case KV.f3{w, _}: elim_k3(k, k => Bo.True(U32.is_lt(U32.sub(U.U(k), 1), 2)) -> G(k), w, _ => h1, _ => h2, h => K.ff(G(5n), h), h => K.ff(G(6n), h), h => K.ff(G(8n), h), h => K.ff(G(13n), h), h => K.ff(G(Nu.n17()), h), h => K.ff(G(Nu.n18()), h))(h)
    case KV.f0{w, _}: elim_k0(k, k => Bo.True(U32.is_lt(U32.sub(U.U(k), 1), 2)) -> G(k), w, h => K.ff(G(3n), h), h => K.ff(G(12n), h), h => K.ff(G(15n), h), h => K.ff(G(Nu.n16()), h), h => K.ff(G(Nu.n22()), h), h => K.ff(G(Nu.n23()), h))(h)
    case KV.f1{w, _}: elim_k1(k, k => Bo.True(U32.is_lt(U32.sub(U.U(k), 1), 2)) -> G(k), w, h => K.ff(G(9n), h), h => K.ff(G(10n), h), h => K.ff(G(Nu.n19()), h))(h)
    case KV.f2{w, _}: elim_k2(k, k => Bo.True(U32.is_lt(U32.sub(U.U(k), 1), 2)) -> G(k), w, h => K.ff(G(4n), h), h => K.ff(G(14n), h))(h)
    case KV.f4{e, _}: K.ff(G(k), (%e : Bo.True(U32.is_lt(U32.sub(U.U(_), 1), 2)); h))
    case KV.f5{w, _}: elim_k5(k, k => Bo.True(U32.is_lt(U32.sub(U.U(k), 1), 2)) -> G(k), w, h => K.ff(G(7n), h), h => K.ff(G(Nu.n21()), h))(h)
    case KV.f6{e, _}: K.ff(G(k), (%e : Bo.True(U32.is_lt(U32.sub(U.U(_), 1), 2)); h))
    case KV.f7{_, ef}: h7(ef)

def on_call(+k: Nat, -G: Nat -> Type, h: Bo.True(U32.is_lt(U32.sub(U.U(k), 1), 2)), h7: {Mg.Form(k) == 7n : Nat} -> G(k), h1: G(1n), h2: G(2n)) -> G(k):
  on_call_v(k, G, k_view(k), h, h7, h1, h2)

# Generic Mg.Viewed eliminators (eliminates 24-arm match k v tables)
# ------------------------------------------------------------------

def NotPiece(X: Bk.Term) -> Bool:
  match X:
    case Bk.Term.Var{_}: False{}
    case Bk.Term.Lab{_}: False{}
    case _: True{}

def NotTup(X: Bk.Term) -> Bool:
  match X:
    case Bk.Term.Tup{_, _, _}: False{}
    case _: True{}

def sucs_not_piece(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, h: Bo.False(Nat.is_eq(n, 0n))) -> Bo.True(NotPiece(Mg.Sucs(n, s, u, X))):
  match n:
    case 0n: K.ft(Bo.True(NotPiece(X)), h)
    case 1n+_: {==}

def u_to(a: U32) -> {U.U(U32.to_nat(a)) == a : U32}:
  match a:
    case U32{+w}: Equal.trans(U32, U.U(N.to(Nu.n32(), w)), U32{N.from(Nu.n32(), N.to(Nu.n32(), w))}, U32{w}, N.u32.from(N.to(Nu.n32(), w)), Equal.cong(Word(Nu.n32()), U32, x => U32{x}, N.from(Nu.n32(), N.to(Nu.n32(), w)), w, Q.inc.to(Nu.n32(), w)))

def u32_nz_go(n: Nat, +a: U32, +e: {U32.to_nat(a) == n : Nat}, h: Bo.False(U32.is_zero(a))) -> Bo.False(Nat.is_eq(n, 0n)):
  match n:
    case 0n:
      +ea: {0 == a : U32} = (%e : {U.U(_) == a : U32}; u_to(a))
      K.ft(Bo.False(True{}), (%Equal.sym(U32, 0, a, ea) : Bo.False(U32.is_zero(_)); h))
    case 1n+_: {==}

def u32_nz_nat(+a: U32, h: Bo.False(U32.is_zero(a))) -> Bo.False(Nat.is_eq(U32.to_nat(a), 0n)):
  u32_nz_go(U32.to_nat(a), a, {==}, h)

def np_f0(-k: Nat, -N: Mg.Names, -x: U32, -X: Bk.Term, w0: K0<k>, h: Bo.False(Bool.or(Nat.is_eq(k, Nu.n23()), Bool.or(Nat.is_eq(k, 15n), Nat.is_eq(k, 4n)))), v: Mg.View0<N, x, k, X>) -> Bo.True(NotPiece(X)):
  match v:
    case Mg.View0{_, eq, _}: %Equal.sym(Bk.Term, X, Mg.Leaf(N, k, S.Ref.at(x)), eq) : Bo.True(NotPiece(_)); elim_k0(k, k0 => Bo.False(Bool.or(Nat.is_eq(k0, Nu.n23()), Bool.or(Nat.is_eq(k0, 15n), Nat.is_eq(k0, 4n)))) -> Bo.True(NotPiece(Mg.Leaf(N, k0, S.Ref.at(x)))), w0, _ => {==}, _ => {==}, h0 => K.ft(Bo.True(NotPiece(Mg.Leaf(N, 15n, S.Ref.at(x)))), h0), _ => {==}, _ => {==}, h0 => K.ft(Bo.True(NotPiece(Mg.Leaf(N, Nu.n23(), S.Ref.at(x)))), h0))(h)

def np_f1(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, w0: K1<k>, v: Mg.View1<N, w, x, k, X>) -> Bo.True(NotPiece(X)):
  match v:
    case Mg.View1{m, a, _, _, Y, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made1(N, k, m, a, Y), eq) : Bo.True(NotPiece(_)); elim_k1(k, k0 => Bo.True(NotPiece(Mg.Made1(N, k0, m, a, Y))), w0, {==}, {==}, {==})

def np_f2(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, w0: K2<k>, h: Bo.False(Bool.or(Nat.is_eq(k, Nu.n23()), Bool.or(Nat.is_eq(k, 15n), Nat.is_eq(k, 4n)))), v: Mg.View1b<N, w, x, k, X>) -> Bo.True(NotPiece(X)):
  match v:
    case Mg.View1b{m, +a, _, _, Y, _, _, ok, eq}: %Equal.sym(Bk.Term, X, Mg.Made1(N, k, m, a, Y), eq) : Bo.True(NotPiece(_)); elim_k2(k, k0 => Bo.False(Bool.or(Nat.is_eq(k0, Nu.n23()), Bool.or(Nat.is_eq(k0, 15n), Nat.is_eq(k0, 4n)))) -> Bo.True(Mg.Row.b.ok(k0, a, Y)) -> Bo.True(NotPiece(Mg.Made1(N, k0, m, a, Y))), w0, h0 => _ => K.ft(Bo.True(NotPiece(Y)), h0), _ => ok0 => sucs_not_piece(U32.to_nat(a), Mg.Names.get(N, 5), Mg.Names.get(N, 4), Y, u32_nz_nat(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok0)))))(h, ok)

def np_f3(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, w0: K3<k>, v: Mg.View2<N, w, x, k, X>) -> Bo.True(NotPiece(X)):
  match v:
    case Mg.View2{m, a, _, _, Y, Z, _, _, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made2(N, k, m, a, Y, Z), eq) : Bo.True(NotPiece(_)); elim_k3(k, k0 => Bo.True(NotPiece(Mg.Made2(N, k0, m, a, Y, Z))), w0, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def np_f4(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, e: {k == 11n : Nat}, v: Mg.View2b<N, w, x, k, X>) -> Bo.True(NotPiece(X)):
  match v:
    case Mg.View2b{m, a, _, _, Y, Z, _, _, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made2(N, k, m, a, Y, Z), eq) : Bo.True(NotPiece(_)); %Equal.sym(Nat, k, 11n, e) : Bo.True(NotPiece(Mg.Made2(N, _, m, a, Y, Z))); {==}

def np_f5(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, w0: K5<k>, v: Mg.View3<N, w, x, k, X>) -> Bo.True(NotPiece(X)):
  match v:
    case Mg.View3{_, _, _, _, Y, Z, V, _, _, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made3(k, Y, Z, V), eq) : Bo.True(NotPiece(_)); elim_k5(k, k0 => Bo.True(NotPiece(Mg.Made3(k0, Y, Z, V))), w0, {==}, {==})

def np_f6(-N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, v: Mg.ViewL<N, w, x, X>) -> Bo.True(NotPiece(X)):
  match v:
    case Mg.ViewL{ks, _, _, eq}: %Equal.sym(Bk.Term, X, Bk.Term.Enu{ks}, eq) : Bo.True(NotPiece(_)); {==}

def not_piece_v(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, v0: KView<k>, h: Bo.False(Bool.or(Nat.is_eq(k, Nu.n23()), Bool.or(Nat.is_eq(k, 15n), Nat.is_eq(k, 4n)))), v: Mg.Viewed(N, w, x, Mg.Form(k), k, X)) -> Bo.True(NotPiece(X)):
  match v0:
    case KV.f0{w0, ef}: np_f0(k, N, x, X, w0, h, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f1{w0, ef}: np_f1(k, N, w, x, X, w0, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f2{w0, ef}: np_f2(k, N, w, x, X, w0, h, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f3{w0, ef}: np_f3(k, N, w, x, X, w0, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f4{e, ef}: np_f4(k, N, w, x, X, e, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f5{w0, ef}: np_f5(k, N, w, x, X, w0, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f6{_, ef}: np_f6(N, w, x, X, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f7{_, ef}: Empty.absurd(Bo.True(NotPiece(X)), (%ef : Mg.Viewed(N, w, x, _, k, X); v))

def not_piece_viewed(+k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, h: Bo.False(Bool.or(Nat.is_eq(k, Nu.n23()), Bool.or(Nat.is_eq(k, 15n), Nat.is_eq(k, 4n)))), v: Mg.Viewed(N, w, x, Mg.Form(k), k, X)) -> Bo.True(NotPiece(X)):
  not_piece_v(k, N, w, x, X, k_view(k), h, v)

def nt_f0(-k: Nat, -N: Mg.Names, -x: U32, -X: Bk.Term, w0: K0<k>, v: Mg.View0<N, x, k, X>) -> Bo.True(NotTup(X)):
  match v:
    case Mg.View0{_, eq, _}: %Equal.sym(Bk.Term, X, Mg.Leaf(N, k, S.Ref.at(x)), eq) : Bo.True(NotTup(_)); elim_k0(k, k0 => Bo.True(NotTup(Mg.Leaf(N, k0, S.Ref.at(x)))), w0, {==}, {==}, {==}, {==}, {==}, {==})

def nt_f1(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, w0: K1<k>, v: Mg.View1<N, w, x, k, X>) -> Bo.True(NotTup(X)):
  match v:
    case Mg.View1{m, a, _, _, Y, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made1(N, k, m, a, Y), eq) : Bo.True(NotTup(_)); elim_k1(k, k0 => Bo.True(NotTup(Mg.Made1(N, k0, m, a, Y))), w0, {==}, {==}, {==})

def nt_f3(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, w0: K3<k>, h: Bo.False(Bool.or(Bool.or(Nat.is_eq(k, 13n), Nat.is_eq(k, 14n)), Nat.is_eq(k, 4n))), v: Mg.View2<N, w, x, k, X>) -> Bo.True(NotTup(X)):
  match v:
    case Mg.View2{m, a, _, _, Y, Z, _, _, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made2(N, k, m, a, Y, Z), eq) : Bo.True(NotTup(_)); elim_k3(k, k0 => Bo.False(Bool.or(Bool.or(Nat.is_eq(k0, 13n), Nat.is_eq(k0, 14n)), Nat.is_eq(k0, 4n))) -> Bo.True(NotTup(Mg.Made2(N, k0, m, a, Y, Z))), w0, _ => {==}, _ => {==}, _ => {==}, _ => {==}, _ => {==}, h0 => K.ft(Bo.True(NotTup(Mg.Made2(N, 13n, m, a, Y, Z))), h0), _ => {==}, _ => {==})(h)

def nt_f4(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, e: {k == 11n : Nat}, v: Mg.View2b<N, w, x, k, X>) -> Bo.True(NotTup(X)):
  match v:
    case Mg.View2b{m, a, _, _, Y, Z, _, _, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made2(N, k, m, a, Y, Z), eq) : Bo.True(NotTup(_)); %Equal.sym(Nat, k, 11n, e) : Bo.True(NotTup(Mg.Made2(N, _, m, a, Y, Z))); {==}

def nt_f5(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, w0: K5<k>, v: Mg.View3<N, w, x, k, X>) -> Bo.True(NotTup(X)):
  match v:
    case Mg.View3{_, _, _, _, Y, Z, V, _, _, _, _, eq}: %Equal.sym(Bk.Term, X, Mg.Made3(k, Y, Z, V), eq) : Bo.True(NotTup(_)); elim_k5(k, k0 => Bo.True(NotTup(Mg.Made3(k0, Y, Z, V))), w0, {==}, {==})

def nt_f6(-N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, v: Mg.ViewL<N, w, x, X>) -> Bo.True(NotTup(X)):
  match v:
    case Mg.ViewL{ks, _, _, eq}: %Equal.sym(Bk.Term, X, Bk.Term.Enu{ks}, eq) : Bo.True(NotTup(_)); {==}

def not_tup_v(-k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, v0: KView<k>, h: Bo.False(Bool.or(Bool.or(Nat.is_eq(k, 13n), Nat.is_eq(k, 14n)), Nat.is_eq(k, 4n))), v: Mg.Viewed(N, w, x, Mg.Form(k), k, X)) -> Bo.True(NotTup(X)):
  match v0:
    case KV.f0{w0, ef}: nt_f0(k, N, x, X, w0, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f1{w0, ef}: nt_f1(k, N, w, x, X, w0, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f2{w0, _}: elim_k2(k, k0 => Bo.False(Bool.or(Bool.or(Nat.is_eq(k0, 13n), Nat.is_eq(k0, 14n)), Nat.is_eq(k0, 4n))) -> Bo.True(NotTup(X)), w0, h0 => K.ft(Bo.True(NotTup(X)), h0), h0 => K.ft(Bo.True(NotTup(X)), h0))(h)
    case KV.f3{w0, ef}: nt_f3(k, N, w, x, X, w0, h, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f4{e, ef}: nt_f4(k, N, w, x, X, e, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f5{w0, ef}: nt_f5(k, N, w, x, X, w0, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f6{_, ef}: nt_f6(N, w, x, X, (%ef : Mg.Viewed(N, w, x, _, k, X); v))
    case KV.f7{_, ef}: Empty.absurd(Bo.True(NotTup(X)), (%ef : Mg.Viewed(N, w, x, _, k, X); v))

def not_tup_viewed(+k: Nat, -N: Mg.Names, -w: Mg.Rows, -x: U32, -X: Bk.Term, h: Bo.False(Bool.or(Bool.or(Nat.is_eq(k, 13n), Nat.is_eq(k, 14n)), Nat.is_eq(k, 4n))), v: Mg.Viewed(N, w, x, Mg.Form(k), k, X)) -> Bo.True(NotTup(X)):
  not_tup_v(k, N, w, x, X, k_view(k), h, v)

type KPiece<-k: Nat> is Data:
  KP.k0{e: {k == 0n : Nat}}
  KP.k4{e: {k == 4n : Nat}}
  KP.k15{e: {k == 15n : Nat}}
  KP.k23{e: {k == 23n : Nat}}
  KP.k24{+j: Nat, e: {k == 24n+j : Nat}}
  KP.other{h: Bo.False(Bool.or(Nat.is_eq(k, 23n), Bool.or(Nat.is_eq(k, 15n), Nat.is_eq(k, 4n))))}

def k_piece_v(-k: Nat, v0: KView<k>) -> KPiece<k>:
  match v0:
    case KV.f0{w0, _}: elim_k0(k, k0 => KPiece<k0>, w0, KP.other{{==}}, KP.other{{==}}, KP.k15{{==}}, KP.other{{==}}, KP.other{{==}}, KP.k23{{==}})
    case KV.f1{w0, _}: elim_k1(k, k0 => KPiece<k0>, w0, KP.other{{==}}, KP.other{{==}}, KP.other{{==}})
    case KV.f2{w0, _}: elim_k2(k, k0 => KPiece<k0>, w0, KP.k4{{==}}, KP.other{{==}})
    case KV.f3{w0, _}: elim_k3(k, k0 => KPiece<k0>, w0, KP.other{{==}}, KP.other{{==}}, KP.other{{==}}, KP.other{{==}}, KP.other{{==}}, KP.other{{==}}, KP.other{{==}}, KP.other{{==}})
    case KV.f4{e, _}: %Equal.sym(Nat, k, 11n, e) : KPiece<_>; KP.other{{==}}
    case KV.f5{w0, _}: elim_k5(k, k0 => KPiece<k0>, w0, KP.other{{==}}, KP.other{{==}})
    case KV.f6{e, _}: %Equal.sym(Nat, k, Nu.n20(), e) : KPiece<_>; KP.other{{==}}
    case KV.f7{w0, _}:
      match w0:
        case K7.k0{e}: KP.k0{e}
        case K7.k24{+j, e}: KP.k24{j, e}

def k_piece(+k: Nat) -> KPiece<k>:
  k_piece_v(k, k_view(k))
