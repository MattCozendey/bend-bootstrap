# Values that are the same
# ========================
#
# A test that is true for two values exactly when they are equal. With it a promise about each level of
# an environment becomes one Bool, which a proof can use as often as it needs.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Num
import ../../../Book/impl.bend as Bk
import ../../Names/proof.bend as Np
import ../../Drive/proofs/name_eq.bend as Ne
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as V
import ../impl.bend as Nt
import ./same.bend as Same

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Val.same(v: Fl.Val, w: Fl.Val) -> Bool:
  match v w:
    case Fl.Val.lab{k} Fl.Val.lab{k2}:
      Sd.Name.is_eq(k, k2)
    case Fl.Val.rfl{} Fl.Val.rfl{}:
      True{}
    case Fl.Val.opq{} Fl.Val.opq{}:
      True{}
    case Fl.Val.tup{q, a, b} Fl.Val.tup{q2, a2, b2}:
      Nt.Quan.is_eq(q, q2) && (Val.same(a, a2) && Val.same(b, b2))
    case Fl.Val.ctor{k, vs} Fl.Val.ctor{k2, vs2}:
      Sd.Name.is_eq(k, k2) && Val.same(vs, vs2)
    case Fl.Val.nat{n} Fl.Val.nat{n2}:
      Nat.is_eq(n, n2)
    case Fl.Val.u32{x} Fl.Val.u32{x2}:
      U32.is_eq(x, x2)
    case Fl.Val.word{+n, w0} Fl.Val.word{+n2, w2}:
      Nat.is_eq(n, n2) && Nat.is_eq(Word.to_nat(n, w0), Word.to_nat(n2, w2))
    case Fl.Val.odd{k} Fl.Val.odd{k2}:
      Sd.Name.is_eq(k, k2)
    case Fl.Val.fun{f, vs} Fl.Val.fun{f2, vs2}:
      Nt.Fn.is_eq(f, f2) && Val.same(vs, vs2)
    case Fl.Val.exp{f, vs} Fl.Val.exp{f2, vs2}:
      Nt.Fn.is_eq(f, f2) && Val.same(vs, vs2)
    case Fl.Val.nil{} Fl.Val.nil{}:
      True{}
    case Fl.Val.con{a, b} Fl.Val.con{a2, b2}:
      Val.same(a, a2) && Val.same(b, b2)
    case _ _:
      False{}

def quan.eq(p: Bk.Quan, q: Bk.Quan, h: T(Nt.Quan.is_eq(p, q))) -> {p == q : Bk.Quan}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def quan.refl(q: Bk.Quan) -> T(Nt.Quan.is_eq(q, q)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# both parts of a conjunction, each used once
def and.use(a: Bool, -b: Bool, -G: Type, h: T(a && b), k: T(a) -> T(b) -> G) -> G:
  match a:
    case True{}:
      k({==}, h)
    case False{}:
      K.ff(G, h)

def val.eq(v: Fl.Val, +w: Fl.Val, +h: T(Val.same(v, w))) -> {v == w : Fl.Val}:
  match v:
    case Fl.Val.lab{+k}:
      V.val.at(0n, w, u => Val.same(Fl.Val.lab{k}, u), u => {Fl.Val.lab{k} == u : Fl.Val}, h, {==},
        k2 => e0 => (
          %Np.name.eq(k, k2, e0) : {Fl.Val.lab{k} == Fl.Val.lab{_} : Fl.Val};
          {==}))
    case Fl.Val.rfl{}:
      V.val.at(1n, w, u => Val.same(Fl.Val.rfl{}, u), u => {Fl.Val.rfl{} == u : Fl.Val}, h, {==},
        _ => {==})
    case Fl.Val.opq{}:
      V.val.at(2n, w, u => Val.same(Fl.Val.opq{}, u), u => {Fl.Val.opq{} == u : Fl.Val}, h, {==},
        _ => {==})
    case Fl.Val.tup{+q, +a, +b}:
      V.val.at(3n, w, u => Val.same(Fl.Val.tup{q, a, b}, u), u => {Fl.Val.tup{q, a, b} == u : Fl.Val}, h, {==},
        q2 => a2 => b2 => e => and.use(Nt.Quan.is_eq(q, q2), Val.same(a, a2) && Val.same(b, b2), {Fl.Val.tup{q, a, b} == Fl.Val.tup{q2, a2, b2} : Fl.Val}, e, e0 => r0 => and.use(Val.same(a, a2), Val.same(b, b2), {Fl.Val.tup{q, a, b} == Fl.Val.tup{q2, a2, b2} : Fl.Val}, r0, e1 => e2 => (
          %quan.eq(q, q2, e0) : {Fl.Val.tup{q, a, b} == Fl.Val.tup{_, a2, b2} : Fl.Val};
          %val.eq(a, a2, e1) : {Fl.Val.tup{q, a, b} == Fl.Val.tup{q, _, b2} : Fl.Val};
          %val.eq(b, b2, e2) : {Fl.Val.tup{q, a, b} == Fl.Val.tup{q, a, _} : Fl.Val};
          {==}))))
    case Fl.Val.ctor{+k, +vs}:
      V.val.at(4n, w, u => Val.same(Fl.Val.ctor{k, vs}, u), u => {Fl.Val.ctor{k, vs} == u : Fl.Val}, h, {==},
        k2 => vs2 => e => and.use(Sd.Name.is_eq(k, k2), Val.same(vs, vs2), {Fl.Val.ctor{k, vs} == Fl.Val.ctor{k2, vs2} : Fl.Val}, e, e0 => e1 => (
          %Np.name.eq(k, k2, e0) : {Fl.Val.ctor{k, vs} == Fl.Val.ctor{_, vs2} : Fl.Val};
          %val.eq(vs, vs2, e1) : {Fl.Val.ctor{k, vs} == Fl.Val.ctor{k, _} : Fl.Val};
          {==})))
    case Fl.Val.nat{+n}:
      V.val.at(5n, w, u => Val.same(Fl.Val.nat{n}, u), u => {Fl.Val.nat{n} == u : Fl.Val}, h, {==},
        n2 => e0 => (
          %K.eq.nat(n, n2, e0) : {Fl.Val.nat{n} == Fl.Val.nat{_} : Fl.Val};
          {==}))
    case Fl.Val.u32{+x}:
      V.val.at(6n, w, u => Val.same(Fl.Val.u32{x}, u), u => {Fl.Val.u32{x} == u : Fl.Val}, h, {==},
        x2 => e0 => (
          %Num.eq.of(x, x2, e0) : {Fl.Val.u32{x} == Fl.Val.u32{_} : Fl.Val};
          {==}))
    case Fl.Val.word{+n, +w0}:
      V.val.at(7n, w, u => Val.same(Fl.Val.word{n, w0}, u), u => {Fl.Val.word{n, w0} == u : Fl.Val}, h, {==},
        n2 => w2 => e => and.use(Nat.is_eq(n, n2), Nat.is_eq(Word.to_nat(n, w0), Word.to_nat(n2, w2)), {Fl.Val.word{n, w0} == Fl.Val.word{n2, w2} : Fl.Val}, e,
          e1 => e2 => Ne.word.same(n, n2, K.eq.nat(n, n2, e1))(w0, w2, e2)))
    case Fl.Val.odd{+k}:
      V.val.at(8n, w, u => Val.same(Fl.Val.odd{k}, u), u => {Fl.Val.odd{k} == u : Fl.Val}, h, {==},
        k2 => e0 => (
          %Np.name.eq(k, k2, e0) : {Fl.Val.odd{k} == Fl.Val.odd{_} : Fl.Val};
          {==}))
    case Fl.Val.fun{+f, +vs}:
      V.val.at(9n, w, u => Val.same(Fl.Val.fun{f, vs}, u), u => {Fl.Val.fun{f, vs} == u : Fl.Val}, h, {==},
        f2 => vs2 => e => and.use(Nt.Fn.is_eq(f, f2), Val.same(vs, vs2), {Fl.Val.fun{f, vs} == Fl.Val.fun{f2, vs2} : Fl.Val}, e, e0 => e1 => (
          %Same.fn.eq(f, f2, e0) : {Fl.Val.fun{f, vs} == Fl.Val.fun{_, vs2} : Fl.Val};
          %val.eq(vs, vs2, e1) : {Fl.Val.fun{f, vs} == Fl.Val.fun{f, _} : Fl.Val};
          {==})))
    case Fl.Val.exp{+f, +vs}:
      V.val.at(10n, w, u => Val.same(Fl.Val.exp{f, vs}, u), u => {Fl.Val.exp{f, vs} == u : Fl.Val}, h, {==},
        f2 => vs2 => e => and.use(Nt.Fn.is_eq(f, f2), Val.same(vs, vs2), {Fl.Val.exp{f, vs} == Fl.Val.exp{f2, vs2} : Fl.Val}, e, e0 => e1 => (
          %Same.fn.eq(f, f2, e0) : {Fl.Val.exp{f, vs} == Fl.Val.exp{_, vs2} : Fl.Val};
          %val.eq(vs, vs2, e1) : {Fl.Val.exp{f, vs} == Fl.Val.exp{f, _} : Fl.Val};
          {==})))
    case Fl.Val.nil{}:
      V.val.at(11n, w, u => Val.same(Fl.Val.nil{}, u), u => {Fl.Val.nil{} == u : Fl.Val}, h, {==},
        _ => {==})
    case Fl.Val.con{+a, +b}:
      V.val.at(12n, w, u => Val.same(Fl.Val.con{a, b}, u), u => {Fl.Val.con{a, b} == u : Fl.Val}, h, {==},
        a2 => b2 => e => and.use(Val.same(a, a2), Val.same(b, b2), {Fl.Val.con{a, b} == Fl.Val.con{a2, b2} : Fl.Val}, e, e0 => e1 => (
          %val.eq(a, a2, e0) : {Fl.Val.con{a, b} == Fl.Val.con{_, b2} : Fl.Val};
          %val.eq(b, b2, e1) : {Fl.Val.con{a, b} == Fl.Val.con{a, _} : Fl.Val};
          {==})))

def val.refl(v: Fl.Val) -> T(Val.same(v, v)):
  match v:
    case Fl.Val.lab{+k}:
      Np.name.refl(k)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +b}:
      K.and.i(Nt.Quan.is_eq(q, q), Val.same(a, a) && Val.same(b, b), quan.refl(q), K.and.i(Val.same(a, a), Val.same(b, b), val.refl(a), val.refl(b)))
    case Fl.Val.ctor{+k, +vs}:
      K.and.i(Sd.Name.is_eq(k, k), Val.same(vs, vs), Np.name.refl(k), val.refl(vs))
    case Fl.Val.nat{+n}:
      K.eq.refl(n)
    case Fl.Val.u32{+x}:
      Np.u32.refl(x)
    case Fl.Val.word{+n, +w0}:
      K.and.i(Nat.is_eq(n, n), Nat.is_eq(Word.to_nat(n, w0), Word.to_nat(n, w0)), K.eq.refl(n), K.eq.refl(Word.to_nat(n, w0)))
    case Fl.Val.odd{+k}:
      Np.name.refl(k)
    case Fl.Val.fun{+f, +vs}:
      K.and.i(Nt.Fn.is_eq(f, f), Val.same(vs, vs), Same.fn.refl(f), val.refl(vs))
    case Fl.Val.exp{+f, +vs}:
      K.and.i(Nt.Fn.is_eq(f, f), Val.same(vs, vs), Same.fn.refl(f), val.refl(vs))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      K.and.i(Val.same(a, a), Val.same(b, b), val.refl(a), val.refl(b))
