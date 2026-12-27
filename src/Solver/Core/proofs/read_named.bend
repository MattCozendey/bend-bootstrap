import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov


import ./known_terms.bend as Kt

import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ./store_mk.bend as Mk
import ./store_is.bend as Si
import ./store_bits.bend as B
import ./store_grow.bend as Gr
import ./store_two.bend as Tw

# A name more
# ===========

def Named(+N: Mg.Names, k: Mg.Name) -> Mg.Names:
  List.append(&2, Mg.Name, N, [k])

def Rest(N: Mg.Names) -> Mg.Names:
  match N:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# The numbers that have a name keep it
# ------------------------------------

def go_named(M: Mg.Names, i: Nat, -k: Mg.Name, h: {Nat.is_lt(i, List.length(&2, Mg.Name, M)) == True{} : Bool}) -> {Mg.Names.go(Named(M, k), i) == Mg.Names.go(M, i) : Mg.Name}:
  match M i:
    case Nil{} i:
      K.lt.zero({Mg.Names.go(Named(Nil{}, k), i) == Mg.Names.go(Nil{}, i) : Mg.Name}, i, h)
    case Con{x, rest} 0n:
      {==}
    case Con{x, rest} 1n++j:
      go_named(rest, j, k, h)

def len_named(M: Mg.Names, -k: Mg.Name) -> {List.length(&2, Mg.Name, Named(M, k)) == 1n+List.length(&2, Mg.Name, M) : Nat}:
  match M:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Mg.Name, Named(rest, k)), 1n+List.length(&2, Mg.Name, rest), len_named(rest, k))

def has_len(-M: Mg.Names, +x: U32, h: {Mg.Names.has(M, x) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, M)) == True{} : Bool}:
  Mk.and_r(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, M)), h)

def get_named(-N: Mg.Names, n: Tw.Names<N>, -k: Mg.Name, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.get(Named(N, k), x) == Mg.Names.get(N, x) : Mg.Name}:
  match n:
    case Tw.Names{+M, +e}:
      %e : {Mg.Names.get(Named(_, k), x) == Mg.Names.get(_, x) : Mg.Name}
      go_named(M, U32.to_nat(x), k, has_len(M, x, (%Equal.sym(Mg.Names, M, N, e) : {Mg.Names.has(_, x) == True{} : Bool}; h)))

def and_both(a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.and(_, b) == True{} : Bool}
  g

def has_named(-N: Mg.Names, n: Tw.Names<N>, -k: Mg.Name, +x: U32, +h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.has(Named(N, k), x) == True{} : Bool}:
  match n:
    case Tw.Names{+M, +e}:
      +hm : {Mg.Names.has(M, x) == True{} : Bool} = (%Equal.sym(Mg.Names, M, N, e) : {Mg.Names.has(_, x) == True{} : Bool}; h)
      %e : {Mg.Names.has(Named(_, k), x) == True{} : Bool}
      and_both(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, Named(M, k))), Mk.and_l(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, M)), hm),
        (%Equal.sym(Nat, List.length(&2, Mg.Name, Named(M, k)), 1n+List.length(&2, Mg.Name, M), len_named(M, k)) : {Nat.is_lt(U32.to_nat(x), _) == True{} : Bool};
         K.lt.succ(U32.to_nat(x), List.length(&2, Mg.Name, M), has_len(M, x, hm))))

# the names of any book are known from the start
def names_of(-N: Mg.Names, no: St.NamesOk<N>) -> Tw.Names<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      Tw.Names{Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq)}

def has_4(-N: Mg.Names, no: St.NamesOk<N>) -> {Mg.Names.has(N, 4) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.has(_, 4) == True{} : Bool}
      {==}

def has_5(-N: Mg.Names, no: St.NamesOk<N>) -> {Mg.Names.has(N, 5) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.has(_, 5) == True{} : Bool}
      {==}

# A term
# ------

def leaf_ok(k: Nat, -N: Mg.Names, n: Tw.Names<N>, -k0: Mg.Name, +t: U32, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}) -> {Mg.Leaf.ok(Named(N, k0), k, t) == True{} : Bool}:
  match k:
    case 0n:
      ok
    case 1n:
      ok
    case 2n:
      ok
    case 3n:
      and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Named(N, k0), S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok),
        and_both(S.Ref.is_closed(t), Mg.Names.has(Named(N, k0), S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)),
          has_named(N, n, k0, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
    case 4n:
      ok
    case 5n:
      ok
    case 6n:
      ok
    case 7n:
      ok
    case 8n:
      ok
    case 9n:
      ok
    case 10n:
      ok
    case 11n:
      ok
    case 12n:
      ok
    case 13n:
      ok
    case 14n:
      ok
    case 15n:
      and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Named(N, k0), S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok),
        and_both(S.Ref.is_closed(t), Mg.Names.has(Named(N, k0), S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)),
          has_named(N, n, k0, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
    case 16n:
      ok
    case 17n:
      ok
    case 18n:
      ok
    case 19n:
      ok
    case 20n:
      ok
    case 21n:
      ok
    case 22n:
      ok
    case 23n:
      ok
    case 24n+j:
      ok

def leaf_is(k: Nat, -N: Mg.Names, n: Tw.Names<N>, -k0: Mg.Name, +t: U32, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}) -> {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(Named(N, k0), k, S.Ref.at(t)) : Bk.Term}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Ref{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(Named(N, k0), S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(Named(N, k0), S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), get_named(N, n, k0, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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
      Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Lab{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(Named(N, k0), S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(Named(N, k0), S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), get_named(N, n, k0, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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

def made_one(k: Nat, -N: Mg.Names, -N2: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, e5: {Mg.Names.get(N2, 5) == Mg.Names.get(N, 5) : Mg.Name}, e4: {Mg.Names.get(N2, 4) == Mg.Names.get(N, 4) : Mg.Name}) -> {Mg.Made1(N, k, m, a, X) == Mg.Made1(N2, k, m, a, X) : Bk.Term}:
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
      %e5 : {Mg.Sucs(U32.to_nat(a), _, Mg.Names.get(N, 4), X) == Mg.Sucs(U32.to_nat(a), Mg.Names.get(N2, 5), Mg.Names.get(N2, 4), X) : Bk.Term}
      %e4 : {Mg.Sucs(U32.to_nat(a), Mg.Names.get(N2, 5), _, X) == Mg.Sucs(U32.to_nat(a), Mg.Names.get(N2, 5), Mg.Names.get(N2, 4), X) : Bk.Term}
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

def made_two(k: Nat, -N: Mg.Names, -N2: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, ea: {Mg.Names.get(N2, a) == Mg.Names.get(N, a) : Mg.Name}) -> {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N2, k, m, a, X, Y) : Bk.Term}:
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
      Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Mat{z, X, Y}, Mg.Names.get(N, a), Mg.Names.get(N2, a), Equal.sym(Mg.Name, Mg.Names.get(N2, a), Mg.Names.get(N, a), ea))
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

def made_ab(k: Nat, -N: Mg.Names, -N2: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, f: {Mg.Form(k) == 3n : Nat}) -> {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N2, k, m, a, X, Y) : Bk.Term}:
  match k:
    case 0n:
      Tw.form_no({Mg.Made2(N, 0n, m, a, X, Y) == Mg.Made2(N2, 0n, m, a, X, Y) : Bk.Term}, 7n, 3n, f, {==})
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Tw.form_no({Mg.Made2(N, 3n, m, a, X, Y) == Mg.Made2(N2, 3n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 4n:
      Tw.form_no({Mg.Made2(N, 4n, m, a, X, Y) == Mg.Made2(N2, 4n, m, a, X, Y) : Bk.Term}, 2n, 3n, f, {==})
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      Tw.form_no({Mg.Made2(N, 7n, m, a, X, Y) == Mg.Made2(N2, 7n, m, a, X, Y) : Bk.Term}, 5n, 3n, f, {==})
    case 8n:
      {==}
    case 9n:
      Tw.form_no({Mg.Made2(N, 9n, m, a, X, Y) == Mg.Made2(N2, 9n, m, a, X, Y) : Bk.Term}, 1n, 3n, f, {==})
    case 10n:
      Tw.form_no({Mg.Made2(N, 10n, m, a, X, Y) == Mg.Made2(N2, 10n, m, a, X, Y) : Bk.Term}, 1n, 3n, f, {==})
    case 11n:
      Tw.form_no({Mg.Made2(N, 11n, m, a, X, Y) == Mg.Made2(N2, 11n, m, a, X, Y) : Bk.Term}, 4n, 3n, f, {==})
    case 12n:
      Tw.form_no({Mg.Made2(N, 12n, m, a, X, Y) == Mg.Made2(N2, 12n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 13n:
      {==}
    case 14n:
      Tw.form_no({Mg.Made2(N, 14n, m, a, X, Y) == Mg.Made2(N2, 14n, m, a, X, Y) : Bk.Term}, 2n, 3n, f, {==})
    case 15n:
      Tw.form_no({Mg.Made2(N, 15n, m, a, X, Y) == Mg.Made2(N2, 15n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 16n:
      Tw.form_no({Mg.Made2(N, 16n, m, a, X, Y) == Mg.Made2(N2, 16n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      Tw.form_no({Mg.Made2(N, 19n, m, a, X, Y) == Mg.Made2(N2, 19n, m, a, X, Y) : Bk.Term}, 1n, 3n, f, {==})
    case 20n:
      Tw.form_no({Mg.Made2(N, 20n, m, a, X, Y) == Mg.Made2(N2, 20n, m, a, X, Y) : Bk.Term}, 6n, 3n, f, {==})
    case 21n:
      Tw.form_no({Mg.Made2(N, 21n, m, a, X, Y) == Mg.Made2(N2, 21n, m, a, X, Y) : Bk.Term}, 5n, 3n, f, {==})
    case 22n:
      Tw.form_no({Mg.Made2(N, 22n, m, a, X, Y) == Mg.Made2(N2, 22n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 23n:
      Tw.form_no({Mg.Made2(N, 23n, m, a, X, Y) == Mg.Made2(N2, 23n, m, a, X, Y) : Bk.Term}, 0n, 3n, f, {==})
    case 24n+j:
      Tw.form_no({Mg.Made2(N, 24n+j, m, a, X, Y) == Mg.Made2(N2, 24n+j, m, a, X, Y) : Bk.Term}, 7n, 3n, f, {==})

def cut_named(-N: Mg.Names, no: St.NamesOk<N>, -k: Mg.Name, -x: U32) -> {Mg.Names.cut(N, x) == Mg.Names.cut(Named(N, k), x) : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.cut(_, x) == Mg.Names.cut(Named(_, k), x) : Bool}
      {==}

def uncut_named(-N: Mg.Names, no: St.NamesOk<N>, -k: Mg.Name, u: St.Uncut(N)) -> St.Uncut(Named(N, k)):
  match no:
    case St.NamesOk{k0, more, +eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : St.Uncut(Named(_, k))
      (%eq : St.Uncut(_); u)

def leaf_cut(K: Nat, -N: Mg.Names, no: St.NamesOk<N>, -k0: Mg.Name, -t: U32, cu: {Mg.Leaf.cut(N, K, t) == False{} : Bool}) -> {Mg.Leaf.cut(Named(N, k0), K, t) == False{} : Bool}:
  match K:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Equal.trans(Bool, Mg.Names.cut(Named(N, k0), S.Ref.at(t)), Mg.Names.cut(N, S.Ref.at(t)), False{}, Equal.sym(Bool, Mg.Names.cut(N, S.Ref.at(t)), Mg.Names.cut(Named(N, k0), S.Ref.at(t)), cut_named(N, no, k0, S.Ref.at(t))), cu)
    case 4n+j:
      {==}

def labs_named(-N: Mg.Names, +n: Tw.Names<N>, -k: Mg.Name, -w: Mg.Rows, -t: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<N, w, t, ks>) -> Mg.Labs<Named(N, k), w, t, ks>:
  match p:
    case Mg.Labs.none{ex, eq}:
      Mg.Labs.none{ex, eq}
    case Mg.Labs.more{m, +a, +b, c, +js, in, km, +na, ne, p, eq}:
      Mg.Labs.more{m, a, b, c, js, in, km, has_named(N, n, k, a, na), ne, labs_named(N, n, k, w, S.Ref.at(b), js, p),
        (%Equal.sym(Mg.Name, Mg.Names.get(Named(N, k), a), Mg.Names.get(N, a), get_named(N, n, k, a, na)) : {ks == Con{_, js} : List<&2, Mg.Name>}; eq)}

type Live<-t: U32> is Data:
  Live{u: U32, e: {u == t : U32}}

def leaf_named(-N: Mg.Names, no: St.NamesOk<N>, +n: Tw.Names<N>, -k: Mg.Name, -w: Mg.Rows, +t: U32, -T: Bk.Term, f: {Mg.Form(Mg.Knd(t)) == 0n : Nat}, +ok: {Mg.Leaf.ok(N, Mg.Knd(t), t) == True{} : Bool}, eq: {T == Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)) : Bk.Term}, cu: {Mg.Leaf.cut(N, Mg.Knd(t), t) == False{} : Bool}) -> Mg.Is<Named(N, k), w, t, T>:
  Mg.Is.leaf{f, leaf_ok(Mg.Knd(t), N, n, k, t, ok), Equal.trans(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), Mg.Leaf(Named(N, k), Mg.Knd(t), S.Ref.at(t)), eq, leaf_is(Mg.Knd(t), N, n, k, t, ok)), leaf_cut(Mg.Knd(t), N, no, k, t, cu)}

def is_named_go(-N: Mg.Names, +no: St.NamesOk<N>, +n: Tw.Names<N>, -k: Mg.Name, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, lt: Live<t>) -> Mg.Is<Named(N, k), w, t, T>:
  match p lt:
    case Mg.Is.leaf{f, ok, eq, cu} Live{+u, +e}:
      %e : Mg.Is<Named(N, k), w, _, T>
      leaf_named(N, no, n, k, w, u, T, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 0n : Nat}; f), (%Equal.sym(U32, u, t, e) : {Mg.Leaf.ok(N, Mg.Knd(_), _) == True{} : Bool}; ok), (%Equal.sym(U32, u, t, e) : {T == Mg.Leaf(N, Mg.Knd(_), S.Ref.at(_)) : Bk.Term}; eq), (%Equal.sym(U32, u, t, e) : {Mg.Leaf.cut(N, Mg.Knd(_), _) == False{} : Bool}; cu))
    case Mg.Is.a{+m, +a, +b, +c, +X, f, r, px, eq} Live{+u, +e}:
      Mg.Is.a{m, a, b, c, X, f, r, is_named_go(N, no, n, k, w, a, X, px, Live{a, {==}}),
        Equal.trans(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), Mg.Made1(Named(N, k), Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(N, Mg.Knd(_), m, a, X) == Mg.Made1(Named(N, k), Mg.Knd(_), m, a, X) : Bk.Term}; made_one(Mg.Knd(u), N, Named(N, k), m, a, X, get_named(N, n, k, 5, has_5(N, no)), get_named(N, n, k, 4, has_4(N, no)))))}
    case Mg.Is.b{+m, +a, +b, +c, +X, f, r, px, ok, eq} Live{+u, +e}:
      Mg.Is.b{m, a, b, c, X, f, r, is_named_go(N, no, n, k, w, b, X, px, Live{b, {==}}), ok,
        Equal.trans(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), Mg.Made1(Named(N, k), Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(N, Mg.Knd(_), m, a, X) == Mg.Made1(Named(N, k), Mg.Knd(_), m, a, X) : Bk.Term}; made_one(Mg.Knd(u), N, Named(N, k), m, a, X, get_named(N, n, k, 5, has_5(N, no)), get_named(N, n, k, 4, has_4(N, no)))))}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, +f, r, px, py, ok, eq} Live{+u, +e}:
      Mg.Is.ab{m, a, b, c, X, Y, f, r, is_named_go(N, no, n, k, w, a, X, px, Live{a, {==}}), is_named_go(N, no, n, k, w, b, Y, py, Live{b, {==}}), ok,
        Equal.trans(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), Mg.Made2(Named(N, k), Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(N, Mg.Knd(_), m, a, X, Y) == Mg.Made2(Named(N, k), Mg.Knd(_), m, a, X, Y) : Bk.Term}; made_ab(Mg.Knd(u), N, Named(N, k), m, a, X, Y, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 3n : Nat}; f))))}
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, r, px, py, +ok, eq} Live{+u, +e}:
      Mg.Is.bc{m, a, b, c, X, Y, f, r, is_named_go(N, no, n, k, w, b, X, px, Live{b, {==}}), is_named_go(N, no, n, k, w, c, Y, py, Live{c, {==}}), has_named(N, n, k, a, ok),
        Equal.trans(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), Mg.Made2(Named(N, k), Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(N, Mg.Knd(_), m, a, X, Y) == Mg.Made2(Named(N, k), Mg.Knd(_), m, a, X, Y) : Bk.Term}; made_two(Mg.Knd(u), N, Named(N, k), m, a, X, Y, get_named(N, n, k, a, ok))))}
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, px, py, pz, eq} Live{+u, +e}:
      Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, is_named_go(N, no, n, k, w, a, X, px, Live{a, {==}}), is_named_go(N, no, n, k, w, b, Y, py, Live{b, {==}}), is_named_go(N, no, n, k, w, c, Z, pz, Live{c, {==}}),
        eq}
    case Mg.Is.labs{+ks, f, ok, p, eq} _:
      Mg.Is.labs{ks, f, ok, labs_named(N, n, k, w, S.Ref.at(t), ks, p), eq}

def is_named(-N: Mg.Names, +no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>) -> Mg.Is<Named(N, k), w, t, T>:
  is_named_go(N, no, names_of(N, no), k, w, t, T, p, Live{t, {==}})

# The state
# ---------

def or_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def or_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.ff({b == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def name_no.if(b: Bool, +j: Mg.Name, +k: Mg.Name, h: {Sd.Name.is_eq(j, k) == False{} : Bool}, e: {Sd.Name.is_eq(k, j) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Sd.Name.is_eq(j, k), True{}, Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, h),
        (%Pr.name.eq(k, j, e) : {Sd.Name.is_eq(_, k) == True{} : Bool}; Pr.name.refl(k))))

def name_no(+j: Mg.Name, +k: Mg.Name, h: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  name_no.if(Sd.Name.is_eq(k, j), j, k, h, {==})

def has_no(M: Mg.Names, +k: Mg.Name, +j: Mg.Name, +h: {Th.Names.has(M, j) == False{} : Bool}, +e: {Sd.Name.is_eq(k, j) == False{} : Bool}) -> {Th.Names.has(Named(M, k), j) == False{} : Bool}:
  match M:
    case Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, e) : {Bool.or(_, False{}) == False{} : Bool}
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(x, j), False{}, or_l(Sd.Name.is_eq(x, j), Th.Names.has(rest, j), h)) : {Bool.or(_, Th.Names.has(Named(rest, k), j)) == False{} : Bool}
      has_no(rest, k, j, or_r(Sd.Name.is_eq(x, j), Th.Names.has(rest, j), h), e)

def differ_named(M: Mg.Names, +k: Mg.Name, d: St.Names.Differ(M), +h: {Th.Names.has(M, k) == False{} : Bool}) -> St.Names.Differ(Named(M, k)):
  match M d:
    case Nil{} _:
      Ar.Both{{==}, Unit{}}
    case Con{+x, +rest} Ar.Both{n, d}:
      Ar.Both{has_no(rest, k, x, n, name_no(x, k, or_l(Sd.Name.is_eq(x, k), Th.Names.has(rest, k), h))), differ_named(rest, k, d, or_r(Sd.Name.is_eq(x, k), Th.Names.has(rest, k), h))}

def solid_named(M: Mg.Names, +k: Mg.Name, +h: {St.Names.solid(M) == True{} : Bool}, s: {Mg.Name.below(k, 0n) == True{} : Bool}) -> {St.Names.solid(Named(M, k)) == True{} : Bool}:
  match M:
    case Nil{}:
      and_both(Mg.Name.below(k, 0n), True{}, s, {==})
    case Con{+x, +rest}:
      and_both(Mg.Name.below(x, 0n), St.Names.solid(Named(rest, k)), Mk.and_l(Mg.Name.below(x, 0n), St.Names.solid(rest), h), solid_named(rest, k, Mk.and_r(Mg.Name.below(x, 0n), St.Names.solid(rest), h), s))

def append_assoc(xs: Mg.Names, +ys: Mg.Names, +k: Mg.Name) -> {Named(List.append(&2, Mg.Name, xs, ys), k) == List.append(&2, Mg.Name, xs, Named(ys, k)) : Mg.Names}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Mg.Names, Mg.Names, r => Con{x, r}, Named(List.append(&2, Mg.Name, rest, ys), k), List.append(&2, Mg.Name, rest, Named(ys, k)), append_assoc(rest, ys, k))

def names_named(-N: Mg.Names, no: St.NamesOk<N>, +k: Mg.Name, nk: {Th.Names.has(Rest(N), k) == False{} : Bool}, so2: {Mg.Name.below(k, 0n) == True{} : Bool}) -> St.NamesOk<Named(N, k)>:
  match no:
    case St.NamesOk{+k0, +more, +eq, df, so}:
      +A = List.append(&2, Mg.Name, Kt.Kt.names(), more)
      +ea = append_assoc(Kt.Kt.names(), more, k)
      St.NamesOk{k0, Named(more, k),
        (%Equal.sym(Mg.Names, N, Con{k0, A}, eq) : {Named(_, k) == Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), Named(more, k))} : Mg.Names}; Equal.cong(Mg.Names, Mg.Names, r => Con{k0, r}, Named(A, k), List.append(&2, Mg.Name, Kt.Kt.names(), Named(more, k)), ea)),
        (%ea : St.Names.Differ(_); differ_named(A, k, df, (%eq : {Th.Names.has(Rest(_), k) == False{} : Bool}; nk))),
        (%ea : {St.Names.solid(_) == True{} : Bool}; solid_named(A, k, so, so2))}

def shut_named(-N: Mg.Names, no: St.NamesOk<N>, -k: Mg.Name) -> {St.Shut(Named(N, k)) == St.Shut(N) : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {St.Shut(Named(_, k)) == St.Shut(_) : Bool}
      {==}

def dep_named(-N: Mg.Names, no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -k: Mg.Name, -j: Mg.Name, -v: Bk.Term, h: St.Dep<N, ds, j, v>) -> St.Dep<Named(N, k), ds, j, v>:
  match h:
    case St.Dep.is{n, T, o, e}:
      St.Dep.is{n, T, o, e}
    case St.Dep.shut{sh, n, T, u, e}:
      St.Dep.shut{(%Equal.sym(Bool, St.Shut(Named(N, k)), St.Shut(N), shut_named(N, no, k)) : {_ == True{} : Bool}; sh), n, T, u, e}

def rule_named(-N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -k: Mg.Name, -j: Mg.Name, -v: Bk.Term, -f: U32, r: St.RuleOk<N, ds, j, v, f>) -> St.RuleOk<Named(N, k), ds, j, v, f>:
  match r:
    case St.RuleOk.none{ef}:
      St.RuleOk.none{ef}
    case St.RuleOk.add{ef, ek, ev}:
      St.RuleOk.add{ef, ek, ev}
    case St.RuleOk.double{ef, ek, ev}:
      St.RuleOk.double{ef, ek, ev}
    case St.RuleOk.cmp{ef, ek, ev}:
      St.RuleOk.cmp{ef, ek, ev}
    case St.RuleOk.sub{ef, ek, ev}:
      St.RuleOk.sub{ef, ek, ev}
    case St.RuleOk.mul{ef, ek, ev, n, T, ea}:
      St.RuleOk.mul{ef, ek, ev, n, T, ea}
    case St.RuleOk.nat{ef, ek, ev, e1, e2, e3}:
      St.RuleOk.nat{ef, ek, ev, dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 12n), Kt.Kt.inc(), e1), dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), e2), dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 14n), Kt.Kt.u32(0n), e3)}
    case St.RuleOk.wnat{ef, ek, ev, e1, e2}:
      St.RuleOk.wnat{ef, ek, ev, dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 13n), Kt.Kt.step(), e1), dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 20n), Kt.Kt.wzero(), e2)}
    case St.RuleOk.divmod{ef, ek, ev, e1}:
      St.RuleOk.divmod{ef, ek, ev, dep_named(N, no, ds, k, Mg.Names.go(Kt.Kt.names(), 23n), Kt.Kt.divgo(), e1)}

def def_named(-N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: Mg.Name, +i: U32, -x: S.Def, o: St.DefOk<N, ds, w, i, x>) -> St.DefOk<Named(N, k), ds, w, i, x>:
  match o:
    case St.DefOk.none{e}:
      St.DefOk.none{e}
    case St.DefOk.shut{sh, y, +t, b, f, e, j, +T, v, +hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      +n = names_of(N, no)
      +eg = Equal.sym(Mg.Name, Mg.Names.get(Named(N, k), i), Mg.Names.get(N, i), get_named(N, n, k, i, hk))
      St.DefOk.shut{(%Equal.sym(Bool, St.Shut(Named(N, k)), St.Shut(N), shut_named(N, no, k)) : {_ == True{} : Bool}; sh), y, t, b, f, e, j, T, v, has_named(N, n, k, i, hk), nz, pl,
        (%eg : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{_, T, v, True{}}} : Maybe<&2, Bk.Def>}; gi),
        (%eg : {Ev.Book.get(ds, _) == Some{Bk.Def{_, T, v, True{}}} : Maybe<Bk.Def>}; gb),
        (%eg : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}; gj),
        is_named(N, no, k, w, t, T, pt), ct, nt, op}
    case St.DefOk.out{kc, +hk, no0}:
      +n = names_of(N, no)
      St.DefOk.out{Equal.trans(Bool, Mg.Names.cut(Named(N, k), i), Mg.Names.cut(N, i), True{}, Equal.sym(Bool, Mg.Names.cut(N, i), Mg.Names.cut(Named(N, k), i), cut_named(N, no, k, i)), kc), has_named(N, n, k, i, hk),
        (%Equal.sym(Mg.Name, Mg.Names.get(Named(N, k), i), Mg.Names.get(N, i), get_named(N, n, k, i, hk)) : {Ev.Book.get(ds, _) == None{} : Maybe<Bk.Def>}; no0)}
    case St.DefOk.some{y, +t, +b, f, e, j, +T, +v, o, +hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      +n = names_of(N, no)
      +eg = Equal.sym(Mg.Name, Mg.Names.get(Named(N, k), i), Mg.Names.get(N, i), get_named(N, n, k, i, hk))
      St.DefOk.some{y, t, b, f, e, j, T, v, o, has_named(N, n, k, i, hk), nz, pl,
        (%eg : {List.get(&2, Bk.Def, ds, j) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; gi),
        (%eg : {Ev.Book.get(ds, _) == Some{Bk.Def{_, T, v, o}} : Maybe<Bk.Def>}; gb),
        (%eg : {Lv.Book.index(ds, _) == Some{j} : Maybe<&2, Nat>}; gj),
        is_named(N, no, k, w, t, T, pt), is_named(N, no, k, w, b, v, pb), ct, cv, nt, nb, op, (%eg : St.RuleOk<Named(N, k), ds, _, v, U32.shr(f)>; rule_named(N, no, ds, k, Mg.Names.get(N, i), v, U32.shr(f), ru))}

def defs_named(n: Nat, -N: Mg.Names, +no: St.NamesOk<N>, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -k: Mg.Name, -t: Ar.Tree<S.Def>, o: St.DefsOk(N, ds, w, t, n)) -> St.DefsOk(Named(N, k), ds, w, t, n):
  match n o:
    case 0n _:
      Unit{}
    case 1n++p Ar.Both{q, r}:
      Ar.Both{def_named(N, no, ds, w, k, U.U(p), P.At(S.Def, t, U.U(p)), q), defs_named(p, N, no, ds, w, k, t, r)}

# a tree has one depth
def full_one(-T: Data, a: Nat, b: Nat, t: Ar.Tree<T>, f: P.Full(T, a, t), g: P.Full(T, b, t)) -> {a == b : Nat}:
  match a b t f g:
    case 0n 0n _ _ _:
      {==}
    case 0n 1n++q Ar.Leaf{x} _ g:
      Empty.absurd({0n == 1n+q : Nat}, g)
    case 0n 1n++q Ar.Node{xs, ys} f _:
      Empty.absurd({0n == 1n+q : Nat}, f)
    case 1n++p 0n Ar.Leaf{x} f _:
      Empty.absurd({1n+p == 0n : Nat}, f)
    case 1n++p 0n Ar.Node{xs, ys} _ g:
      Empty.absurd({1n+p == 0n : Nat}, g)
    case 1n++p 1n++q Ar.Leaf{x} f _:
      Empty.absurd({1n+p == 1n+q : Nat}, f)
    case 1n++p 1n++q Ar.Node{xs, ys} Ar.Both{f, _} Ar.Both{g, _}:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, full_one(T, p, q, xs, f, g))

def ok_named.go(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, +no: St.NamesOk<N>, +k: Mg.Name,
  nk: {Th.Names.has(Rest(N), k) == False{} : Bool}, so: {Mg.Name.below(k, 0n) == True{} : Bool},
  +dn: Nat, +fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m))), ln: {Nat.is_lt(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool},
  tb: Fz.Table<N, ds, w, St.World.defs(St.M.w(m))>
) -> St.Ok<Rr.Cx(Named(N, k), ds, d), w, m>:
  match m tb:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} Fz.Table{+dn1, +fd1, +fn1, ln1, de1}:
      +ed = full_one(S.Def, dn, dn1, defs, fd, fd1)
      Fz.reads(N, ds, Named(N, k), ds, w, d, rows, heads, mask, weak, n, g, new, left, left, book, bm, defs, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, u => uncut_named(N, no, k, u),
        names_named(N, no, k, nk, so), Fz.room_of(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok),
        dn1, fd1, fn1, (%Equal.sym(Nat, List.length(&2, Mg.Name, Named(N, k)), 1n+List.length(&2, Mg.Name, N), len_named(N, k)) : {Nat.is_le(_, P.Pow(dn1)) == True{} : Bool}; (%ed : {Nat.is_le(1n+List.length(&2, Mg.Name, N), P.Pow(_)) == True{} : Bool}; K.lt.le(List.length(&2, Mg.Name, N), P.Pow(dn), ln))),
        defs_named(P.Pow(dn1), N, no, ds, w, k, defs, de1))

def ok_named(
  +N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, +k: Mg.Name,
  nk: {Th.Names.has(Rest(N), k) == False{} : Bool}, so: {Mg.Name.below(k, 0n) == True{} : Bool},
  +dn: Nat, fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m))), ln: {Nat.is_lt(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}
) -> St.Ok<Rr.Cx(Named(N, k), ds, d), w, m>:
  ok_named.go(N, ds, w, d, m, ok, Fz.names_ok(Rr.Cx(N, ds, d), w, m, ok), k, nk, so, dn, fd, ln, Fz.table(Rr.Cx(N, ds, d), w, m, ok))
