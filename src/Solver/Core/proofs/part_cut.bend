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
import ./read_named.bend as Rn
import ../solver_laws.bend as Lw

# A proof with a cut
# ==================
#
# ks: names. The numbers of the other names are cut. A term whose names are in ks keeps its number.

def Ks() -> Data:
  List<&2, Mg.Name>

def byte(b: Bool) -> Word(8n):
  match b:
    case True{}:
      Sd.Byte.from_u32(0)
    case False{}:
      Sd.Byte.from_u32(1)

def byte_cut(b: Bool) -> {Bool.not(Nat.is_eq(Word.to_nat(8n, byte(b)), 0n)) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a byte for each name of M: 0 when it is in ks
def Mask(M: Mg.Names, +ks: Ks()) -> Mg.Name:
  match M:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{byte(Th.Names.has(ks, k)), Mask(rest, ks)}

def Cuts(N: Mg.Names, +ks: Ks()) -> Mg.Names:
  match N:
    case Nil{}:
      Nil{}
    case Con{_, +rest}:
      Con{Con{byte(True{}), Mask(rest, ks)}, rest}

def mask_at(M: Mg.Names, +ks: Ks(), i: Nat, h: {Nat.is_lt(i, List.length(&2, Mg.Name, M)) == True{} : Bool}) -> {Mg.Cut.at(Mask(M, ks), i) == Bool.not(Th.Names.has(ks, Mg.Names.go(M, i))) : Bool}:
  match M i:
    case Nil{} i:
      K.lt.zero({Mg.Cut.at(Mask(Nil{}, ks), i) == Bool.not(Th.Names.has(ks, Mg.Names.go(Nil{}, i))) : Bool}, i, h)
    case Con{+k, _} 0n:
      byte_cut(Th.Names.has(ks, k))
    case Con{_, rest} 1n++j:
      mask_at(rest, ks, j, h)

# the names of N, whose number 0 has the entry k0
type Split<-N: Mg.Names> is Data:
  Split{k0: Mg.Name, A: Mg.Names, e: {N == Con{k0, A} : Mg.Names}}

def split(-N: Mg.Names, no: St.NamesOk<N>) -> Split<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      Split{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more), eq}

# a number that is not 0 has one before it
type Pred<-x: U32> is Data:
  Pred{i: Nat, e: {U32.to_nat(x) == 1n+i : Nat}}

def pred_go(n: Nat, +x: U32, e: {U32.to_nat(x) == n : Nat}, h: {Bool.not(U32.is_zero(x)) == True{} : Bool}) -> Pred<x>:
  match n:
    case 0n:
      K.ff(Pred<x>, (%{(%T.u_nat(x) : {_ == 0 : U32}; Equal.cong(Nat, U32, z => U.U(z), U32.to_nat(x), 0n, e)) : {x == 0 : U32}} : {Bool.not(U32.is_zero(_)) == True{} : Bool}; h))
    case 1n+i:
      Pred{i, e}

def pred(-N: Mg.Names, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> Pred<x>:
  pred_go(U32.to_nat(x), x, {==}, Mk.and_l(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, N)), h))

def get_go(-N: Mg.Names, s: Split<N>, -ks: Ks(), -x: U32, q: Pred<x>) -> {Mg.Names.get(Cuts(N, ks), x) == Mg.Names.get(N, x) : Mg.Name}:
  match s q:
    case Split{+k0, +A, e} Pred{+i, ei}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {Mg.Names.get(Cuts(_, ks), x) == Mg.Names.get(_, x) : Mg.Name}
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, ei) : {Mg.Names.go(Cuts(Con{k0, A}, ks), _) == Mg.Names.go(Con{k0, A}, _) : Mg.Name}
      {==}

def get_cut(-N: Mg.Names, s: Split<N>, -ks: Ks(), +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.get(Cuts(N, ks), x) == Mg.Names.get(N, x) : Mg.Name}:
  get_go(N, s, ks, x, pred(N, x, h))

def len_cut(-N: Mg.Names, s: Split<N>, -ks: Ks()) -> {List.length(&2, Mg.Name, N) == List.length(&2, Mg.Name, Cuts(N, ks)) : Nat}:
  match s:
    case Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {List.length(&2, Mg.Name, _) == List.length(&2, Mg.Name, Cuts(_, ks)) : Nat}
      {==}

# a cut has not the mark of a check that opens no opaque def
def shut_cut(-N: Mg.Names, s: Split<N>, -ks: Ks()) -> {St.Shut(Cuts(N, ks)) == False{} : Bool}:
  match s:
    case Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {St.Shut(Cuts(_, ks)) == False{} : Bool}
      {==}

def has_cut(-N: Mg.Names, s: Split<N>, -ks: Ks(), -x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.has(Cuts(N, ks), x) == True{} : Bool}:
  %len_cut(N, s, ks) : {Bool.and(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), _)) == True{} : Bool}
  h

# a number is cut when its name is not in ks
def cut_go(-N: Mg.Names, s: Split<N>, +ks: Ks(), -x: U32, hl: {Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, N)) == True{} : Bool}, q: Pred<x>) -> {Mg.Names.cut(Cuts(N, ks), x) == Bool.not(Th.Names.has(ks, Mg.Names.get(N, x))) : Bool}:
  match s q:
    case Split{+k0, +A, +e} Pred{+i, +ei}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {Mg.Names.cut(Cuts(_, ks), x) == Bool.not(Th.Names.has(ks, Mg.Names.get(_, x))) : Bool}
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, ei) : {Mg.Cut.at(Mg.Names.go(Cuts(Con{k0, A}, ks), 0n), _) == Bool.not(Th.Names.has(ks, Mg.Names.go(Con{k0, A}, _))) : Bool}
      mask_at(A, ks, i, (%ei : {Nat.is_lt(_, List.length(&2, Mg.Name, Con{k0, A})) == True{} : Bool}; (%e : {Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, _)) == True{} : Bool}; hl)))

def cut_is(-N: Mg.Names, s: Split<N>, +ks: Ks(), +x: U32, +h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.cut(Cuts(N, ks), x) == Bool.not(Th.Names.has(ks, Mg.Names.get(N, x))) : Bool}:
  cut_go(N, s, ks, x, Rn.has_len(N, x, h), pred(N, x, h))

def cut_no(-N: Mg.Names, s: Split<N>, +ks: Ks(), +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}, hk: {Th.Names.has(ks, Mg.Names.get(N, x)) == True{} : Bool}) -> {Mg.Names.cut(Cuts(N, ks), x) == False{} : Bool}:
  Equal.trans(Bool, Mg.Names.cut(Cuts(N, ks), x), Bool.not(Th.Names.has(ks, Mg.Names.get(N, x))), False{}, cut_is(N, s, ks, x, h),
    (%Equal.sym(Bool, Th.Names.has(ks, Mg.Names.get(N, x)), True{}, hk) : {Bool.not(_) == False{} : Bool}; {==}))

def cut_yes(-N: Mg.Names, s: Split<N>, +ks: Ks(), +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}, hk: {Th.Names.has(ks, Mg.Names.get(N, x)) == False{} : Bool}) -> {Mg.Names.cut(Cuts(N, ks), x) == True{} : Bool}:
  Equal.trans(Bool, Mg.Names.cut(Cuts(N, ks), x), Bool.not(Th.Names.has(ks, Mg.Names.get(N, x))), True{}, cut_is(N, s, ks, x, h),
    (%Equal.sym(Bool, Th.Names.has(ks, Mg.Names.get(N, x)), False{}, hk) : {Bool.not(_) == True{} : Bool}; {==}))

# the names stay good
def names_cut(-N: Mg.Names, no: St.NamesOk<N>, +ks: Ks()) -> St.NamesOk<Cuts(N, ks)>:
  match no:
    case St.NamesOk{+k0, +more, eq, df, so}:
      +A = List.append(&2, Mg.Name, Kt.Kt.names(), more)
      St.NamesOk{Con{byte(True{}), Mask(A, ks)}, more, (%Equal.sym(Mg.Names, N, Con{k0, A}, eq) : {Cuts(_, ks) == Con{Con{byte(True{}), Mask(A, ks)}, A} : Mg.Names}; {==}), df, so}

# The names of a part
# -------------------

def W(T: Bk.Term, ks: Ks()) -> Data:
  {Lw.Term.within(T, ks) == True{} : Bool}

def sucs_all(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, -ks: Ks()) -> {Lw.Term.within(Mg.Sucs(n, s, u, X), ks) == Lw.Term.within(Mg.Sucs(n, Nil{}, Nil{}, X), ks) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Bool, Bool, z => Bool.and(z, True{}), Lw.Term.within(Mg.Sucs(p, s, u, X), ks), Lw.Term.within(Mg.Sucs(p, Nil{}, Nil{}, X), ks), sucs_all(p, s, u, X, ks))

def in_nil(n: Nat, +X: Bk.Term, +ks: Ks(), h: W(Mg.Sucs(n, Nil{}, Nil{}, X), ks)) -> W(X, ks):
  match n:
    case 0n:
      h
    case 1n++p:
      in_nil(p, X, ks, Mk.and_l(Lw.Term.within(Mg.Sucs(p, Nil{}, Nil{}, X), ks), True{}, h))

def in_sucs(+n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +ks: Ks(), h: W(Mg.Sucs(n, s, u, X), ks)) -> W(X, ks):
  in_nil(n, X, ks, (%sucs_all(n, s, u, X, ks) : {_ == True{} : Bool}; h))

def in_one(k: Nat, -N: Mg.Names, -m: U32, +a: U32, +X: Bk.Term, +ks: Ks(), h: W(Mg.Made1(N, k, m, a, X), ks)) -> W(X, ks):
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
      in_sucs(U32.to_nat(a), Mg.Names.get(N, 5), Mg.Names.get(N, 4), X, ks, h)
    case 15n+j:
      h

def in_two(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -ks: Ks(), h: W(Mg.Made2(N, k, m, a, X, Y), ks)) -> {Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)) == True{} : Bool}:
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
      h
    case 18n+j:
      h

def in_three(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -ks: Ks(), h: W(Mg.Made3(k, X, Y, Z), ks)) -> {Bool.and(Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)), Lw.Term.within(Z, ks)) == True{} : Bool}:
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
    case 8n+j:
      h

# Its numbers
# -----------

def leaf_ok_cut(k: Nat, -N: Mg.Names, n: Split<N>, +ks: Ks(), +t: U32, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}) -> {Mg.Leaf.ok(Cuts(N, ks), k, t) == True{} : Bool}:
  match k:
    case 0n:
      ok
    case 1n:
      ok
    case 2n:
      ok
    case 3n:
      Rn.and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Cuts(N, ks), S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok),
        Rn.and_both(S.Ref.is_closed(t), Mg.Names.has(Cuts(N, ks), S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)),
          has_cut(N, n, ks, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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
      Rn.and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Cuts(N, ks), S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok),
        Rn.and_both(S.Ref.is_closed(t), Mg.Names.has(Cuts(N, ks), S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)),
          has_cut(N, n, ks, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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

def leaf_is_cut(k: Nat, -N: Mg.Names, n: Split<N>, +ks: Ks(), +t: U32, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}) -> {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(Cuts(N, ks), k, S.Ref.at(t)) : Bk.Term}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Ref{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(Cuts(N, ks), S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(Cuts(N, ks), S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), get_cut(N, n, ks, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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
      Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Lab{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(Cuts(N, ks), S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(Cuts(N, ks), S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), get_cut(N, n, ks, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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

def labs_cut(-N: Mg.Names, +n: Split<N>, +ks: Ks(), -w: Mg.Rows, -t: U32, -ls: List<&2, Mg.Name>, p: Mg.Labs<N, w, t, ls>) -> Mg.Labs<Cuts(N, ks), w, t, ls>:
  match p:
    case Mg.Labs.none{ex, eq}:
      Mg.Labs.none{ex, eq}
    case Mg.Labs.more{m, +a, +b, c, +js, in, km, +na, ne, p, eq}:
      Mg.Labs.more{m, a, b, c, js, in, km, has_cut(N, n, ks, a, na), ne, labs_cut(N, n, ks, w, S.Ref.at(b), js, p),
        (%Equal.sym(Mg.Name, Mg.Names.get(Cuts(N, ks), a), Mg.Names.get(N, a), get_cut(N, n, ks, a, na)) : {ls == Con{_, js} : List<&2, Mg.Name>}; eq)}

def leaf_open(k: Nat, -N: Mg.Names, s: Split<N>, +ks: Ks(), +t: U32, ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}, h: W(Mg.Leaf(N, k, S.Ref.at(t)), ks)) -> {Mg.Leaf.cut(Cuts(N, ks), k, t) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      cut_no(N, s, ks, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)), h)
    case 4n+j:
      {==}

type Live<-t: U32> is Data:
  Live{u: U32, e: {u == t : U32}}

def leaf_cut(-N: Mg.Names, +no: St.NamesOk<N>, +n: Split<N>, +ks: Ks(), -w: Mg.Rows, +t: U32, -T: Bk.Term, f: {Mg.Form(Mg.Knd(t)) == 0n : Nat}, +ok: {Mg.Leaf.ok(N, Mg.Knd(t), t) == True{} : Bool}, +eq: {T == Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)) : Bk.Term}, h: W(T, ks)) -> Mg.Is<Cuts(N, ks), w, t, T>:
  Mg.Is.leaf{f, leaf_ok_cut(Mg.Knd(t), N, n, ks, t, ok), Equal.trans(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), Mg.Leaf(Cuts(N, ks), Mg.Knd(t), S.Ref.at(t)), eq, leaf_is_cut(Mg.Knd(t), N, n, ks, t, ok)), leaf_open(Mg.Knd(t), N, n, ks, t, ok, (%eq : W(_, ks); h))}

def is_cut_go(-N: Mg.Names, +no: St.NamesOk<N>, +n: Split<N>, +ks: Ks(), -w: Mg.Rows, -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, lt: Live<t>, +h: W(T, ks)) -> Mg.Is<Cuts(N, ks), w, t, T>:
  match p lt:
    case Mg.Is.leaf{f, ok, eq, cu} Live{+u, +e}:
      %e : Mg.Is<Cuts(N, ks), w, _, T>
      leaf_cut(N, no, n, ks, w, u, T, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 0n : Nat}; f), (%Equal.sym(U32, u, t, e) : {Mg.Leaf.ok(N, Mg.Knd(_), _) == True{} : Bool}; ok), (%Equal.sym(U32, u, t, e) : {T == Mg.Leaf(N, Mg.Knd(_), S.Ref.at(_)) : Bk.Term}; eq), h)
    case Mg.Is.a{+m, +a, +b, +c, +X, f, r, px, +eq} Live{+u, +e}:
      +h1: W(Mg.Made1(N, Mg.Knd(u), m, a, X), ks) = (%Equal.sym(U32, u, t, e) : W(Mg.Made1(N, Mg.Knd(_), m, a, X), ks); (%eq : W(_, ks); h))
      Mg.Is.a{m, a, b, c, X, f, r, is_cut_go(N, no, n, ks, w, a, X, px, Live{a, {==}}, in_one(Mg.Knd(u), N, m, a, X, ks, h1)),
        Equal.trans(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), Mg.Made1(Cuts(N, ks), Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(N, Mg.Knd(_), m, a, X) == Mg.Made1(Cuts(N, ks), Mg.Knd(_), m, a, X) : Bk.Term}; Rn.made_one(Mg.Knd(u), N, Cuts(N, ks), m, a, X, get_cut(N, n, ks, 5, Rn.has_5(N, no)), get_cut(N, n, ks, 4, Rn.has_4(N, no)))))}
    case Mg.Is.b{+m, +a, +b, +c, +X, f, r, px, ok, +eq} Live{+u, +e}:
      +h1: W(Mg.Made1(N, Mg.Knd(u), m, a, X), ks) = (%Equal.sym(U32, u, t, e) : W(Mg.Made1(N, Mg.Knd(_), m, a, X), ks); (%eq : W(_, ks); h))
      Mg.Is.b{m, a, b, c, X, f, r, is_cut_go(N, no, n, ks, w, b, X, px, Live{b, {==}}, in_one(Mg.Knd(u), N, m, a, X, ks, h1)), ok,
        Equal.trans(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), Mg.Made1(Cuts(N, ks), Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(N, Mg.Knd(_), m, a, X) == Mg.Made1(Cuts(N, ks), Mg.Knd(_), m, a, X) : Bk.Term}; Rn.made_one(Mg.Knd(u), N, Cuts(N, ks), m, a, X, get_cut(N, n, ks, 5, Rn.has_5(N, no)), get_cut(N, n, ks, 4, Rn.has_4(N, no)))))}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, +f, r, px, py, ok, +eq} Live{+u, +e}:
      +h2 = in_two(Mg.Knd(u), N, m, a, X, Y, ks, (%Equal.sym(U32, u, t, e) : W(Mg.Made2(N, Mg.Knd(_), m, a, X, Y), ks); (%eq : W(_, ks); h)))
      Mg.Is.ab{m, a, b, c, X, Y, f, r, is_cut_go(N, no, n, ks, w, a, X, px, Live{a, {==}}, Mk.and_l(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2)), is_cut_go(N, no, n, ks, w, b, Y, py, Live{b, {==}}, Mk.and_r(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2)), ok,
        Equal.trans(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), Mg.Made2(Cuts(N, ks), Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(N, Mg.Knd(_), m, a, X, Y) == Mg.Made2(Cuts(N, ks), Mg.Knd(_), m, a, X, Y) : Bk.Term}; Rn.made_ab(Mg.Knd(u), N, Cuts(N, ks), m, a, X, Y, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 3n : Nat}; f))))}
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, r, px, py, +ok, +eq} Live{+u, +e}:
      +h2 = in_two(Mg.Knd(u), N, m, a, X, Y, ks, (%Equal.sym(U32, u, t, e) : W(Mg.Made2(N, Mg.Knd(_), m, a, X, Y), ks); (%eq : W(_, ks); h)))
      Mg.Is.bc{m, a, b, c, X, Y, f, r, is_cut_go(N, no, n, ks, w, b, X, px, Live{b, {==}}, Mk.and_l(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2)), is_cut_go(N, no, n, ks, w, c, Y, py, Live{c, {==}}, Mk.and_r(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), h2)), has_cut(N, n, ks, a, ok),
        Equal.trans(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), Mg.Made2(Cuts(N, ks), Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(N, Mg.Knd(_), m, a, X, Y) == Mg.Made2(Cuts(N, ks), Mg.Knd(_), m, a, X, Y) : Bk.Term}; Rn.made_two(Mg.Knd(u), N, Cuts(N, ks), m, a, X, Y, get_cut(N, n, ks, a, ok))))}
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, px, py, pz, +eq} Live{+u, +e}:
      +h3 = in_three(Mg.Knd(u), X, Y, Z, ks, (%Equal.sym(U32, u, t, e) : W(Mg.Made3(Mg.Knd(_), X, Y, Z), ks); (%eq : W(_, ks); h)))
      Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, is_cut_go(N, no, n, ks, w, a, X, px, Live{a, {==}}, Mk.and_l(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), Mk.and_l(Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)), Lw.Term.within(Z, ks), h3))), is_cut_go(N, no, n, ks, w, b, Y, py, Live{b, {==}}, Mk.and_r(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), Mk.and_l(Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)), Lw.Term.within(Z, ks), h3))), is_cut_go(N, no, n, ks, w, c, Z, pz, Live{c, {==}}, Mk.and_r(Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)), Lw.Term.within(Z, ks), h3)),
        eq}
    case Mg.Is.labs{+ls, f, ok, p, eq} _:
      Mg.Is.labs{ls, f, ok, labs_cut(N, n, ks, w, S.Ref.at(t), ls, p), eq}

def is_cut(-N: Mg.Names, +no: St.NamesOk<N>, +ks: Ks(), -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: W(T, ks)) -> Mg.Is<Cuts(N, ks), w, t, T>:
  is_cut_go(N, no, split(N, no), ks, w, t, T, p, Live{t, {==}}, h)
