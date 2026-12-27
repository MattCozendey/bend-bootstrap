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
import ./part_cut.bend as Pc

# The mark that no check opens an opaque def
# =========================================

def Marked(k: Mg.Name) -> Mg.Name:
  match k:
    case Nil{}:
      Con{Sd.Byte.from_u32(1), Nil{}}
    case Con{_, rest}:
      Con{Sd.Byte.from_u32(1), rest}

# the names N with the mark (St.Shut), and the same cuts
def Shuts(N: Mg.Names) -> Mg.Names:
  match N:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Marked(k), rest}

def marked(k: Mg.Name) -> {Mg.Cut.at(Marked(k), 0n) == True{} : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def marked_at(k: Mg.Name, -i: Nat) -> {Mg.Cut.at(Marked(k), 1n+i) == Mg.Cut.at(k, 1n+i) : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def shut_is(-N: Mg.Names, s: Pc.Split<N>) -> {St.Shut(Shuts(N)) == True{} : Bool}:
  match s:
    case Pc.Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {St.Shut(Shuts(_)) == True{} : Bool}
      marked(k0)

# the cuts are the same
def cut_go(-N: Mg.Names, s: Pc.Split<N>, -x: U32, q: Pc.Pred<x>) -> {Mg.Names.cut(Shuts(N), x) == Mg.Names.cut(N, x) : Bool}:
  match s q:
    case Pc.Split{+k0, +A, e} Pc.Pred{+i, ei}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {Mg.Names.cut(Shuts(_), x) == Mg.Names.cut(_, x) : Bool}
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, ei) : {Mg.Cut.at(Marked(k0), _) == Mg.Cut.at(k0, _) : Bool}
      marked_at(k0, i)

def cut_shut(-N: Mg.Names, s: Pc.Split<N>, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.cut(Shuts(N), x) == Mg.Names.cut(N, x) : Bool}:
  cut_go(N, s, x, Pc.pred(N, x, h))

def is_open(-N: Mg.Names, s: Pc.Split<N>, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}, cu: {Mg.Names.cut(N, x) == False{} : Bool}) -> {Mg.Names.cut(Shuts(N), x) == False{} : Bool}:
  Equal.trans(Bool, Mg.Names.cut(Shuts(N), x), Mg.Names.cut(N, x), False{}, cut_shut(N, s, x, h), cu)

def shut_go(-N: Mg.Names, s: Pc.Split<N>, -x: U32, q: Pc.Pred<x>) -> {Mg.Names.get(Shuts(N), x) == Mg.Names.get(N, x) : Mg.Name}:
  match s q:
    case Pc.Split{+k0, +A, e} Pc.Pred{+i, ei}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {Mg.Names.get(Shuts(_), x) == Mg.Names.get(_, x) : Mg.Name}
      %Equal.sym(Nat, U32.to_nat(x), 1n+i, ei) : {Mg.Names.go(Shuts(Con{k0, A}), _) == Mg.Names.go(Con{k0, A}, _) : Mg.Name}
      {==}

def get_shut(-N: Mg.Names, s: Pc.Split<N>, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.get(Shuts(N), x) == Mg.Names.get(N, x) : Mg.Name}:
  shut_go(N, s, x, Pc.pred(N, x, h))

def len_shut(-N: Mg.Names, s: Pc.Split<N>) -> {List.length(&2, Mg.Name, N) == List.length(&2, Mg.Name, Shuts(N)) : Nat}:
  match s:
    case Pc.Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {List.length(&2, Mg.Name, _) == List.length(&2, Mg.Name, Shuts(_)) : Nat}
      {==}

def has_shut(-N: Mg.Names, s: Pc.Split<N>, -x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Names.has(Shuts(N), x) == True{} : Bool}:
  %len_shut(N, s) : {Bool.and(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), _)) == True{} : Bool}
  h

def names_shut(-N: Mg.Names, no: St.NamesOk<N>) -> St.NamesOk<Shuts(N)>:
  match no:
    case St.NamesOk{+k0, +more, eq, df, so}:
      +A = List.append(&2, Mg.Name, Kt.Kt.names(), more)
      St.NamesOk{Marked(k0), more, (%Equal.sym(Mg.Names, N, Con{k0, A}, eq) : {Shuts(_) == Con{Marked(k0), A} : Mg.Names}; {==}), df, so}

def leaf_ok_shut(k: Nat, -N: Mg.Names, n: Pc.Split<N>, +t: U32, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}) -> {Mg.Leaf.ok(Shuts(N), k, t) == True{} : Bool}:
  match k:
    case 0n:
      ok
    case 1n:
      ok
    case 2n:
      ok
    case 3n:
      Rn.and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Shuts(N), S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok),
        Rn.and_both(S.Ref.is_closed(t), Mg.Names.has(Shuts(N), S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)),
          has_shut(N, n, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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
      Rn.and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Shuts(N), S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok),
        Rn.and_both(S.Ref.is_closed(t), Mg.Names.has(Shuts(N), S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)),
          has_shut(N, n, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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

def leaf_is_shut(k: Nat, -N: Mg.Names, n: Pc.Split<N>, +t: U32, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}) -> {Mg.Leaf(N, k, S.Ref.at(t)) == Mg.Leaf(Shuts(N), k, S.Ref.at(t)) : Bk.Term}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Ref{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(Shuts(N), S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(Shuts(N), S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), get_shut(N, n, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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
      Equal.cong(Mg.Name, Bk.Term, z => Bk.Term.Lab{z}, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.get(Shuts(N), S.Ref.at(t)), Equal.sym(Mg.Name, Mg.Names.get(Shuts(N), S.Ref.at(t)), Mg.Names.get(N, S.Ref.at(t)), get_shut(N, n, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))))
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

def labs_shut(-N: Mg.Names, +n: Pc.Split<N>, -w: Mg.Rows, -t: U32, -ls: List<&2, Mg.Name>, p: Mg.Labs<N, w, t, ls>) -> Mg.Labs<Shuts(N), w, t, ls>:
  match p:
    case Mg.Labs.none{ex, eq}:
      Mg.Labs.none{ex, eq}
    case Mg.Labs.more{m, +a, +b, c, +js, in, km, +na, ne, p, eq}:
      Mg.Labs.more{m, a, b, c, js, in, km, has_shut(N, n, a, na), ne, labs_shut(N, n, w, S.Ref.at(b), js, p),
        (%Equal.sym(Mg.Name, Mg.Names.get(Shuts(N), a), Mg.Names.get(N, a), get_shut(N, n, a, na)) : {ls == Con{_, js} : List<&2, Mg.Name>}; eq)}

def leaf_open(k: Nat, -N: Mg.Names, s: Pc.Split<N>, +t: U32, ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}, cu: {Mg.Leaf.cut(N, k, t) == False{} : Bool}) -> {Mg.Leaf.cut(Shuts(N), k, t) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      is_open(N, s, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)), cu)
    case 4n+j:
      {==}

def leaf_shut(-N: Mg.Names, +n: Pc.Split<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, f: {Mg.Form(Mg.Knd(t)) == 0n : Nat}, +ok: {Mg.Leaf.ok(N, Mg.Knd(t), t) == True{} : Bool}, eq: {T == Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)) : Bk.Term}, cu: {Mg.Leaf.cut(N, Mg.Knd(t), t) == False{} : Bool}) -> Mg.Is<Shuts(N), w, t, T>:
  Mg.Is.leaf{f, leaf_ok_shut(Mg.Knd(t), N, n, t, ok), Equal.trans(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), Mg.Leaf(Shuts(N), Mg.Knd(t), S.Ref.at(t)), eq, leaf_is_shut(Mg.Knd(t), N, n, t, ok)), leaf_open(Mg.Knd(t), N, n, t, ok, cu)}

def is_shut_go(-N: Mg.Names, +no: St.NamesOk<N>, +n: Pc.Split<N>, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, lt: Pc.Live<t>) -> Mg.Is<Shuts(N), w, t, T>:
  match p lt:
    case Mg.Is.leaf{f, ok, eq, cu} Pc.Live{+u, +e}:
      %e : Mg.Is<Shuts(N), w, _, T>
      leaf_shut(N, n, w, u, T, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 0n : Nat}; f), (%Equal.sym(U32, u, t, e) : {Mg.Leaf.ok(N, Mg.Knd(_), _) == True{} : Bool}; ok), (%Equal.sym(U32, u, t, e) : {T == Mg.Leaf(N, Mg.Knd(_), S.Ref.at(_)) : Bk.Term}; eq), (%Equal.sym(U32, u, t, e) : {Mg.Leaf.cut(N, Mg.Knd(_), _) == False{} : Bool}; cu))
    case Mg.Is.a{+m, +a, +b, +c, +X, f, r, px, +eq} Pc.Live{+u, +e}:
      Mg.Is.a{m, a, b, c, X, f, r, is_shut_go(N, no, n, w, a, X, px, Pc.Live{a, {==}}),
        Equal.trans(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), Mg.Made1(Shuts(N), Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(N, Mg.Knd(_), m, a, X) == Mg.Made1(Shuts(N), Mg.Knd(_), m, a, X) : Bk.Term}; Rn.made_one(Mg.Knd(u), N, Shuts(N), m, a, X, get_shut(N, n, 5, Rn.has_5(N, no)), get_shut(N, n, 4, Rn.has_4(N, no)))))}
    case Mg.Is.b{+m, +a, +b, +c, +X, f, r, px, ok, +eq} Pc.Live{+u, +e}:
      Mg.Is.b{m, a, b, c, X, f, r, is_shut_go(N, no, n, w, b, X, px, Pc.Live{b, {==}}), ok,
        Equal.trans(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), Mg.Made1(Shuts(N), Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(N, Mg.Knd(_), m, a, X) == Mg.Made1(Shuts(N), Mg.Knd(_), m, a, X) : Bk.Term}; Rn.made_one(Mg.Knd(u), N, Shuts(N), m, a, X, get_shut(N, n, 5, Rn.has_5(N, no)), get_shut(N, n, 4, Rn.has_4(N, no)))))}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, +f, r, px, py, ok, +eq} Pc.Live{+u, +e}:
      Mg.Is.ab{m, a, b, c, X, Y, f, r, is_shut_go(N, no, n, w, a, X, px, Pc.Live{a, {==}}), is_shut_go(N, no, n, w, b, Y, py, Pc.Live{b, {==}}), ok,
        Equal.trans(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), Mg.Made2(Shuts(N), Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(N, Mg.Knd(_), m, a, X, Y) == Mg.Made2(Shuts(N), Mg.Knd(_), m, a, X, Y) : Bk.Term}; Rn.made_ab(Mg.Knd(u), N, Shuts(N), m, a, X, Y, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 3n : Nat}; f))))}
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, r, px, py, +ok, +eq} Pc.Live{+u, +e}:
      Mg.Is.bc{m, a, b, c, X, Y, f, r, is_shut_go(N, no, n, w, b, X, px, Pc.Live{b, {==}}), is_shut_go(N, no, n, w, c, Y, py, Pc.Live{c, {==}}), has_shut(N, n, a, ok),
        Equal.trans(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), Mg.Made2(Shuts(N), Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(N, Mg.Knd(_), m, a, X, Y) == Mg.Made2(Shuts(N), Mg.Knd(_), m, a, X, Y) : Bk.Term}; Rn.made_two(Mg.Knd(u), N, Shuts(N), m, a, X, Y, get_shut(N, n, a, ok))))}
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, px, py, pz, +eq} Pc.Live{+u, +e}:
      Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, is_shut_go(N, no, n, w, a, X, px, Pc.Live{a, {==}}), is_shut_go(N, no, n, w, b, Y, py, Pc.Live{b, {==}}), is_shut_go(N, no, n, w, c, Z, pz, Pc.Live{c, {==}}),
        eq}
    case Mg.Is.labs{+ls, f, ok, p, eq} _:
      Mg.Is.labs{ls, f, ok, labs_shut(N, n, w, S.Ref.at(t), ls, p), eq}

def is_shut(-N: Mg.Names, +no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>) -> Mg.Is<Shuts(N), w, t, T>:
  is_shut_go(N, no, Pc.split(N, no), w, t, T, p, Pc.Live{t, {==}})
