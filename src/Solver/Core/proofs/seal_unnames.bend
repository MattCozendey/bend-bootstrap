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

import ./seal_names.bend as Sn

# The mark taken away again
# =========================
#
# The names N and the names with the mark (Sn.Shuts) have the same names and cuts past the first one, so what a term means
# under the marked names it means under N


def has_unshut(-N: Mg.Names, s: Pc.Split<N>, -x: U32, h: {Mg.Names.has(Sn.Shuts(N), x) == True{} : Bool}) -> {Mg.Names.has(N, x) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Mg.Name, N), List.length(&2, Mg.Name, Sn.Shuts(N)), Sn.len_shut(N, s)) : {Bool.and(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), _)) == True{} : Bool}
  h

def leaf_ok_unshut(k: Nat, -N: Mg.Names, n: Pc.Split<N>, +t: U32, +ok: {Mg.Leaf.ok(Sn.Shuts(N), k, t) == True{} : Bool}) -> {Mg.Leaf.ok(N, k, t) == True{} : Bool}:
  match k:
    case 0n:
      ok
    case 1n:
      ok
    case 2n:
      ok
    case 3n:
      Rn.and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t))), ok),
        Rn.and_both(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t))), ok)),
          has_unshut(N, n, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t))), ok)))))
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
      Rn.and_both(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), Mk.and_l(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t))), ok),
        Rn.and_both(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_l(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t))), ok)),
          has_unshut(N, n, S.Ref.at(t), Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(Sn.Shuts(N), S.Ref.at(t))), ok)))))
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

def leaf_unopen(k: Nat, -N: Mg.Names, s: Pc.Split<N>, +t: U32, ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}, cu: {Mg.Leaf.cut(Sn.Shuts(N), k, t) == False{} : Bool}) -> {Mg.Leaf.cut(N, k, t) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      +x = S.Ref.at(t)
      Equal.trans(Bool, Mg.Names.cut(N, x), Mg.Names.cut(Sn.Shuts(N), x), False{}, Equal.sym(Bool, Mg.Names.cut(Sn.Shuts(N), x), Mg.Names.cut(N, x),
        Sn.cut_shut(N, s, x, Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, x), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, x)), ok)))), cu)
    case 4n+j:
      {==}

def leaf_unshut(-N: Mg.Names, +n: Pc.Split<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, f: {Mg.Form(Mg.Knd(t)) == 0n : Nat}, +ok: {Mg.Leaf.ok(Sn.Shuts(N), Mg.Knd(t), t) == True{} : Bool}, eq: {T == Mg.Leaf(Sn.Shuts(N), Mg.Knd(t), S.Ref.at(t)) : Bk.Term}, cu: {Mg.Leaf.cut(Sn.Shuts(N), Mg.Knd(t), t) == False{} : Bool}) -> Mg.Is<N, w, t, T>:
  +okn = leaf_ok_unshut(Mg.Knd(t), N, n, t, ok)
  Mg.Is.leaf{f, okn, Equal.trans(Bk.Term, T, Mg.Leaf(Sn.Shuts(N), Mg.Knd(t), S.Ref.at(t)), Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq,
    Equal.sym(Bk.Term, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), Mg.Leaf(Sn.Shuts(N), Mg.Knd(t), S.Ref.at(t)), Sn.leaf_is_shut(Mg.Knd(t), N, n, t, okn))), leaf_unopen(Mg.Knd(t), N, n, t, okn, cu)}

def labs_unshut(-N: Mg.Names, +n: Pc.Split<N>, -w: Mg.Rows, -t: U32, -ls: List<&2, Mg.Name>, p: Mg.Labs<Sn.Shuts(N), w, t, ls>) -> Mg.Labs<N, w, t, ls>:
  match p:
    case Mg.Labs.none{ex, eq}:
      Mg.Labs.none{ex, eq}
    case Mg.Labs.more{m, +a, +b, c, +js, in, km, +na, ne, p, eq}:
      +hn = has_unshut(N, n, a, na)
      Mg.Labs.more{m, a, b, c, js, in, km, hn, ne, labs_unshut(N, n, w, S.Ref.at(b), js, p),
        (%Sn.get_shut(N, n, a, hn) : {ls == Con{_, js} : List<&2, Mg.Name>}; eq)}

def made1(k: Nat, -N: Mg.Names, +no: St.NamesOk<N>, +n: Pc.Split<N>, -m: U32, -a: U32, -X: Bk.Term) -> {Mg.Made1(Sn.Shuts(N), k, m, a, X) == Mg.Made1(N, k, m, a, X) : Bk.Term}:
  Equal.sym(Bk.Term, Mg.Made1(N, k, m, a, X), Mg.Made1(Sn.Shuts(N), k, m, a, X), Rn.made_one(k, N, Sn.Shuts(N), m, a, X, Sn.get_shut(N, n, 5, Rn.has_5(N, no)), Sn.get_shut(N, n, 4, Rn.has_4(N, no))))

def is_unshut_go(-N: Mg.Names, +no: St.NamesOk<N>, +n: Pc.Split<N>, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: Mg.Is<Sn.Shuts(N), w, t, T>, lt: Pc.Live<t>) -> Mg.Is<N, w, t, T>:
  match p lt:
    case Mg.Is.leaf{f, ok, eq, cu} Pc.Live{+u, +e}:
      %e : Mg.Is<N, w, _, T>
      leaf_unshut(N, n, w, u, T, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 0n : Nat}; f), (%Equal.sym(U32, u, t, e) : {Mg.Leaf.ok(Sn.Shuts(N), Mg.Knd(_), _) == True{} : Bool}; ok),
        (%Equal.sym(U32, u, t, e) : {T == Mg.Leaf(Sn.Shuts(N), Mg.Knd(_), S.Ref.at(_)) : Bk.Term}; eq), (%Equal.sym(U32, u, t, e) : {Mg.Leaf.cut(Sn.Shuts(N), Mg.Knd(_), _) == False{} : Bool}; cu))
    case Mg.Is.a{+m, +a, +b, +c, +X, f, r, px, +eq} Pc.Live{+u, +e}:
      Mg.Is.a{m, a, b, c, X, f, r, is_unshut_go(N, no, n, w, a, X, px, Pc.Live{a, {==}}),
        Equal.trans(Bk.Term, T, Mg.Made1(Sn.Shuts(N), Mg.Knd(t), m, a, X), Mg.Made1(N, Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(Sn.Shuts(N), Mg.Knd(_), m, a, X) == Mg.Made1(N, Mg.Knd(_), m, a, X) : Bk.Term}; made1(Mg.Knd(u), N, no, n, m, a, X)))}
    case Mg.Is.b{+m, +a, +b, +c, +X, f, r, px, ok, +eq} Pc.Live{+u, +e}:
      Mg.Is.b{m, a, b, c, X, f, r, is_unshut_go(N, no, n, w, b, X, px, Pc.Live{b, {==}}), ok,
        Equal.trans(Bk.Term, T, Mg.Made1(Sn.Shuts(N), Mg.Knd(t), m, a, X), Mg.Made1(N, Mg.Knd(t), m, a, X), eq, (%e : {Mg.Made1(Sn.Shuts(N), Mg.Knd(_), m, a, X) == Mg.Made1(N, Mg.Knd(_), m, a, X) : Bk.Term}; made1(Mg.Knd(u), N, no, n, m, a, X)))}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, +f, r, px, py, ok, +eq} Pc.Live{+u, +e}:
      Mg.Is.ab{m, a, b, c, X, Y, f, r, is_unshut_go(N, no, n, w, a, X, px, Pc.Live{a, {==}}), is_unshut_go(N, no, n, w, b, Y, py, Pc.Live{b, {==}}), ok,
        Equal.trans(Bk.Term, T, Mg.Made2(Sn.Shuts(N), Mg.Knd(t), m, a, X, Y), Mg.Made2(N, Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(Sn.Shuts(N), Mg.Knd(_), m, a, X, Y) == Mg.Made2(N, Mg.Knd(_), m, a, X, Y) : Bk.Term};
          Equal.sym(Bk.Term, Mg.Made2(N, Mg.Knd(u), m, a, X, Y), Mg.Made2(Sn.Shuts(N), Mg.Knd(u), m, a, X, Y), Rn.made_ab(Mg.Knd(u), N, Sn.Shuts(N), m, a, X, Y, (%Equal.sym(U32, u, t, e) : {Mg.Form(Mg.Knd(_)) == 3n : Nat}; f)))))}
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, r, px, py, +ok, +eq} Pc.Live{+u, +e}:
      +hn = has_unshut(N, n, a, ok)
      Mg.Is.bc{m, a, b, c, X, Y, f, r, is_unshut_go(N, no, n, w, b, X, px, Pc.Live{b, {==}}), is_unshut_go(N, no, n, w, c, Y, py, Pc.Live{c, {==}}), hn,
        Equal.trans(Bk.Term, T, Mg.Made2(Sn.Shuts(N), Mg.Knd(t), m, a, X, Y), Mg.Made2(N, Mg.Knd(t), m, a, X, Y), eq, (%e : {Mg.Made2(Sn.Shuts(N), Mg.Knd(_), m, a, X, Y) == Mg.Made2(N, Mg.Knd(_), m, a, X, Y) : Bk.Term};
          Equal.sym(Bk.Term, Mg.Made2(N, Mg.Knd(u), m, a, X, Y), Mg.Made2(Sn.Shuts(N), Mg.Knd(u), m, a, X, Y), Rn.made_two(Mg.Knd(u), N, Sn.Shuts(N), m, a, X, Y, Sn.get_shut(N, n, a, hn)))))}
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, px, py, pz, +eq} Pc.Live{+u, +e}:
      Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, is_unshut_go(N, no, n, w, a, X, px, Pc.Live{a, {==}}), is_unshut_go(N, no, n, w, b, Y, py, Pc.Live{b, {==}}), is_unshut_go(N, no, n, w, c, Z, pz, Pc.Live{c, {==}}),
        eq}
    case Mg.Is.labs{+ls, f, ok, p, eq} _:
      Mg.Is.labs{ls, f, ok, labs_unshut(N, n, w, S.Ref.at(t), ls, p), eq}

# what a term means under the names with the mark, it means under the names
def is_unshut(-N: Mg.Names, +no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<Sn.Shuts(N), w, t, T>) -> Mg.Is<N, w, t, T>:
  is_unshut_go(N, no, Pc.split(N, no), w, t, T, p, Pc.Live{t, {==}})
