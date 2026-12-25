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
import ../../../Compiler/shared/wasm/half.bend as H
import ../../../Compiler/shared/wasm/host.bend as Ho
import ./read_def.bend as Rd

import ./read_rules.bend as Ru


# A new store
# ===========

def new_is(-T: Data, d: Nat, +x: T) -> {Array.new(T, d, x) == Ar.arr(T, Ar.Fill(T, d, x)) : Array<T>}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %new_is(T, p, x) : {ANode{Array.new(T, p, x), Array.new(T, p, x)} == ANode{_, _} : Array<T>}
      {==}

def fill_full(-T: Data, d: Nat, +x: T) -> P.Full(T, d, Ar.Fill(T, d, x)):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{fill_full(T, p, x), fill_full(T, p, x)}

# the finder of the book is not as small as that of a check
def mask_no(b: Nat, h: {Nat.is_le(b, 24n) == True{} : Bool}, hs: {Nat.is_eq(b, 12n) == False{} : Bool}) -> {U32.is_eq(U32.sub(U32.shln(1, b), 1), S.Mask.small()) == False{} : Bool}:
  match b:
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
      K.ff({U32.is_eq(U32.sub(U32.shln(1, 12n), 1), S.Mask.small()) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hs))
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
    case 24n:
      {==}
    case 25n+j:
      K.ff({U32.is_eq(U32.sub(U32.shln(1, 25n+j), 1), S.Mask.small()) == False{} : Bool}, h)

def shln_pow(d: Nat) -> {U32.shln(1, d) == U.U(P.Pow(d)) : U32}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(U32, U32.shl(U32.shln(1, p)), U32.shl(U.U(P.Pow(p))), U.U(Nat.double(P.Pow(p))), Equal.cong(U32, U32, z => U32.shl(z), U32.shln(1, p), U.U(P.Pow(p)), shln_pow(p)), P.shl_u(P.Pow(p)))

# the steps of a store of this size
def steps_fit(+d: Nat, h: {Nat.is_le(d, 24n) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n, U32.to_nat(U32.sub(U32.shln(1, d), 1))), P.Pow(d)) == True{} : Bool}:
  %Equal.sym(U32, U32.shln(1, d), U.U(P.Pow(d)), shln_pow(d)) : {Nat.is_le(Nat.add(1n, U32.to_nat(U32.sub(_, 1))), P.Pow(d)) == True{} : Bool}
  Fz.fill_room.if(False{}, 1n, P.Pow(d), K.lt.le(0n, P.Pow(d), P.pow_pos(d)), T.pow_fits(d, h))

def M0(+rows: Nat, +book: Nat, +names: Nat, left: U32) -> St.M:
  St.M{Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0}), Ar.Fill(S.Head, book, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Ar.Fill(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0}), 1, 1, 0, left, St.World{Ar.Fill(S.Head, C.Places.of(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0}), Ar.Fill(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), Ar.Fill(U32, 1n+names, 0), Ar.Fill(U32, 1n+names, 0), 0, 0, 0, False{}}}

def begun_is(+rows: Nat, +book: Nat, +names: Nat, +left: U32) -> {C.St.new(rows, book, names, left) == St.st(M0(rows, book, names, left)) : S.St}:
  %Equal.sym(Array<S.Row>, Array.new(S.Row, rows, S.Row{0, 0, 0, 0, 0}), Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), new_is(S.Row, rows, S.Row{0, 0, 0, 0, 0})) : {S.St{_, Array.new(S.Head, book, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0}), 1, 1, 0, left, S.World{Array.new(S.Head, C.Places.of(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, False{}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Head>, Array.new(S.Head, book, S.Head{0, 0}), Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), new_is(S.Head, book, S.Head{0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), _, U32.sub(U32.shln(1, book), 1), Array.new(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0}), 1, 1, 0, left, S.World{Array.new(S.Head, C.Places.of(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, False{}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Weak>, Array.new(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0}), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0})), new_is(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), _, 1, 1, 0, left, S.World{Array.new(S.Head, C.Places.of(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, False{}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Head>, Array.new(S.Head, C.Places.of(rows, 20n), S.Head{0, 0}), Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.of(rows, 20n), S.Head{0, 0})), new_is(S.Head, C.Places.of(rows, 20n), S.Head{0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0})), 1, 1, 0, left, S.World{_, U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, False{}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Def>, Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Ar.arr(S.Def, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0})), new_is(S.Def, names, S.Def{0, 0, 0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0})), 1, 1, 0, left, S.World{Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.of(rows, 20n), S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), _, Array.new(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, False{}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Same>, Array.new(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), Ar.arr(S.Same, Ar.Fill(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0})), new_is(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0})), 1, 1, 0, left, S.World{Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.of(rows, 20n), S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Def, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0})), _, Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, False{}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<U32>, Array.new(U32, 1n+names, 0), Ar.arr(U32, Ar.Fill(U32, 1n+names, 0)), new_is(U32, 1n+names, 0)) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0})), 1, 1, 0, left, S.World{Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.of(rows, 20n), S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Def, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0})), Ar.arr(S.Same, Ar.Fill(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0})), _, _, 0, 0, 0, False{}}} == St.st(M0(rows, book, names, left)) : S.St}
  {==}

def names0() -> St.NamesOk<Rr.N0()>:
  St.NamesOk{Nil{}, Nil{}, {==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Unit{}}}}}}}}}}}}, {==}}

def defs0(n: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Ar.Tree<S.Def>, +a: Ar.All<S.Def, x => {x == S.Def{0, 0, 0, 0} : S.Def}, t>) -> St.DefsOk(N, ds, w, t, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{St.DefOk.none{P.at_all(S.Def, x => {x == S.Def{0, 0, 0, 0} : S.Def}, t, U.U(p), a)}, defs0(p, N, ds, w, t, a)}

def ok0(
  +rows: Nat, +book: Nat, +names: Nat, +left: U32, +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool},
  hn: {Nat.is_le(names, 24n) == True{} : Bool}, h4: {Nat.is_le(12n, P.Pow(names)) == True{} : Bool}, hl: {Nat.is_le(Nat.add(1n, U32.to_nat(left)), P.Pow(rows)) == True{} : Bool}
) -> St.Ok<Rr.Cx(Rr.N0(), Nil{}, rows), Nil{}, M0(rows, book, names, left)>:
  +m = {M0(rows, book, names, left) : St.M}
  +ms = mask_no(book, hb, hs)
  +fr = fill_full(S.Row, rows, S.Row{0, 0, 0, 0, 0})
  +zh = Ar.new_all(S.Head, h => {h == S.Head{0, 0} : S.Head}, book, S.Head{0, 0}, {==})
  +zb = Ar.new_all(S.Head, h => {h == S.Head{0, 0} : S.Head}, C.Places.of(rows, 20n), S.Head{0, 0}, {==})
  +zw = Ar.new_all(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, C.Places.of(rows, 20n), S.Weak{0, 0, 0}, {==})
  +zs = Ar.new_all(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}, {==})
  St.Ok{names0(), Mg.Ext.same{{==}}, rows, St.Room{hr, {==}}, fr, St.Rows.Held{Nil{}, {==}, Unit{}}, {==}, hl,
    Fz.heads_zero(False{}, Nil{}, 1, {==}, Ar.Fill(S.Head, book, S.Head{0, 0}), zh), Fz.weaks_zero(Rr.N0(), Nil{}, Nil{}, 1, {==}, m, Ar.Fill(S.Weak, C.Places.of(rows, 20n), S.Weak{0, 0, 0}), zw), {==},
    (%Equal.sym(Bool, U32.is_eq(U32.sub(U32.shln(1, book), 1), S.Mask.small()), False{}, ms) : {Bool.or(Bool.not(_), St.Lt(1, 4294967290)) == True{} : Bool}; {==}),
    (%Equal.sym(Bool, U32.is_eq(U32.sub(U32.shln(1, book), 1), S.Mask.small()), False{}, ms) : {Bool.or(Bool.not(_), False{}) == True{} : Bool}; {==}),
    St.Based.read{{==}, fr, {==}, zw, zs, zb},
    St.WorldOk{Fz.heads_zero(False{}, Nil{}, 1, {==}, Ar.Fill(S.Head, C.Places.of(rows, 20n), S.Head{0, 0}), zb), names, fill_full(S.Def, names, S.Def{0, 0, 0, 0}), hn, h4,
      defs0(P.Pow(names), Rr.N0(), Nil{}, Nil{}, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0}), Ar.new_all(S.Def, h => {h == S.Def{0, 0, 0, 0} : S.Def}, names, S.Def{0, 0, 0, 0}, {==})),
      Fz.sames_zero(Rr.N0(), Nil{}, Nil{}, 1, {==}, m, Ar.Fill(S.Same, C.Places.of(rows, 16n), S.Same{0, 0, 0, 0}), zs)}}
