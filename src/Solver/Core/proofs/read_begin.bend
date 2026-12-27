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
import ./rows_base.bend as Rs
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
import ./store_raw.bend as Rw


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

def M0x(+rows: Nat, +book: Nat, +names: Nat, left: U32, wk: Ar.Tree<S.Weak>, sm: Ar.Tree<S.Same>) -> St.M:
  St.M{Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0}), Ar.Fill(S.Head, book, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), wk, 1, 1, 0, left, St.World{Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0}), sm, Ar.Fill(U32, 1n+names, 0), Ar.Fill(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}

# the arrays of facts are left whole only here: a check of a closed array of 2^21 cells would read them all
def M0(+rows: Nat, +book: Nat, +names: Nat, left: U32) -> St.M:
  M0x(rows, book, names, left, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0}), Ar.Fill(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}))

def begun_is(+rows: Nat, +book: Nat, +names: Nat, +left: U32) -> {C.St.new(rows, book, names, left) == St.st(M0(rows, book, names, left)) : S.St}:
  %Equal.sym(Array<S.Row>, Array.new(S.Row, rows, S.Row{0, 0, 0, 0, 0}), Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), new_is(S.Row, rows, S.Row{0, 0, 0, 0, 0})) : {S.St{_, left, S.Stay{Array.new(S.Head, book, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0}), 1, 1, 0, S.World{Array.new(S.Head, C.Places.near(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Head>, Array.new(S.Head, book, S.Head{0, 0}), Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), new_is(S.Head, book, S.Head{0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), left, S.Stay{_, U32.sub(U32.shln(1, book), 1), Array.new(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0}), 1, 1, 0, S.World{Array.new(S.Head, C.Places.near(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Weak>, Array.new(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0}), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})), new_is(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), left, S.Stay{Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), _, 1, 1, 0, S.World{Array.new(S.Head, C.Places.near(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Head>, Array.new(S.Head, C.Places.near(rows, 20n), S.Head{0, 0}), Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})), new_is(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), left, S.Stay{Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})), 1, 1, 0, S.World{_, U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Array.new(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Def>, Array.new(S.Def, names, S.Def{0, 0, 0, 0}), Ar.arr(S.Def, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0})), new_is(S.Def, names, S.Def{0, 0, 0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), left, S.Stay{Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})), 1, 1, 0, S.World{Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), _, Array.new(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<S.Same>, Array.new(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), Ar.arr(S.Same, Ar.Fill(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0})), new_is(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0})) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), left, S.Stay{Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})), 1, 1, 0, S.World{Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Def, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0})), _, Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0), 0, 0, 0, 0, 0, False{}}}} == St.st(M0(rows, book, names, left)) : S.St}
  %Equal.sym(Array<U32>, Array.new(U32, 1n+names, 0), Ar.arr(U32, Ar.Fill(U32, 1n+names, 0)), new_is(U32, 1n+names, 0)) : {S.St{Ar.arr(S.Row, Ar.Fill(S.Row, rows, S.Row{0, 0, 0, 0, 0})), left, S.Stay{Ar.arr(S.Head, Ar.Fill(S.Head, book, S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Weak, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})), 1, 1, 0, S.World{Ar.arr(S.Head, Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0})), U32.sub(U32.shln(1, book), 1), Ar.arr(S.Def, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0})), Ar.arr(S.Same, Ar.Fill(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0})), _, _, 0, 0, 0, 0, 0, False{}}}} == St.st(M0(rows, book, names, left)) : S.St}
  {==}

def names0() -> St.NamesOk<Rr.N0()>:
  St.NamesOk{Nil{}, Nil{}, {==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Ar.Both{{==}, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}, {==}}

def defs0(n: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Ar.Tree<S.Def>, +a: Ar.All<S.Def, x => {x == S.Def{0, 0, 0, 0} : S.Def}, t>) -> St.DefsOk(N, ds, w, t, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{St.DefOk.none{P.at_all(S.Def, x => {x == S.Def{0, 0, 0, 0} : S.Def}, t, U.U(p), a)}, defs0(p, N, ds, w, t, a)}

def min_same(+n: Nat) -> {Nat.min(n, n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(p, p), p, min_same(p))

# the tables of facts have their own size, whatever the store
def fixed_n(+r: Nat, +n: Nat) -> {C.Places.fixed(r, n) == n : Nat}:
  match r n:
    case 0n _:
      min_same(n)
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(Nat.max(a, b), b), b, fixed_n(a, b))

def weaks0(-m: St.M, +rows: Nat) -> St.Weaks<Rr.N0(), Nil{}, Nil{}, 1, m, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0})>:
  +z = {S.Weak{0, 0, 0} : S.Weak}
  +xs = Ar.Fill(S.Weak, 20n, z)
  St.Weaks{xs, xs, Equal.cong(Nat, Ar.Tree<S.Weak>, d => Ar.Fill(S.Weak, d, z), C.Places.fixed(rows, 21n), 21n, fixed_n(rows, 21n)),
    P.full_size(S.Weak, 20n, xs, fill_full(S.Weak, 20n, z)), P.full_size(S.Weak, 20n, xs, fill_full(S.Weak, 20n, z)),
    Fz.weaks_zero(Rr.N0(), Nil{}, Nil{}, 1, {==}, m, xs, Ar.new_all(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, 20n, z, {==})),
    Fz.factws_zero(Rr.N0(), Nil{}, Nil{}, xs, Ar.new_all(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, 20n, z, {==}))}

def sames0(-m: St.M, +rows: Nat, -x: St.World, ex: {St.World.same(x) == Ar.Fill(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}) : Ar.Tree<S.Same>}, fo: St.Facts<Nil{}, x>) -> St.Sames<Rr.N0(), Nil{}, Nil{}, 1, m, x>:
  +z = {S.Same{0, 0, 0, 0} : S.Same}
  +xs = Ar.Fill(S.Same, 19n, z)
  St.Sames{xs, xs, Equal.trans(Ar.Tree<S.Same>, St.World.same(x), Ar.Fill(S.Same, C.Places.fixed(rows, 20n), z), Ar.Node{xs, xs}, ex, Equal.cong(Nat, Ar.Tree<S.Same>, d => Ar.Fill(S.Same, d, z), C.Places.fixed(rows, 20n), 20n, fixed_n(rows, 20n))),
    P.full_size(S.Same, 19n, xs, fill_full(S.Same, 19n, z)), P.full_size(S.Same, 19n, xs, fill_full(S.Same, 19n, z)),
    Fz.sames_zero(Rr.N0(), Nil{}, Nil{}, 1, {==}, m, xs, Ar.new_all(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, 19n, z, {==})),
    Fz.factss_zero(Rr.N0(), Nil{}, Nil{}, xs, Ar.new_all(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, 19n, z, {==})), fo}

def ok0(
  +rows: Nat, +book: Nat, +names: Nat, +left: U32, +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool},
  hn: {Nat.is_le(names, 24n) == True{} : Bool}, h4: {Nat.is_le(26n, P.Pow(names)) == True{} : Bool}, hl: {Nat.is_le(Nat.add(1n, U32.to_nat(left)), P.Pow(rows)) == True{} : Bool}
) -> St.Ok<Rr.Cx(Rr.N0(), Nil{}, rows), Nil{}, M0(rows, book, names, left)>:
  +m = {M0(rows, book, names, left) : St.M}
  +ms = mask_no(book, hb, hs)
  +fr = fill_full(S.Row, rows, S.Row{0, 0, 0, 0, 0})
  +zh = Ar.new_all(S.Head, h => {h == S.Head{0, 0} : S.Head}, book, S.Head{0, 0}, {==})
  +zb = Ar.new_all(S.Head, h => {h == S.Head{0, 0} : S.Head}, C.Places.near(rows, 20n), S.Head{0, 0}, {==})
  +zw = Ar.new_all(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0}, {==})
  +zs = Ar.new_all(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}, {==})
  St.Ok{names0(), Mg.Ext.same{{==}}, rows, St.Room{hr, {==}}, fr, St.Rows.Held{Nil{}, {==}, Unit{}}, {==}, hl,
    Fz.heads_zero(False{}, Nil{}, 1, {==}, Ar.Fill(S.Head, book, S.Head{0, 0}), zh), weaks0(m, rows), {==},
    (%Equal.sym(Bool, U32.is_eq(U32.sub(U32.shln(1, book), 1), S.Mask.small()), False{}, ms) : {Bool.or(Bool.not(_), St.Lt(1, 4294967290)) == True{} : Bool}; {==}),
    (%Equal.sym(Bool, U32.is_eq(U32.sub(U32.shln(1, book), 1), S.Mask.small()), False{}, ms) : {Bool.or(Bool.not(_), False{}) == True{} : Bool}; {==}),
    St.Based.read{{==}, fr, {==}, zw, zs, zb, {==}, {==}, {==}, {==}},
    St.WorldOk{Fz.heads_zero(False{}, Nil{}, 1, {==}, Ar.Fill(S.Head, C.Places.near(rows, 20n), S.Head{0, 0}), zb), names, fill_full(S.Def, names, S.Def{0, 0, 0, 0}), hn, h4,
      defs0(P.Pow(names), Rr.N0(), Nil{}, Nil{}, Ar.Fill(S.Def, names, S.Def{0, 0, 0, 0}), Ar.new_all(S.Def, h => {h == S.Def{0, 0, 0, 0} : S.Def}, names, S.Def{0, 0, 0, 0}, {==})),
      sames0(m, rows, St.M.w(m), {==}, St.Facts.off{{==}}), {==}}}
# The first terms
# ---------------

def Lacks(w: Mg.Rows, +m: U32, +a: U32, +b: U32) -> Bool:
  match w:
    case Nil{}:
      True{}
    case Con{Mg.Ent{_, m2, a2, b2, c2}, rest}:
      Bool.and(Bool.not(Bool.and(U32.is_eq(m2, m), Bool.and(U32.is_eq(a2, a), Bool.and(U32.is_eq(b2, b), U32.is_eq(c2, 0))))), Lacks(rest, m, a, b))

def both_not(a: Bool, b: Bool, c: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) -> {Bool.not(Bool.and(a, Bool.and(b, Bool.and(c, True{})))) == False{} : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case False{} _ _:
      Equal.sym(Bool, False{}, True{}, ha)
    case True{} False{} _:
      Equal.sym(Bool, False{}, True{}, hb)
    case True{} True{} False{}:
      Equal.sym(Bool, False{}, True{}, hc)

def lacks_no(-G: Data, -w: Mg.Rows, -i: U32, +m: U32, +a: U32, +b: U32, p: Mg.In<w, Mg.Ent{i, m, a, b, 0}>, +h: {Lacks(w, m, a, b) == True{} : Bool}) -> G:
  match p:
    case Mg.In.here{+t, eq}:
      +e = both_not(U32.is_eq(m, m), U32.is_eq(a, a), U32.is_eq(b, b), Q.eq.same(m), Q.eq.same(a), Q.eq.same(b))
      +h2 : {Lacks(Con{Mg.Ent{i, m, a, b, 0}, t}, m, a, b) == True{} : Bool} = (%eq : {Lacks(_, m, a, b) == True{} : Bool}; h)
      K.ff(G, Equal.trans(Bool, False{}, Bool.not(Bool.and(U32.is_eq(m, m), Bool.and(U32.is_eq(a, a), Bool.and(U32.is_eq(b, b), True{})))), True{},
        Equal.sym(Bool, Bool.not(Bool.and(U32.is_eq(m, m), Bool.and(U32.is_eq(a, a), Bool.and(U32.is_eq(b, b), True{})))), False{}, e),
        Mk.and_l(Bool.not(Bool.and(U32.is_eq(m, m), Bool.and(U32.is_eq(a, a), Bool.and(U32.is_eq(b, b), True{})))), Lacks(t, m, a, b), h2)))
    case Mg.In.there{Mg.Ent{+i2, +m2, +a2, +b2, +c2}, +t, p, eq}:
      lacks_no(G, t, i, m, a, b, p,
        Mk.and_r(Bool.not(Bool.and(U32.is_eq(m2, m), Bool.and(U32.is_eq(a2, a), Bool.and(U32.is_eq(b2, b), U32.is_eq(c2, 0))))), Lacks(t, m, a, b), (%eq : {Lacks(_, m, a, b) == True{} : Bool}; h)))

# the rows are W, or no step is left
type Run<-d: Nat, -dn: Nat, -r: S.St & U32, -W: Mg.Rows> is Data:
  Run{
    -w: Mg.Rows, m: St.M, t: U32, e: {r == (St.st(m), t) : S.St & U32}, ok: St.Ok<Rr.Cx(Rr.N0(), Nil{}, d), w, m>, go: St.May<m, {w == W : Mg.Rows}>,
    pl: Rr.Plain(m), fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m)))}

def More(+W: Mg.Rows, m: U32, a: U32, b: U32) -> Mg.Rows:
  Con{Mg.Ent{U.U(1n+St.Nb(W)), m, a, b, 0}, W}

def go_more(-M: Nat, -w: Mg.Rows, -W: Mg.Rows, -w2: Mg.Rows, -m2: St.M, -t: U32, +m: U32, -k: U32, -l: U32, +a: U32, +b: U32, +h: {Lacks(W, m, a, b) == True{} : Bool}, +e: {w == W : Mg.Rows}, g: Rw.Gave<w2, m2, t, m, k, l, a, b, 0>, gr: Rw.Grew<False{}, M, w, w2, m, a, b, 0>) ->
  St.May<m2, {w2 == More(W, m, a, b) : Mg.Rows}>:
  match g gr:
    case Rw.Gave.dead{et, el} _:
      St.May.dead{el}
    case Rw.Gave.yes{nz, in, km, lm, nw} Rw.Grew.same{e2}:
      lacks_no(St.May<m2, {w2 == More(W, m, a, b) : Mg.Rows}>, W, Mg.Idx(t), m, a, b, (%e : Mg.In<_, Mg.Ent{Mg.Idx(t), m, a, b, 0}>; (%e2 : Mg.In<_, Mg.Ent{Mg.Idx(t), m, a, b, 0}>; in)), h)
    case Rw.Gave.yes{nz, in, km, lm, nw} Rw.Grew.more{+i, e2, ep, nk}:
      +ni : {Mg.Ref.is_new(i) == False{} : Bool} = Rs.not_true(Mg.Ref.is_new(i), nk)
      +ei : {i == U.U(1n+St.Nb(w)) : U32} = (%ni : {i == St.Place(M, _, w) : U32}; ep)
      St.May.yes{(%e : {w2 == More(_, m, a, b) : Mg.Rows}; %ei : {w2 == Con{Mg.Ent{_, m, a, b, 0}, w} : Mg.Rows}; e2)}

def go_next(-w: Mg.Rows, -m1: St.M, -W: Mg.Rows, -w2: Mg.Rows, -m2: St.M, -t: U32, +m: U32, -k: U32, -l: U32, +a: U32, +b: U32, +h: {Lacks(W, m, a, b) == True{} : Bool}, la: St.Later<w, m1, w2, m2>, go: St.May<m1, {w == W : Mg.Rows}>, g: Rw.Gave<w2, m2, t, m, k, l, a, b, 0>, gr: Rw.Grew<False{}, St.Mark(m1), w, w2, m, a, b, 0>) ->
  St.May<m2, {w2 == More(W, m, a, b) : Mg.Rows}>:
  match go:
    case St.May.dead{e}:
      Si.may(w, m1, w2, m2, {w2 == More(W, m, a, b) : Mg.Rows}, la, St.May.dead{e})
    case St.May.yes{e}:
      go_more(St.Mark(m1), w, W, w2, m2, t, m, k, l, a, b, h, e, g, gr)

def later_plain(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, pl: Rr.Plain(m)) -> Rr.Plain(m2):
  match la:
    case St.Later{x, dd, em, eo, ed}:
      %Equal.sym(Ar.Tree<S.Def>, St.World.defs(St.M.w(m2)), St.World.defs(St.M.w(m)), ed) : Ar.All<S.Def, x => {Rr.Def.rule(x) == 0 : U32}, _>
      pl

def later_full(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -dn: Nat, la: St.Later<w, m, w2, m2>, fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m)))) -> P.Full(S.Def, dn, St.World.defs(St.M.w(m2))):
  match la:
    case St.Later{x, dd, em, eo, ed}:
      %Equal.sym(Ar.Tree<S.Def>, St.World.defs(St.M.w(m2)), St.World.defs(St.M.w(m)), ed) : P.Full(S.Def, dn, _)
      fd

def next_raw(
  -d: Nat, -dn: Nat, -W: Mg.Rows, -w: Mg.Rows, -m1: St.M, go: St.May<m1, {w == W : Mg.Rows}>, pl: Rr.Plain(m1), fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m1))), -r: S.St & U32, +m: U32, -k: U32, +a: U32, +b: U32,
  h: {Lacks(W, m, a, b) == True{} : Bool}, q: Rw.Raw<Rr.Cx(Rr.N0(), Nil{}, d), w, m1, r, m, k, 0, a, b, 0>
) -> Run<d, dn, r, More(W, m, a, b)>:
  match q:
    case Rw.Raw{w2, +m2, +t, e, ok, +la, ol, g, gr}:
      Run{w2, m2, t, e, ok, go_next(w, m1, W, w2, m2, t, m, k, 0, a, b, h, la, go, g, gr), later_plain(w, m1, w2, m2, la, pl), later_full(w, m1, w2, m2, dn, la, fd)}

def next(
  -d: Nat, -dn: Nat, -r: S.St & U32, -W: Mg.Rows, u: Run<d, dn, r, W>, +k: U32, +q: U32, +a: U32, +b: U32, hq: {S.Mask.keep(q) == q : U32}, fk: {B.Fits(5n, k) == True{} : Bool},
  hn: {Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, 0)))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}, h: {Lacks(W, B.Mask.of(q, 0, k), a, b) == True{} : Bool}
) -> Run<d, dn, C.Mk.next(r, k, q, a, b), More(W, B.Mask.of(q, 0, k), a, b)>:
  match u:
    case Run{w, +m, t, e, ok, go, pl, fd}:
      %Equal.sym(S.St & U32, r, (St.st(m), t), e) : Run<d, dn, C.Mk.next(_, k, q, a, b), More(W, B.Mask.of(q, 0, k), a, b)>
      next_raw(d, dn, W, w, m, go, pl, fd, S.Mk(St.st(m), k, q, a, b, 0, 0), B.Mask.of(q, 0, k), k, a, b, h, Rw.raw(Rr.Cx(Rr.N0(), Nil{}, d), w, m, ok, q, a, b, 0, k, 0, hq, fk, {==}, hn, hk))
# The six of them
# ---------------

def W6() -> Mg.Rows:
  Con{Mg.Ent{6, B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0}, Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}}

def firsts() -> Rr.Firsts<Rr.N0(), W6()>:
  Rr.Firsts{
    Mg.Is.a{B.Mask.of(0, 0, 19), S.Q1(), 0, 0, Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}, {==}, Mg.Rowed{Mg.In.there{Mg.Ent{6, B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0}, Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}, Mg.In.there{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}, Mg.In.there{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}, Mg.In.there{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}, Mg.In.there{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}, Mg.In.here{Nil{}, {==}}, {==}}, {==}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, {==}},
    Mg.Is.a{B.Mask.of(0, 0, 19), S.Q2(), 0, 0, Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}, {==}, Mg.Rowed{Mg.In.there{Mg.Ent{6, B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0}, Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}, Mg.In.there{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}, Mg.In.there{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}, Mg.In.there{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}, Mg.In.here{Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}, {==}}, {==}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, {==}},
    Mg.Is.labs{Th.Names.quans(), {==}, {==}, Mg.Labs.more{B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0, [Mg.Names.get(Rr.N0(), 2), Mg.Names.get(Rr.N0(), 3)], Mg.In.there{Mg.Ent{6, B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0}, Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}, Mg.In.here{Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}, {==}}, {==}}, {==}, {==}, {==}, Mg.Labs.more{B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0, [Mg.Names.get(Rr.N0(), 3)], Mg.In.there{Mg.Ent{6, B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0}, Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}, Mg.In.there{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}, Mg.In.here{Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, Mg.Labs.more{B.Mask.of(0, 0, 24), 3, 0, 0, [], Mg.In.there{Mg.Ent{6, B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0}, Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}, Mg.In.there{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}, Mg.In.there{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}, Mg.In.here{Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}, {==}}, {==}}, {==}}, {==}}, {==}, {==}, {==}, Mg.Labs.none{{==}, {==}}, {==}}, {==}}, {==}}, {==}},
    Mg.Is.ab{B.Mask.of(1, 0, 13), S.Lab.zero(), S.Lab.unit(), 0, Bk.Term.Lab{Mg.Names.get(Rr.N0(), 6)}, Bk.Term.Lab{Mg.Names.get(Rr.N0(), 4)}, {==}, Mg.Rowed{Mg.In.here{Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}, {==}}, {==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, Mg.Is.leaf{{==}, {==}, {==}, {==}}, {==}, {==}}}

def firsts_run(
  +rows: Nat, +book: Nat, +names: Nat, +left: U32, +wk: Ar.Tree<S.Weak>, +sm: Ar.Tree<S.Same>, ok: St.Ok<Rr.Cx(Rr.N0(), Nil{}, rows), Nil{}, M0x(rows, book, names, left, wk, sm)>, pl: Rr.Plain(M0x(rows, book, names, left, wk, sm)), fd: P.Full(S.Def, names, St.World.defs(St.M.w(M0x(rows, book, names, left, wk, sm))))
) -> Run<rows, names, C.St.first(St.st(M0x(rows, book, names, left, wk, sm))), W6()>:
  next(rows, names, C.Mk.next(C.Mk.next(C.Mk.next(C.Mk.next(C.Mk.next((St.st(M0x(rows, book, names, left, wk, sm)), 0), 19, 0, S.Q1(), 0), 19, 0, S.Q2(), 0), 24, 0, 3, 0), 24, 0, 2, S.Ref.leaf(24, 3)), 24, 0, 1, S.Ref.leaf(24, 4)), Con{Mg.Ent{5, B.Mask.of(0, 0, 24), 1, S.Ref.leaf(24, 4), 0}, Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}}, next(rows, names, C.Mk.next(C.Mk.next(C.Mk.next(C.Mk.next((St.st(M0x(rows, book, names, left, wk, sm)), 0), 19, 0, S.Q1(), 0), 19, 0, S.Q2(), 0), 24, 0, 3, 0), 24, 0, 2, S.Ref.leaf(24, 3)), Con{Mg.Ent{4, B.Mask.of(0, 0, 24), 2, S.Ref.leaf(24, 3), 0}, Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}}, next(rows, names, C.Mk.next(C.Mk.next(C.Mk.next((St.st(M0x(rows, book, names, left, wk, sm)), 0), 19, 0, S.Q1(), 0), 19, 0, S.Q2(), 0), 24, 0, 3, 0), Con{Mg.Ent{3, B.Mask.of(0, 0, 24), 3, 0, 0}, Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}}, next(rows, names, C.Mk.next(C.Mk.next((St.st(M0x(rows, book, names, left, wk, sm)), 0), 19, 0, S.Q1(), 0), 19, 0, S.Q2(), 0), Con{Mg.Ent{2, B.Mask.of(0, 0, 19), S.Q2(), 0, 0}, Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}}, next(rows, names, C.Mk.next((St.st(M0x(rows, book, names, left, wk, sm)), 0), 19, 0, S.Q1(), 0), Con{Mg.Ent{1, B.Mask.of(0, 0, 19), S.Q1(), 0, 0}, Nil{}}, next(rows, names, (St.st(M0x(rows, book, names, left, wk, sm)), 0), Nil{}, Run{Nil{}, M0x(rows, book, names, left, wk, sm), 0, {==}, ok, St.May.yes{{==}}, pl, fd}, 19, 0, S.Q1(), 0, {==}, {==}, {==}, {==}, {==}), 19, 0, S.Q2(), 0, {==}, {==}, {==}, {==}, {==}), 24, 0, 3, 0, {==}, {==}, {==}, {==}, {==}), 24, 0, 2, S.Ref.leaf(24, 3), {==}, {==}, {==}, {==}, {==}), 24, 0, 1, S.Ref.leaf(24, 4), {==}, {==}, {==}, {==}, {==}), 13, 1, S.Lab.zero(), S.Lab.unit(), {==}, {==}, {==}, {==}, {==})

def run_begun(-d: Nat, -dn: Nat, -r: S.St & U32, u: Run<d, dn, r, W6()>) -> Rr.Begun<d, dn, r>:
  match u:
    case Run{w, m, t, e, ok, St.May.dead{el}, pl, fd}:
      Rr.Begun{w, m, t, e, ok, St.May.dead{el}, pl, fd}
    case Run{w, m, t, e, ok, St.May.yes{ew}, pl, fd}:
      Rr.Begun{w, m, t, e, ok, St.May.yes{(%Equal.sym(Mg.Rows, w, W6(), ew) : Rr.Firsts<Rr.N0(), _>; firsts())}, pl, fd}

def begin(
  +rows: Nat, +book: Nat, +names: Nat, +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool},
  hn: {Nat.is_le(names, 24n) == True{} : Bool}, +h4: {Nat.is_le(5n, names) == True{} : Bool}
) -> Rr.Begun<rows, names, C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1)))>:
  +left = U32.sub(U32.shln(1, rows), 1)
  %Equal.sym(S.St, C.St.new(rows, book, names, left), St.st(M0(rows, book, names, left)), begun_is(rows, book, names, left)) : Rr.Begun<rows, names, C.St.first(_)>
  run_begun(rows, names, C.St.first(St.st(M0(rows, book, names, left))),
    firsts_run(rows, book, names, left, Ar.Fill(S.Weak, C.Places.fixed(rows, 21n), S.Weak{0, 0, 0}), Ar.Fill(S.Same, C.Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), ok0(rows, book, names, left, hr, hb, hs, hn, K.le.trans(26n, P.Pow(5n), P.Pow(names), {==}, Sk.pow_le(5n, names, h4)), steps_fit(rows, hr)),
      Ar.new_all(S.Def, x => {Rr.Def.rule(x) == 0 : U32}, names, S.Def{0, 0, 0, 0}, {==}), fill_full(S.Def, names, S.Def{0, 0, 0, 0})))
