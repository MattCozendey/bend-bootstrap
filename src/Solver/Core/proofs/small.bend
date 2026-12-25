import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/part_live.bend as Pl
import ../../../Theory/proofs/part_typed.bend as Pt
import ../../../Theory/proofs/weak_names.bend as Wn
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ./impl.bend as I
import ./laws.bend as La
import ./heads.bend as He
import ./small_law.bend as Sm

# The proof of Law.Small and Law.Stands
# =====================================

def Ds() -> Data:
  List<&2, Bk.Def>

# The place of a def
# ------------------

def get_if(b: Bool, -d: Bk.Def, -r: Ds(), -n: Nat, -x: Maybe<&2, Bk.Def>, e: {List.get(&2, Bk.Def, r, n) == x : Maybe<&2, Bk.Def>}) -> {List.get(&2, Bk.Def, D.Defs.keep.if(b, d, r), Pb.rank.if(b, n)) == x : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      e
    case False{}:
      e

# a kept def is the def of the part at its rank
def get_rank(ds: Ds(), i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}) -> {List.get(&2, Bk.Def, D.Defs.keep(ds, ks), Pb.rank(ds, i, ks)) == List.get(&2, Bk.Def, ds, i) : Maybe<&2, Bk.Def>}:
  match ds i:
    case Nil{} +i:
      K.ff({List.get(&2, Bk.Def, D.Defs.keep(Nil{}, ks), Pb.rank(Nil{}, i, ks)) == List.get(&2, Bk.Def, Nil{}, i) : Maybe<&2, Bk.Def>}, ek)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 0n:
      %Equal.sym(Bool, Th.Names.has(ks, n), True{}, ek) : {List.get(&2, Bk.Def, D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), 0n) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 1n++p:
      get_if(Th.Names.has(ks, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks), Pb.rank(rest, p, ks), List.get(&2, Bk.Def, rest, p), get_rank(rest, p, ks, ek))

# its name is in ks
def kept_has(ds: Ds(), i: Nat, +ks: List<&2, Pb.Name()>, ek: {Pb.kept(ds, i, ks) == True{} : Bool}) -> {Th.Names.has(ks, He.Name.at(List.get(&2, Bk.Def, ds, i))) == True{} : Bool}:
  match ds i:
    case Nil{} +i:
      K.ff({Th.Names.has(ks, He.Name.at(List.get(&2, Bk.Def, Nil{}, i))) == True{} : Bool}, ek)
    case Con{Bk.Def{_, _, _, _}, _} 0n:
      ek
    case Con{_, rest} 1n+p:
      kept_has(rest, p, ks, ek)

def cmp_same(n: Nat) -> {Nat.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      cmp_same(p)

def cmp_eq(n: Nat, i: Nat, e: {Nat.cmp(n, i) == EQ{} : Cmp}) -> {n == i : Nat}:
  match n i:
    case 0n 0n:
      {==}
    case 0n 1n++p:
      K.ff({0n == 1n+p : Nat}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, e))
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, e))
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, x => 1n+x, p, q, cmp_eq(p, q, e))

def class_at(m: Maybe<&2, Nat>, +i: Nat, e: {Pb.class(m, i) == EQ{} : Cmp}) -> {m == Some{i} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      K.ff({None{} == Some{i} : Maybe<&2, Nat>}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, e))
    case Some{+n}:
      Equal.cong(Nat, Maybe<&2, Nat>, x => Some{x}, n, i, cmp_eq(n, i, e))

# the first of its name in the part is the first of its name in the book
def index_book(+ds: Ds(), +i: Nat, +ks: List<&2, Pb.Name()>, +k: Pb.Name(), +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  fi: {Lv.Book.index(D.Defs.keep(ds, ks), k) == Some{Pb.rank(ds, i, ks)} : Maybe<&2, Nat>}) -> {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}:
  class_at(Lv.Book.index(ds, k), i,
    Equal.trans(Cmp, Pb.class(Lv.Book.index(ds, k), i), Pb.class(Lv.Book.index(D.Defs.keep(ds, ks), k), Pb.rank(ds, i, ks)), EQ{}, Pb.class_keep(ds, i, ks, k, ek, hk),
      (%Equal.sym(Maybe<&2, Nat>, Lv.Book.index(D.Defs.keep(ds, ks), k), Some{Pb.rank(ds, i, ks)}, fi) : {Pb.class(_, Pb.rank(ds, i, ks)) == EQ{} : Cmp}; cmp_same(Pb.rank(ds, i, ks)))))

# From the part to the book
# -------------------------

# a def that is good in a part is good in the book. The part can lack names that its defs use
def part_fact(+ds: Ds(), +i: Nat, +ks: List<&2, Pb.Name()>, +ek: {Pb.kept(ds, i, ks) == True{} : Bool}, g: I.Good<D.Defs.keep(ds, ks), Pb.rank(ds, i, ks)>) -> I.Good<ds, i>:
  match g:
    case I.Good{k, +T, +v, +o, +at, fi, +pT, +pv, ec, lv}:
      +S = D.Defs.keep(ds, ks)
      +j = Pb.rank(ds, i, ks)
      +n = He.Name.at(List.get(&2, Bk.Def, ds, i))
      +a = {Equal.trans(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), List.get(&2, Bk.Def, S, j), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, S, j), List.get(&2, Bk.Def, ds, i), get_rank(ds, i, ks, ek)), at) : {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}}
      +en = {Equal.cong(Maybe<&2, Bk.Def>, Pb.Name(), m => He.Name.at(m), Some{Bk.Def{k, T, v, o}}, List.get(&2, Bk.Def, ds, i), Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T, v, o}}, a)) : {k == n : Pb.Name()}}
      I.Good{n, T, v, o, (%en : {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; a),
        index_book(ds, i, ks, n, ek, kept_has(ds, i, ks, ek), (%en : {Lv.Book.index(S, _) == Some{j} : Maybe<&2, Nat>}; fi)),
        Pt.typed(S, ds, Pt.Part{ks, {==}}, Nil{}, T, Th.Term.T1(), pT), Pt.typed(S, ds, Pt.Part{ks, {==}}, Nil{}, v, T, pv), ec,
        Equal.trans(Bool, Lv.Def.is_live(ds, i, v), Lv.Def.is_live(S, j, v), True{}, Pl.is_live(ds, i, ks, ek, v, Wn.names(ds, ks, Nil{}, v, T, TD.TypedD.th(S, Nil{}, v, T, pv))), lv)}

def small_good(+S: Ds(), +j: Nat, f: L.Found<S, j>, +ds: Ds(), +i: Nat, s: Sm.Small<S, j, ds, i>) -> L.Good<ds, i>:
  match s:
    case Sm.Small{+ks, +hd, +ek, +ej}:
      La.good_of(ds, i, part_fact(ds, i, ks, ek, (%ej : I.Good<D.Defs.keep(ds, ks), _>; He.fact(S, D.Defs.keep(ds, ks), hd, j, La.found_fact(S, j, f)))))

def Law.Small() -> Sm.Law.Small():
  +S => +j => f => +ds => +i => s => small_good(S, j, f, ds, i, s)

# A book
# ------

def stands_good(+ds: Ds(), +i: Nat, s: Sm.Stands<ds, i>) -> L.Good<ds, i>:
  match s:
    case Sm.Stands{+S, +j, f, s}:
      small_good(S, j, f, ds, i, s)

def defs_good(n: Nat, +ds: Ds(), ss: Sm.StandsAll(ds, n), rest: D.Defs.Good(ds, n, La.drop(n, ds))) -> D.Defs.Good(ds, 0n, ds):
  match n:
    case 0n:
      rest
    case 1n++p:
      (s, ss) = ss
      defs_good(p, ds, ss, La.defs_next(ds, p, stands_good(ds, p, s), rest))

def stands_go(z: Bool, -ds: Ds(), +p: Nat, +i: Nat, e: {Nat.is_eq(i, p) == z : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, s: Sm.Stands<ds, p>, k: @h: {Nat.is_lt(i, p) == True{} : Bool} -> Sm.Stands<ds, i>) -> Sm.Stands<ds, i>:
  match z:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : Sm.Stands<ds, _>
      s
    case False{}:
      k(La.lt_next(i, p, h, e))

def stands_at(n: Nat, -ds: Ds(), ss: Sm.StandsAll(ds, n), +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> Sm.Stands<ds, i>:
  match n:
    case 0n:
      K.lt.zero(Sm.Stands<ds, i>, i, h)
    case 1n++p:
      (s, ss) = ss
      stands_go(Nat.is_eq(i, p), ds, p, i, {==}, h, s, h => stands_at(p, ds, ss, i, h))

def Law.Stands() -> Sm.Law.Stands():
  +ds => +ss => (
    defs_good(List.length(&2, Bk.Def, ds), ds, ss, (%Equal.sym(Ds(), La.drop(List.length(&2, Bk.Def, ds), ds), Nil{}, La.drop_all(ds)) : D.Defs.Good(ds, List.length(&2, Bk.Def, ds), _); Unit{})),
    +i => +d => +h => La.first_of(ds, i, d, h, stands_good(ds, i, stands_at(List.length(&2, Bk.Def, ds), ds, ss, i, La.get_lt(Bk.Def, ds, i, d, h)))))
