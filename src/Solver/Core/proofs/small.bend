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
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../spec.bend as D
import ../laws.bend as L
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/shared.bend as Sd
import ../rest.bend as Y
import ./heads_typed.bend as Hd
import ./impl.bend as I
import ./laws.bend as La
import ./heads.bend as He
import ./small_law.bend as Sm

# The proof of Law.Small, Law.Stands and Law.Kept
# ===============================================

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

# What is kept of a def
# ---------------------

# where a def of a part is in the book
type Place<-ds: Ds(), -ks: List<&2, Pb.Name()>, -k: Pb.Name(), -j: Nat> is Data:
  Place{i: Nat, fi: {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, ek: {Pb.kept(ds, i, ks) == True{} : Bool}, ej: {j == Pb.rank(ds, i, ks) : Nat}}

def Maybe.or0(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      0n

def Maybe.is(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def is_if(b: Bool, m: Maybe<&2, Nat>) -> {Maybe.is(Lv.Book.index.if(b, m)) == Bool.or(b, Maybe.is(m)) : Bool}:
  match b m:
    case True{} _:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{_}:
      {==}

def has_at(b: Bool, -ks: List<&2, Pb.Name()>, +n: Pb.Name(), +k: Pb.Name(), +m: Maybe<&2, Nat>, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Th.Names.has(ks, n) == True{} : Bool},
  later: @e: {Maybe.is(m) == True{} : Bool} -> {Th.Names.has(ks, k) == True{} : Bool}, e: {Bool.or(b, Maybe.is(m)) == True{} : Bool}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match b:
    case True{}:
      %Nr.name.eq(n, k, eb) : {Th.Names.has(ks, _) == True{} : Bool}
      hn
    case False{}:
      later(e)

def has_if(h: Bool, -ks: List<&2, Pb.Name()>, +n: Pb.Name(), +k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +r: Ds(), hn: {Th.Names.has(ks, n) == h : Bool},
  later: @e: {Maybe.is(Lv.Book.index(r, k)) == True{} : Bool} -> {Th.Names.has(ks, k) == True{} : Bool},
  e: {Maybe.is(Lv.Book.index(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, r), k)) == True{} : Bool}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match h:
    case True{}:
      has_at(Sd.Name.is_eq(n, k), ks, n, k, Lv.Book.index(r, k), {==}, hn, later,
        Equal.trans(Bool, Bool.or(Sd.Name.is_eq(n, k), Maybe.is(Lv.Book.index(r, k))), Maybe.is(Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(r, k))), True{},
          Equal.sym(Bool, Maybe.is(Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(r, k))), Bool.or(Sd.Name.is_eq(n, k), Maybe.is(Lv.Book.index(r, k))), is_if(Sd.Name.is_eq(n, k), Lv.Book.index(r, k))), e))
    case False{}:
      later(e)

# a part has only names of ks
def index_has(ds: Ds(), +ks: List<&2, Pb.Name()>, +k: Pb.Name(), e: {Maybe.is(Lv.Book.index(D.Defs.keep(ds, ks), k)) == True{} : Bool}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ff({Th.Names.has(ks, k) == True{} : Bool}, e)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      has_if(Th.Names.has(ks, n), ks, n, k, T, v, o, D.Defs.keep(rest, ks), {==}, e => index_has(rest, ks, k, e), e)

def one_more(m: Maybe<&2, Nat>, j: Nat, e: {Lv.Book.index.if(False{}, m) == Some{j} : Maybe<&2, Nat>}) -> Sigma<&2, &2, Nat, j2 => Sigma<&2, &2, {m == Some{j2} : Maybe<&2, Nat>}, _ => {j == 1n+j2 : Nat}>>:
  match m:
    case None{}:
      K.ff(Sigma<&2, &2, Nat, j2 => Sigma<&2, &2, {None{} == Some{j2} : Maybe<&2, Nat>}, _ => {j == 1n+j2 : Nat}>>, Equal.cong(Maybe<&2, Nat>, Bool, m => Maybe.is(m), None{}, Some{j}, e))
    case Some{+j2}:
      (j2, {==}, Equal.sym(Nat, 1n+j2, j, Equal.cong(Maybe<&2, Nat>, Nat, m => Maybe.or0(m), Some{1n+j2}, Some{j}, e)))

def place_next(+n: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ds(), +ks: List<&2, Pb.Name()>, +k: Pb.Name(), -j: Nat, -j2: Nat, a: Bool, ea: {Th.Names.has(ks, n) == a : Bool}, eb: {Sd.Name.is_eq(n, k) == False{} : Bool},
  ej: {j == Pb.rank.if(a, j2) : Nat}, p: Place<rest, ks, k, j2>) -> Place<Con{Bk.Def{n, T, v, o}, rest}, ks, k, j>:
  match p:
    case Place{+i, fi, ek, ej2}:
      Place{1n+i,
        (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{1n+i} : Maybe<&2, Nat>};
          %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(rest, k), Some{i}, fi) : {Lv.Book.index.if(False{}, _) == Some{1n+i} : Maybe<&2, Nat>}; {==}),
        ek,
        (%Equal.sym(Bool, Th.Names.has(ks, n), a, ea) : {j == Pb.rank.if(_, Pb.rank(rest, i, ks)) : Nat}; %ej2 : {j == Pb.rank.if(a, _) : Nat}; ej)}

def place_more(+n: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ds(), +ks: List<&2, Pb.Name()>, +k: Pb.Name(), +j: Nat, +ea: {Th.Names.has(ks, n) == True{} : Bool}, +eb: {Sd.Name.is_eq(n, k) == False{} : Bool},
  later: @j2: Nat -> @e: {Lv.Book.index(D.Defs.keep(rest, ks), k) == Some{j2} : Maybe<&2, Nat>} -> Place<rest, ks, k, j2>,
  m: Sigma<&2, &2, Nat, j2 => Sigma<&2, &2, {Lv.Book.index(D.Defs.keep(rest, ks), k) == Some{j2} : Maybe<&2, Nat>}, _ => {j == 1n+j2 : Nat}>>) -> Place<Con{Bk.Def{n, T, v, o}, rest}, ks, k, j>:
  (+j2, e) = m
  (e, ej) = e
  place_next(n, T, v, o, rest, ks, k, j, j2, True{}, ea, eb, ej, later(j2, e))

def place_if(a: Bool, b: Bool, +n: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Ds(), +ks: List<&2, Pb.Name()>, +k: Pb.Name(), +j: Nat, +ea: {Th.Names.has(ks, n) == a : Bool}, +eb: {Sd.Name.is_eq(n, k) == b : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  later: @j2: Nat -> @e: {Lv.Book.index(D.Defs.keep(rest, ks), k) == Some{j2} : Maybe<&2, Nat>} -> Place<rest, ks, k, j2>,
  e: {Lv.Book.index(D.Defs.keep.if(a, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k) == Some{j} : Maybe<&2, Nat>}) -> Place<Con{Bk.Def{n, T, v, o}, rest}, ks, k, j>:
  match a b:
    case True{} True{}:
      Place{0n, (%Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, eb) : {Lv.Book.index.if(_, Lv.Book.index(rest, k)) == Some{0n} : Maybe<&2, Nat>}; {==}), ea,
        Equal.sym(Nat, 0n, j, Equal.cong(Maybe<&2, Nat>, Nat, m => Maybe.or0(m), Some{0n}, Some{j}, (%eb : {Lv.Book.index.if(_, Lv.Book.index(D.Defs.keep(rest, ks), k)) == Some{j} : Maybe<&2, Nat>}; e)))}
    case True{} False{}:
      place_more(n, T, v, o, rest, ks, k, j, ea, eb, later, one_more(Lv.Book.index(D.Defs.keep(rest, ks), k), j, (%eb : {Lv.Book.index.if(_, Lv.Book.index(D.Defs.keep(rest, ks), k)) == Some{j} : Maybe<&2, Nat>}; e)))
    case False{} True{}:
      K.ff(Place<Con{Bk.Def{n, T, v, o}, rest}, ks, k, j>, Equal.trans(Bool, False{}, Sd.Name.is_eq(n, k), True{}, Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, Pb.name_ne(ks, n, k, ea, hk)), eb))
    case False{} False{}:
      place_next(n, T, v, o, rest, ks, k, j, j, False{}, ea, eb, {==}, later(j, e))

def place(ds: Ds(), +ks: List<&2, Pb.Name()>, +k: Pb.Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}, +j: Nat, e: {Lv.Book.index(D.Defs.keep(ds, ks), k) == Some{j} : Maybe<&2, Nat>}) -> Place<ds, ks, k, j>:
  match ds:
    case Nil{}:
      K.ff(Place<Nil{}, ks, k, j>, Equal.cong(Maybe<&2, Nat>, Bool, m => Maybe.is(m), None{}, Some{j}, e))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      place_if(Th.Names.has(ks, n), Sd.Name.is_eq(n, k), n, T, v, o, rest, ks, k, j, {==}, {==}, hk, j2 => e => place(rest, ks, k, hk, j2, e), e)


def heads_index_if(-S: Ds(), -X: Ds(), -a: Pb.Name(), -b: Pb.Name(), +k: Pb.Name(), +ek: {a == b : Pb.Name()}, +e: {Lv.Book.index(S, k) == Lv.Book.index(X, k) : Maybe<&2, Nat>}) ->
  {Lv.Book.index.if(Sd.Name.is_eq(a, k), Lv.Book.index(S, k)) == Lv.Book.index.if(Sd.Name.is_eq(b, k), Lv.Book.index(X, k)) : Maybe<&2, Nat>}:
  %ek : {Lv.Book.index.if(Sd.Name.is_eq(a, k), Lv.Book.index(S, k)) == Lv.Book.index.if(Sd.Name.is_eq(_, k), Lv.Book.index(X, k)) : Maybe<&2, Nat>}
  %e : {Lv.Book.index.if(Sd.Name.is_eq(a, k), Lv.Book.index(S, k)) == Lv.Book.index.if(Sd.Name.is_eq(a, k), _) : Maybe<&2, Nat>}
  {==}

def heads_index(S: Ds(), X: Ds(), +k: Pb.Name(), h: Hd.Heads(S, X)) -> {Lv.Book.index(S, k) == Lv.Book.index(X, k) : Maybe<&2, Nat>}:
  match S X h:
    case Nil{} Nil{} _:
      {==}
    case Con{Bk.Def{+a, _, _, _}, +S} Con{Bk.Def{+b, _, _, _}, +X} h:
      (ek, h) = h
      (_, h) = h
      (_, h) = h
      heads_index_if(S, X, a, b, k, ek, heads_index(S, X, k, h))
    case Nil{} Con{_, _} h:
      Empty.absurd({Lv.Book.index(Nil{}, k) == Lv.Book.index(X, k) : Maybe<&2, Nat>}, h)
    case Con{_, _} Nil{} h:
      Empty.absurd({Lv.Book.index(S, k) == Lv.Book.index(Nil{}, k) : Maybe<&2, Nat>}, h)

def body_trans(-k: Pb.Name(), -k2: Pb.Name(), -u: Bk.Term, -v: Bk.Term, -w: Bk.Term, ek: {k == k2 : Pb.Name()}, p: Hd.BodyOf<k, u, v>, q: Hd.BodyOf<k2, v, w>) -> Hd.BodyOf<k, u, w>:
  match p q:
    case Hd.BodyOf.head{e} _:
      Hd.BodyOf.head{e}
    case Hd.BodyOf.same{e} Hd.BodyOf.same{f}:
      Hd.BodyOf.same{Equal.trans(Bk.Term, u, v, w, e, f)}
    case Hd.BodyOf.same{e} Hd.BodyOf.head{f}:
      Hd.BodyOf.head{(%Equal.sym(Pb.Name(), k, k2, ek) : {u == Bk.Term.Ref{_} : Bk.Term}; Equal.trans(Bk.Term, u, v, Bk.Term.Ref{k2}, e, f))}

def heads_trans(a: Ds(), b: Ds(), c: Ds(), p: Hd.Heads(a, b), q: Hd.Heads(b, c)) -> Hd.Heads(a, c):
  match a b c p q:
    case Nil{} Nil{} c _ q:
      q
    case Con{Bk.Def{+k, +T, +v, +o}, +a} Con{Bk.Def{+k2, +T2, +v2, +o2}, +b} Con{Bk.Def{+k3, +T3, +v3, +o3}, +c} p q:
      (+ek, p) = p
      (eT, p) = p
      (eb, p) = p
      (ek2, q) = q
      (eT2, q) = q
      (eb2, q) = q
      (Equal.trans(Pb.Name(), k, k2, k3, ek, ek2), Equal.trans(Bk.Term, T, T2, T3, eT, eT2), body_trans(k, k2, v, v2, v3, ek, eb, eb2), heads_trans(a, b, c, p, q))
    case Nil{} Con{_, _} c p _:
      Empty.absurd(Hd.Heads(Nil{}, c), p)
    case Con{x, a} Nil{} c p _:
      Empty.absurd(Hd.Heads(Con{x, a}, c), p)
    case Con{x, a} Con{_, _} Nil{} _ q:
      Empty.absurd(Hd.Heads(Con{x, a}, Nil{}), q)

def Of.names.if(b: Bool, k: Pb.Name(), rest: List<&2, Pb.Name()>) -> List<&2, Pb.Name()>:
  match b:
    case True{}:
      Con{k, rest}
    case False{}:
      rest

# the names of ds that s has
def Of.names(ds: Ds(), +s: Nm.Trie<Bool>) -> List<&2, Pb.Name()>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Of.names.if(Y.Marks.has(k, s), k, Of.names(rest, s))

def of_has_if(a: Bool, b: Bool, +n: Pb.Name(), +k: Pb.Name(), +s: Nm.Trie<Bool>, +r: List<&2, Pb.Name()>, +x: Bool, ea: {Y.Marks.has(n, s) == a : Bool}, +eb: {Sd.Name.is_eq(n, k) == b : Bool},
  +ih: {Th.Names.has(r, k) == Bool.and(x, Y.Marks.has(k, s)) : Bool}) -> {Th.Names.has(Of.names.if(a, n, r), k) == Bool.and(Bool.or(b, x), Y.Marks.has(k, s)) : Bool}:
  match a b:
    case True{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, eb) : {Bool.or(_, Th.Names.has(r, k)) == Y.Marks.has(k, s) : Bool}
      %Nr.name.eq(n, k, eb) : {True{} == Y.Marks.has(_, s) : Bool}
      Equal.sym(Bool, Y.Marks.has(n, s), True{}, ea)
    case True{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eb) : {Bool.or(_, Th.Names.has(r, k)) == Bool.and(x, Y.Marks.has(k, s)) : Bool}
      ih
    case False{} True{}:
      %Equal.sym(Bool, Th.Names.has(r, k), Bool.and(x, Y.Marks.has(k, s)), ih) : {_ == Y.Marks.has(k, s) : Bool}
      %Equal.sym(Bool, Y.Marks.has(k, s), False{}, (%Nr.name.eq(n, k, eb) : {Y.Marks.has(_, s) == False{} : Bool}; ea)) : {Bool.and(x, _) == _ : Bool}
      K.and.f(x)
    case False{} False{}:
      ih

def of_has(ds: Ds(), +s: Nm.Trie<Bool>, +k: Pb.Name()) -> {Th.Names.has(Of.names(ds, s), k) == Bool.and(Th.Names.has(Pb.Book.names(ds), k), Y.Marks.has(k, s)) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, _, _, _}, +rest}:
      of_has_if(Y.Marks.has(n, s), Sd.Name.is_eq(n, k), n, k, s, Of.names(rest, s), Th.Names.has(Pb.Book.names(rest), k), {==}, {==}, of_has(rest, s, k))

def of_part_if(m: Maybe<&2, Bool>, h: Bool, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -r: Ds(), -r2: Ds(), e: {h == Maybe.is_some(&2, Bool, m) : Bool}, ih: Hd.Heads(r, r2)) ->
  Hd.Heads(Sm.Of.put(m, k, T, v, o, r), D.Defs.keep.if(h, Bk.Def{k, T, v, o}, r2)):
  match m h:
    case None{} False{}:
      ih
    case Some{True{}} True{}:
      ({==}, {==}, Hd.BodyOf.same{{==}}, ih)
    case Some{False{}} True{}:
      ({==}, {==}, Hd.BodyOf.head{{==}}, ih)
    case None{} True{}:
      K.ff(Hd.Heads(r, Con{Bk.Def{k, T, v, o}, r2}), Equal.sym(Bool, True{}, False{}, e))
    case Some{b} False{}:
      K.ff(Hd.Heads(Sm.Of.put(Some{b}, k, T, v, o, r), r2), e)

# the defs that s names are a part of the book
def of_part(ds: Ds(), +s: Nm.Trie<Bool>, +ds0: Ds(), +h: {Th.Names.within(Pb.Book.names(ds), Pb.Book.names(ds0)) == True{} : Bool}) -> Hd.Heads(Sm.Small.of(s, ds), D.Defs.keep(ds, Of.names(ds0, s))):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      of_part_if(Nm.Trie.get(Bool, k, s), Th.Names.has(Of.names(ds0, s), k), k, T, v, o, Sm.Small.of(s, rest), D.Defs.keep(rest, Of.names(ds0, s)),
        Equal.trans(Bool, Th.Names.has(Of.names(ds0, s), k), Bool.and(Th.Names.has(Pb.Book.names(ds0), k), Y.Marks.has(k, s)), Y.Marks.has(k, s), of_has(ds0, s, k),
          (%Equal.sym(Bool, Th.Names.has(Pb.Book.names(ds0), k), True{}, K.and.l(Th.Names.has(Pb.Book.names(ds0), k), Th.Names.within(Pb.Book.names(rest), Pb.Book.names(ds0)), h)) : {Bool.and(_, Y.Marks.has(k, s)) == Y.Marks.has(k, s) : Bool}; {==})),
        of_part(rest, s, ds0, K.and.r(Th.Names.has(Pb.Book.names(ds0), k), Th.Names.within(Pb.Book.names(rest), Pb.Book.names(ds0)), h)))

def kept_at(+S: Ds(), +j: Nat, +ds: Ds(), +ks: List<&2, Pb.Name()>, +k: Pb.Name(), f: L.Found<S, j>, hd: Hd.Heads(S, D.Defs.keep(ds, ks)), p: Place<ds, ks, k, j>) ->
  Sigma<&2, &1, Nat, i => Sigma<&2, &1, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => L.Good<ds, i>>>:
  match p:
    case Place{+i, fi, ek, ej}:
      (i, fi, small_good(S, j, f, ds, i, Sm.Small{ks, hd, ek, ej}))

def kept_go(+S: Ds(), +j: Nat, +ds: Ds(), +ks: List<&2, Pb.Name()>, +k: Pb.Name(), f: L.Found<S, j>, +hd: Hd.Heads(S, D.Defs.keep(ds, ks)), at: {Lv.Book.index(S, k) == Some{j} : Maybe<&2, Nat>}) ->
  Sigma<&2, &1, Nat, i => Sigma<&2, &1, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => L.Good<ds, i>>>:
  +e = {Equal.trans(Maybe<&2, Nat>, Lv.Book.index(D.Defs.keep(ds, ks), k), Lv.Book.index(S, k), Some{j}, Equal.sym(Maybe<&2, Nat>, Lv.Book.index(S, k), Lv.Book.index(D.Defs.keep(ds, ks), k), heads_index(S, D.Defs.keep(ds, ks), k, hd)), at) : {Lv.Book.index(D.Defs.keep(ds, ks), k) == Some{j} : Maybe<&2, Nat>}}
  kept_at(S, j, ds, ks, k, f, hd, place(ds, ks, k, index_has(ds, ks, k, Equal.cong(Maybe<&2, Nat>, Bool, m => Maybe.is(m), Lv.Book.index(D.Defs.keep(ds, ks), k), Some{j}, e)), j, e))

def kept_good(+ds: Ds(), +k: Pb.Name(), +s: Nm.Trie<Bool>, x: Sm.Kept<ds, k, s>) -> Sigma<&2, &1, Nat, i => Sigma<&2, &1, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => L.Good<ds, i>>>:
  match x:
    case Sm.Kept{+S, +j, f, at, hd}:
      kept_go(S, j, ds, Of.names(ds, s), k, f, heads_trans(S, Sm.Small.of(s, ds), D.Defs.keep(ds, Of.names(ds, s)), hd, of_part(ds, s, ds, Pb.names_in(ds))), at)

def Law.Kept() -> Sm.Law.Kept():
  +ds => +k => +s => x => kept_good(ds, k, s, x)
