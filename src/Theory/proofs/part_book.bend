import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Nr
import ../../Solver/spec.bend as D
import ../impl.bend as Th
import ../live.bend as Lv

# A part of a book
# ================
#
# D.Defs.keep(ds, ks) is the part of ds with the names ks. Its defs keep their order, so a name of ks is
# before, at or after a kept def in the part when it is so in ds (class_keep), and the def that the part
# gives for a name is the def that ds gives (get_keep). No lemma here needs that the names are distinct.

def Name() -> Data:
  List<&2, Word(8n)>

# the def at the index i is there, and its name is in ks
def kept(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Name()>) -> Bool:
  match ds i:
    case Nil{} _:
      False{}
    case Con{Bk.Def{k, _, _, _}, _} 0n:
      Th.Names.has(ks, k)
    case Con{_, rest} 1n+j:
      kept(rest, j, ks)

def rank.if(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

# the number of kept defs before the index i: the index in the part of the def at i
def rank(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Name()>) -> Nat:
  match ds i:
    case Nil{} _:
      0n
    case Con{_, _} 0n:
      0n
    case Con{Bk.Def{k, _, _, _}, rest} 1n+j:
      rank.if(Th.Names.has(ks, k), rank(rest, j, ks))

# Names
# -----

def name_has(-ks: List<&2, Name()>, +n: Name(), +k: Name(), e: {Sd.Name.is_eq(n, k) == True{} : Bool}, h: {Th.Names.has(ks, k) == True{} : Bool}) -> {Th.Names.has(ks, n) == True{} : Bool}:
  %Equal.sym(Name(), n, k, Nr.name.eq(n, k, e)) : {Th.Names.has(ks, _) == True{} : Bool}
  h

def ne_go(b: Bool, -ks: List<&2, Name()>, +n: Name(), +k: Name(), e: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Th.Names.has(ks, n) == False{} : Bool}, h: {Th.Names.has(ks, k) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Th.Names.has(ks, n), False{}, Equal.sym(Bool, Th.Names.has(ks, n), True{}, name_has(ks, n, k, e, h)), hn)

# a name that is not in ks is no name of ks
def name_ne(-ks: List<&2, Name()>, +n: Name(), +k: Name(), hn: {Th.Names.has(ks, n) == False{} : Bool}, h: {Th.Names.has(ks, k) == True{} : Bool}) -> {Sd.Name.is_eq(n, k) == False{} : Bool}:
  ne_go(Sd.Name.is_eq(n, k), ks, n, k, {==}, hn, h)

# The order
# ---------

# where the index m is: before i (LT), at i (EQ), or after it or nowhere (GT)
def class(m: Maybe<&2, Nat>, i: Nat) -> Cmp:
  match m:
    case None{}:
      GT{}
    case Some{n}:
      Nat.cmp(n, i)

def class_zero(b: Bool, m: Maybe<&2, Nat>, m2: Maybe<&2, Nat>) -> {class(Lv.Book.index.if(b, m), 0n) == class(Lv.Book.index.if(b, m2), 0n) : Cmp}:
  match b m m2:
    case True{} _ _:
      {==}
    case False{} None{} None{}:
      {==}
    case False{} None{} Some{_}:
      {==}
    case False{} Some{_} None{}:
      {==}
    case False{} Some{_} Some{_}:
      {==}

# past a def of another name, the class stays
def class_other(m: Maybe<&2, Nat>, -i: Nat) -> {class(Lv.Book.index.if(False{}, m), 1n+i) == class(m, i) : Cmp}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def class_next(b: Bool, m: Maybe<&2, Nat>, m2: Maybe<&2, Nat>, -i: Nat, -i2: Nat, e: {class(m, i) == class(m2, i2) : Cmp}) -> {class(Lv.Book.index.if(b, m), 1n+i) == class(Lv.Book.index.if(b, m2), 1n+i2) : Cmp}:
  match b m m2:
    case True{} _ _:
      {==}
    case False{} None{} None{}:
      {==}
    case False{} None{} Some{_}:
      e
    case False{} Some{_} None{}:
      e
    case False{} Some{_} Some{_}:
      e

def class_step(h: Bool, +rest: List<&2, Bk.Def>, +j: Nat, +ks: List<&2, Name()>, +k: Name(), +n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, +eh: {Th.Names.has(ks, n) == h : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  ih: {class(Lv.Book.index(rest, k), j) == class(Lv.Book.index(D.Defs.keep(rest, ks), k), rank(rest, j, ks)) : Cmp})
  -> {class(Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k)), 1n+j) == class(Lv.Book.index(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k), rank.if(h, rank(rest, j, ks))) : Cmp}:
  match h:
    case True{}:
      class_next(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), Lv.Book.index(D.Defs.keep(rest, ks), k), j, rank(rest, j, ks), ih)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, name_ne(ks, n, k, eh, hk)) : {class(Lv.Book.index.if(_, Lv.Book.index(rest, k)), 1n+j) == class(Lv.Book.index(D.Defs.keep(rest, ks), k), rank(rest, j, ks)) : Cmp}
      Equal.trans(Cmp, class(Lv.Book.index.if(False{}, Lv.Book.index(rest, k)), 1n+j), class(Lv.Book.index(rest, k), j), class(Lv.Book.index(D.Defs.keep(rest, ks), k), rank(rest, j, ks)), class_other(Lv.Book.index(rest, k), j), ih)

# a name of ks is before, at or after a kept def in the part when it is so in ds
def class_keep(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Name()>, +k: Name(), +ek: {kept(ds, i, ks) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool})
  -> {class(Lv.Book.index(ds, k), i) == class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks)) : Cmp}:
  match ds i:
    case Nil{} +i:
      K.ff({class(Lv.Book.index(Nil{}, k), i) == class(Lv.Book.index(D.Defs.keep(Nil{}, ks), k), rank(Nil{}, i, ks)) : Cmp}, ek)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 0n:
      %Equal.sym(Bool, Th.Names.has(ks, n), True{}, ek) : {class(Lv.Book.index(Con{Bk.Def{n, T, v, o}, rest}, k), 0n) == class(Lv.Book.index(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k), 0n) : Cmp}
      class_zero(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), Lv.Book.index(D.Defs.keep(rest, ks), k))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 1n++j:
      class_step(Th.Names.has(ks, n), rest, j, ks, k, n, T, v, o, {==}, hk, class_keep(rest, j, ks, k, ek, hk))

# The call of a name
# ------------------

# what the live check says of a call, from the class of the name that it calls
def by_class(c: Cmp, descent: Unit -> Cmp) -> Bool:
  match c:
    case LT{}:
      True{}
    case EQ{}:
      Cmp.is_lt(descent(Unit{}))
    case GT{}:
      False{}

def by_cmp(c: Cmp, -f: Unit -> Cmp) -> {Lv.Bool.or_else(Cmp.is_lt(c), u => Lv.Term.called.own(Cmp.is_eq(c), f)) == by_class(c, f) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def called_class(m: Maybe<&2, Nat>, +i: Nat, -f: Unit -> Cmp) -> {Lv.Term.called.at(m, i, f) == by_class(class(m, i), f) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+n}:
      by_cmp(Nat.cmp(n, i), f)

def by_same(c: Cmp, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp}) -> {by_class(c, f) == by_class(c, g) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), f(Unit{}), g(Unit{}), ef)
    case GT{}:
      {==}

# a call of a name of ks from a kept def is allowed in the part when it is in ds
def called_keep(+ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Name()>, +k: Name(), +ek: {kept(ds, i, ks) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool}, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp})
  -> {Lv.Term.called.at(Lv.Book.index(ds, k), i, f) == Lv.Term.called.at(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g) : Bool}:
  %Equal.sym(Bool, Lv.Term.called.at(Lv.Book.index(ds, k), i, f), by_class(class(Lv.Book.index(ds, k), i), f), called_class(Lv.Book.index(ds, k), i, f)) : {_ == Lv.Term.called.at(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g) : Bool}
  %Equal.sym(Bool, Lv.Term.called.at(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g), by_class(class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks)), g), called_class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g)) : {by_class(class(Lv.Book.index(ds, k), i), f) == _ : Bool}
  %class_keep(ds, i, ks, k, ek, hk) : {by_class(class(Lv.Book.index(ds, k), i), f) == by_class(_, g) : Bool}
  by_same(class(Lv.Book.index(ds, k), i), f, g, ef)

# The def of a name
# -----------------

def Def.is(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def none_some(-P: Type, -x: Bk.Def, e: {None{} == Some{x} : Maybe<Bk.Def>}) -> P:
  K.ff(P, Equal.cong(Maybe<Bk.Def>, Bool, m => Def.is(m), None{}, Some{x}, e))

def has_at(b: Bool, -ks: List<&2, Name()>, +n: Name(), +k: Name(), -d: Bk.Def, -m: Maybe<Bk.Def>, -x: Bk.Def, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hn: {Th.Names.has(ks, n) == True{} : Bool},
  later: @e: {m == Some{x} : Maybe<Bk.Def>} -> {Th.Names.has(ks, k) == True{} : Bool}, e: {Ev.Book.get.if(b, d, m) == Some{x} : Maybe<Bk.Def>}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match b:
    case True{}:
      %Nr.name.eq(n, k, eb) : {Th.Names.has(ks, _) == True{} : Bool}
      hn
    case False{}:
      later(e)

def has_step(h: Bool, -ks: List<&2, Name()>, +n: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, -x: Bk.Def, hn: {Th.Names.has(ks, n) == h : Bool},
  later: @e: {Ev.Book.get(r, k) == Some{x} : Maybe<Bk.Def>} -> {Th.Names.has(ks, k) == True{} : Bool},
  e: {Ev.Book.get(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, r), k) == Some{x} : Maybe<Bk.Def>}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match h:
    case True{}:
      has_at(Sd.Name.is_eq(n, k), ks, n, k, Bk.Def{n, T, v, o}, Ev.Book.get(r, k), x, {==}, hn, later, e)
    case False{}:
      later(e)

# the part has only names of ks
def get_has(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), -x: Bk.Def, e: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{x} : Maybe<Bk.Def>}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      none_some({Th.Names.has(ks, k) == True{} : Bool}, x, e)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      has_step(Th.Names.has(ks, n), ks, n, k, T, v, o, D.Defs.keep(rest, ks), x, {==}, e2 => get_has(rest, ks, k, x, e2), e)

def get_step(h: Bool, -ks: List<&2, Name()>, +n: Name(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, -r: List<&2, Bk.Def>, hn: {Th.Names.has(ks, n) == h : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool},
  ih: {Ev.Book.get(rest, k) == Ev.Book.get(r, k) : Maybe<Bk.Def>})
  -> {Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Ev.Book.get(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, r), k) : Maybe<Bk.Def>}:
  match h:
    case True{}:
      %ih : {Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, _) : Maybe<Bk.Def>}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, name_ne(ks, n, k, hn, hk)) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Ev.Book.get(r, k) : Maybe<Bk.Def>}
      ih

# for a name of ks, the part gives the def that ds gives
def get_keep(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Ev.Book.get(ds, k) == Ev.Book.get(D.Defs.keep(ds, ks), k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      get_step(Th.Names.has(ks, n), ks, n, k, T, v, o, rest, D.Defs.keep(rest, ks), {==}, hk, get_keep(rest, ks, k, hk))

# each def of the part is the def of its name in ds
def get_part(+ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), -x: Bk.Def, +e: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{x} : Maybe<Bk.Def>}) -> {Ev.Book.get(ds, k) == Some{x} : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Some{x}, get_keep(ds, ks, k, get_has(ds, ks, k, x, e)), e)

def Book.names(ds: List<&2, Bk.Def>) -> List<&2, Name()>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, _, _}, rest}:
      Con{k, Book.names(rest)}

# each name of ds is in ks
def Book.in(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>) -> Bool:
  Th.Names.within(Book.names(ds), ks)

# a book is the part of each list that has all its names
def keep_all(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +h: {Book.in(ds, ks) == True{} : Bool}) -> {ds == D.Defs.keep(ds, ks) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      %Equal.sym(Bool, Th.Names.has(ks, n), True{}, K.and.l(Th.Names.has(ks, n), Book.in(rest, ks), h)) : {Con{Bk.Def{n, T, v, o}, rest} == D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)) : List<&2, Bk.Def>}
      %keep_all(rest, ks, K.and.r(Th.Names.has(ks, n), Book.in(rest, ks), h)) : {Con{Bk.Def{n, T, v, o}, rest} == Con{Bk.Def{n, T, v, o}, _} : List<&2, Bk.Def>}
      {==}

def within_more(xs: List<&2, Name()>, +js: List<&2, Name()>, +j: Name(), +h: {Th.Names.within(xs, js) == True{} : Bool}) -> {Th.Names.within(xs, Con{j, js}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Bool.or(Sd.Name.is_eq(j, x), Th.Names.has(js, x)), Th.Names.within(rest, Con{j, js}),
        (%Equal.sym(Bool, Th.Names.has(js, x), True{}, K.and.l(Th.Names.has(js, x), Th.Names.within(rest, js), h)) : {Bool.or(Sd.Name.is_eq(j, x), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(j, x))),
        within_more(rest, js, j, K.and.r(Th.Names.has(js, x), Th.Names.within(rest, js), h)))

def within_self(xs: List<&2, Name()>) -> {Th.Names.within(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(x, x), True{}, Nr.name.refl(x)) : {Bool.and(Bool.or(_, Th.Names.has(rest, x)), Th.Names.within(rest, Con{x, rest})) == True{} : Bool}
      within_more(rest, rest, x, within_self(rest))

def names_in(+ds: List<&2, Bk.Def>) -> {Book.in(ds, Book.names(ds)) == True{} : Bool}:
  within_self(Book.names(ds))
