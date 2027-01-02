import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Nr
import ../../Solver/spec.bend as D
import ../impl.bend as Th
import ../live.bend as Lv
import ../../Shared/proofs/split.bend as By
import ../../Solver/Core/proofs/terms.bend as Te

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

# the number of kept defs before the index i: the index in the part of the def at i
def rank(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Name()>) -> Nat:
  match ds i:
    case Nil{} _:
      0n
    case Con{_, _} 0n:
      0n
    case Con{Bk.Def{k, _, _, _}, rest} 1n+j:
      Sd.Nat.inc_if(Th.Names.has(ks, k), rank(rest, j, ks))

# a name that is not in ks is no name of ks
def name_ne(-ks: List<&2, Name()>, +n: Name(), +k: Name(), hn: K.No(Th.Names.has(ks, n)), h: K.Yes(Th.Names.has(ks, k))) -> K.No(Sd.Name.is_eq(n, k)):
  By.bool.of(Sd.Name.is_eq(n, k), b => K.No(b), e => (%hn : {True{} == _ : Bool}; Equal.sym(Bool, Th.Names.has(ks, n), True{}, (%Equal.sym(Name(), n, k, Nr.name.eq(n, k, e)) : K.Yes(Th.Names.has(ks, _)); h))), e => {==})

# The order
# ---------

# where the index m is: before i (LT), at i (EQ), or after it or nowhere (GT)
def class(m: Maybe<&2, Nat>, i: Nat) -> Cmp:
  match m:
    case None{}:
      GT{}
    case Some{n}:
      Nat.cmp(n, i)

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
  -> {class(Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k)), 1n+j) == class(Lv.Book.index(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k), Sd.Nat.inc_if(h, rank(rest, j, ks))) : Cmp}:
  match h:
    case True{}:
      class_next(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), Lv.Book.index(D.Defs.keep(rest, ks), k), j, rank(rest, j, ks), ih)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), h, name_ne(ks, n, k, eh, hk)) : {class(Lv.Book.index.if(_, Lv.Book.index(rest, k)), 1n+j) == class(Lv.Book.index(D.Defs.keep(rest, ks), k), rank(rest, j, ks)) : Cmp}
      Equal.trans(Cmp, class(Lv.Book.index.if(h, Lv.Book.index(rest, k)), 1n+j), class(Lv.Book.index(rest, k), j), class(Lv.Book.index(D.Defs.keep(rest, ks), k), rank(rest, j, ks)), class_other(Lv.Book.index(rest, k), j), ih)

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

# a name of ks is before, at or after a kept def in the part when it is so in ds
def class_keep(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Name()>, +k: Name(), +ek: {kept(ds, i, ks) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool})
  -> {class(Lv.Book.index(ds, k), i) == class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks)) : Cmp}:
  match ds i:
    case Nil{} +i:
      K.ff({class(Lv.Book.index(ds, k), i) == class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks)) : Cmp}, ek)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 0n:
      %Equal.sym(Bool, Th.Names.has(ks, n), True{}, ek) : {class(Lv.Book.index(ds, k), 0n) == class(Lv.Book.index(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k), 0n) : Cmp}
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

def called_class(m: Maybe<&2, Nat>, +i: Nat, -f: Unit -> Cmp) -> {Lv.Term.called.at(m, i, f) == by_class(class(m, i), f) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+n}:
      By.cmp(Nat.cmp(n, i), c => {Lv.Bool.or_else(Cmp.is_lt(c), u => Lv.Term.called.own(Cmp.is_eq(c), f)) == by_class(c, f) : Bool}, {==}, {==}, {==})

# a call of a name of ks from a kept def is allowed in the part when it is in ds
def called_keep(+ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Name()>, +k: Name(), +ek: K.Yes(kept(ds, i, ks)), +hk: K.Yes(Th.Names.has(ks, k)), -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp})
  -> {Lv.Term.called.at(Lv.Book.index(ds, k), i, f) == Lv.Term.called.at(Te.index.keep(ds, ks, k), rank(ds, i, ks), g) : Bool}:
  +t2 = Te.index.keep(ds, ks, k)
  -t4 = Lv.Term.called.at(t2, rank(ds, i, ks), g)
  +t1 = Lv.Book.index(ds, k)
  -t3 = by_class(class(t1, i), f)
  %Equal.sym(Bool, Lv.Term.called.at(t1, i, f), t3, called_class(t1, i, f)) : {_ == t4 : Bool}
  %Equal.sym(Bool, t4, by_class(class(t2, rank(ds, i, ks)), g), called_class(t2, rank(ds, i, ks), g)) : {t3 == _ : Bool}
  %class_keep(ds, i, ks, k, ek, hk) : {t3 == by_class(_, g) : Bool}
  By.cmp(class(t1, i), c => {by_class(c, f) == by_class(c, g) : Bool}, {==}, (%ef : {Cmp.is_lt(f(Unit{})) == Cmp.is_lt(_) : Bool}; {==}), {==})

# the part has only names of ks
def get_has(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), -x: Bk.Def, e: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{x} : Maybe<Bk.Def>}) -> K.Yes(Th.Names.has(ks, k)):
  match ds:
    case Nil{}:
      K.ff(K.Yes(Th.Names.has(ks, k)), Equal.cong(Maybe<Bk.Def>, Bool, m => {\{Some: _ => True{}; \{None: False{}; \{}}} : @m2: Maybe<Bk.Def> -> Bool}(m), None{}, Some{x}, e))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t2 = Ev.Book.get(D.Defs.keep(rest, ks), k)
      -t1 = K.Yes(Th.Names.has(ks, k))
      {\{True: hn2 => later3 => e3 => {\{True: eb2 => later2 => e22 => (%Nr.name.eq(n, k, eb2) : K.Yes(Th.Names.has(ks, _)); hn2); \{False: eb2 => later2 => e22 => later2(e22); \{}}} : @b2: Bool -> @eb2: {Sd.Name.is_eq(n, k) == b2 : Bool} -> @later2: (@e22: {t2 == Some{x} : Maybe<Bk.Def>} -> t1) -> @e22: {Ev.Book.get.if(b2, Bk.Def{n, T, v, o}, t2) == Some{x} : Maybe<Bk.Def>} -> t1}(Sd.Name.is_eq(n, k), {==}, later3, e3); \{False: hn2 => later3 => e3 => later3(e3); \{}}} : @h2: Bool -> @hn2: {Th.Names.has(ks, n) == h2 : Bool} -> @later3: (@e3: {t2 == Some{x} : Maybe<Bk.Def>} -> t1) -> @e3: {Ev.Book.get(Te.if.Def(h2, n, T, v, o, rest, ks), k) == Some{x} : Maybe<Bk.Def>} -> t1}(Th.Names.has(ks, n), {==}, e2 => get_has(rest, ks, k, x, e2), e)

# for a name of ks, the part gives the def that ds gives
def get_keep(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), +hk: K.Yes(Th.Names.has(ks, k))) -> {Ev.Book.get(ds, k) == Ev.Book.get(D.Defs.keep(ds, ks), k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t1 = Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k))
      By.bool.of(Th.Names.has(ks, n), h => {t1 == Ev.Book.get(Te.if.Def(h, n, T, v, o, rest, ks), k) : Maybe<Bk.Def>}, hn => (%get_keep(rest, ks, k, hk) : {t1 == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, _) : Maybe<Bk.Def>}; {==}), hn => (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, name_ne(ks, n, k, hn, hk)) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Ev.Book.get(D.Defs.keep(rest, ks), k) : Maybe<Bk.Def>}; get_keep(rest, ks, k, hk)))

def within_more(xs: List<&2, Name()>, +js: List<&2, Name()>, +j: Name(), +h: K.Yes(Th.Names.within(xs, js))) -> K.Yes(Th.Names.within(xs, Con{j, js})):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Te.or.has3(j, x, js), Th.Names.within(rest, Con{j, js}),
        (%Equal.sym(Bool, Th.Names.has(js, x), True{}, K.and.l(Th.Names.has(js, x), Th.Names.within(rest, js), h)) : K.Yes(Bool.or(Sd.Name.is_eq(j, x), _)); K.or.t(Sd.Name.is_eq(j, x))),
        within_more(rest, js, j, K.and.r(Th.Names.has(js, x), Th.Names.within(rest, js), h)))

def within_self(xs: List<&2, Name()>) -> K.Yes(Th.Names.within(xs, xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(x, x), True{}, Nr.name.refl(x)) : K.Yes(Bool.and(Bool.or(_, Th.Names.has(rest, x)), Th.Names.within(rest, xs)))
      within_more(rest, rest, x, within_self(rest))

# each def of the part is the def of its name in ds
def get_part(+ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), -x: Bk.Def, +e: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{x} : Maybe<Bk.Def>}) -> {Ev.Book.get(ds, k) == Some{x} : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Some{x}, get_keep(ds, ks, k, get_has(ds, ks, k, x, e)), e)
