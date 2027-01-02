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

# a name that is not in ks is no name of ks
def name_ne(-ks: List<&2, Name()>, +n: Name(), +k: Name(), hn: {Th.Names.has(ks, n) == False{} : Bool}, h: {Th.Names.has(ks, k) == True{} : Bool}) -> {Sd.Name.is_eq(n, k) == False{} : Bool}:
  By.bool.of(Sd.Name.is_eq(n, k), b => {b == False{} : Bool}, e => Equal.trans(Bool, True{}, Th.Names.has(ks, n), False{}, Equal.sym(Bool, Th.Names.has(ks, n), True{}, (%Equal.sym(Name(), n, k, Nr.name.eq(n, k, e)) : {Th.Names.has(ks, _) == True{} : Bool}; h)), hn), e => {==})

# The order
# ---------

# where the index m is: before i (LT), at i (EQ), or after it or nowhere (GT)
def class(m: Maybe<&2, Nat>, i: Nat) -> Cmp:
  match m:
    case None{}:
      GT{}
    case Some{n}:
      Nat.cmp(n, i)

# a name of ks is before, at or after a kept def in the part when it is so in ds
def class_keep(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Name()>, +k: Name(), +ek: {kept(ds, i, ks) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool})
  -> {class(Lv.Book.index(ds, k), i) == class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks)) : Cmp}:
  match ds i:
    case Nil{} +i:
      K.ff({class(Lv.Book.index(ds, k), i) == class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks)) : Cmp}, ek)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 0n:
      %Equal.sym(Bool, Th.Names.has(ks, n), True{}, ek) : {class(Lv.Book.index(ds, k), 0n) == class(Lv.Book.index(D.Defs.keep.if(_, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k), 0n) : Cmp}
      {\{True: _ => _ => {==}; \{False: \{None: \{None: {==}; \{Some: _ => {==}; \{}}}; \{Some: _ => \{None: {==}; \{Some: _ => {==}; \{}}}; \{}}}; \{}}} : @b2: Bool -> @m3: Maybe<&2, Nat> -> @m22: Maybe<&2, Nat> -> {class(Lv.Book.index.if(b2, m3), 0n) == class(Lv.Book.index.if(b2, m22), 0n) : Cmp}}(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), Lv.Book.index(D.Defs.keep(rest, ks), k))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest} 1n++j:
      By.bool.of(Th.Names.has(ks, n), h => {class(Lv.Book.index.if(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k)), 1n+j) == class(Lv.Book.index(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k), rank.if(h, rank(rest, j, ks))) : Cmp}, +eh => {\{True: _ => _ => e2 => {==}; \{False: \{None: \{None: e2 => {==}; \{Some: _ => e2 => e2; \{}}}; \{Some: _ => \{None: e2 => e2; \{Some: _ => e2 => e2; \{}}}; \{}}}; \{}}} : @b3: Bool -> @m4: Maybe<&2, Nat> -> @m23: Maybe<&2, Nat> -> @e2: {class(m4, j) == class(m23, rank(rest, j, ks)) : Cmp} -> {class(Lv.Book.index.if(b3, m4), 1n+j) == class(Lv.Book.index.if(b3, m23), 1n+rank(rest, j, ks)) : Cmp}}(Sd.Name.is_eq(n, k), Lv.Book.index(rest, k), Lv.Book.index(D.Defs.keep(rest, ks), k), class_keep(rest, j, ks, k, ek, hk)), +eh => (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, name_ne(ks, n, k, eh, hk)) : {class(Lv.Book.index.if(_, Lv.Book.index(rest, k)), 1n+j) == class(Lv.Book.index(D.Defs.keep(rest, ks), k), rank(rest, j, ks)) : Cmp}; Equal.trans(Cmp, class(Lv.Book.index.if(False{}, Lv.Book.index(rest, k)), 1n+j), class(Lv.Book.index(rest, k), j), class(Lv.Book.index(D.Defs.keep(rest, ks), k), rank(rest, j, ks)), By.maybe(Nat, Lv.Book.index(rest, k), m => {class(Lv.Book.index.if(False{}, m), 1n+j) == class(m, j) : Cmp}, {==}, _ => {==}), class_keep(rest, j, ks, k, ek, hk))))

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
def called_keep(+ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Name()>, +k: Name(), +ek: {kept(ds, i, ks) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool}, -f: Unit -> Cmp, -g: Unit -> Cmp, ef: {f(Unit{}) == g(Unit{}) : Cmp})
  -> {Lv.Term.called.at(Lv.Book.index(ds, k), i, f) == Lv.Term.called.at(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g) : Bool}:
  %Equal.sym(Bool, Lv.Term.called.at(Lv.Book.index(ds, k), i, f), by_class(class(Lv.Book.index(ds, k), i), f), called_class(Lv.Book.index(ds, k), i, f)) : {_ == Lv.Term.called.at(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g) : Bool}
  %Equal.sym(Bool, Lv.Term.called.at(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g), by_class(class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks)), g), called_class(Lv.Book.index(D.Defs.keep(ds, ks), k), rank(ds, i, ks), g)) : {by_class(class(Lv.Book.index(ds, k), i), f) == _ : Bool}
  %class_keep(ds, i, ks, k, ek, hk) : {by_class(class(Lv.Book.index(ds, k), i), f) == by_class(_, g) : Bool}
  By.cmp(class(Lv.Book.index(ds, k), i), c => {by_class(c, f) == by_class(c, g) : Bool}, {==}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), f(Unit{}), g(Unit{}), ef), {==})

# the part has only names of ks
def get_has(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), -x: Bk.Def, e: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{x} : Maybe<Bk.Def>}) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match ds:
    case Nil{}:
      K.ff({Th.Names.has(ks, k) == True{} : Bool}, Equal.cong(Maybe<Bk.Def>, Bool, m => {\{Some: _ => True{}; \{None: False{}; \{}}} : @m2: Maybe<Bk.Def> -> Bool}(m), None{}, Some{x}, e))
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      {\{True: hn2 => later3 => e3 => {\{True: eb2 => later2 => e22 => (%Nr.name.eq(n, k, eb2) : {Th.Names.has(ks, _) == True{} : Bool}; hn2); \{False: eb2 => later2 => e22 => later2(e22); \{}}} : @b2: Bool -> @eb2: {Sd.Name.is_eq(n, k) == b2 : Bool} -> @later2: (@e22: {Ev.Book.get(D.Defs.keep(rest, ks), k) == Some{x} : Maybe<Bk.Def>} -> {Th.Names.has(ks, k) == True{} : Bool}) -> @e22: {Ev.Book.get.if(b2, Bk.Def{n, T, v, o}, Ev.Book.get(D.Defs.keep(rest, ks), k)) == Some{x} : Maybe<Bk.Def>} -> {Th.Names.has(ks, k) == True{} : Bool}}(Sd.Name.is_eq(n, k), {==}, later3, e3); \{False: hn2 => later3 => e3 => later3(e3); \{}}} : @h2: Bool -> @hn2: {Th.Names.has(ks, n) == h2 : Bool} -> @later3: (@e3: {Ev.Book.get(D.Defs.keep(rest, ks), k) == Some{x} : Maybe<Bk.Def>} -> {Th.Names.has(ks, k) == True{} : Bool}) -> @e3: {Ev.Book.get(D.Defs.keep.if(h2, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k) == Some{x} : Maybe<Bk.Def>} -> {Th.Names.has(ks, k) == True{} : Bool}}(Th.Names.has(ks, n), {==}, e2 => get_has(rest, ks, k, x, e2), e)

# for a name of ks, the part gives the def that ds gives
def get_keep(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), +hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Ev.Book.get(ds, k) == Ev.Book.get(D.Defs.keep(ds, ks), k) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool.of(Th.Names.has(ks, n), h => {Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Ev.Book.get(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks)), k) : Maybe<Bk.Def>}, hn => (%get_keep(rest, ks, k, hk) : {Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Ev.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, _) : Maybe<Bk.Def>}; {==}), hn => (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, name_ne(ks, n, k, hn, hk)) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(rest, k)) == Ev.Book.get(D.Defs.keep(rest, ks), k) : Maybe<Bk.Def>}; get_keep(rest, ks, k, hk)))

# each def of the part is the def of its name in ds
def get_part(+ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +k: Name(), -x: Bk.Def, +e: {Ev.Book.get(D.Defs.keep(ds, ks), k) == Some{x} : Maybe<Bk.Def>}) -> {Ev.Book.get(ds, k) == Some{x} : Maybe<Bk.Def>}:
  Equal.trans(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Some{x}, get_keep(ds, ks, k, get_has(ds, ks, k, x, e)), e)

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
      %Equal.sym(Bool, Sd.Name.is_eq(x, x), True{}, Nr.name.refl(x)) : {Bool.and(Bool.or(_, Th.Names.has(rest, x)), Th.Names.within(rest, xs)) == True{} : Bool}
      within_more(rest, rest, x, within_self(rest))
