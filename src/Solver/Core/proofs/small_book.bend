import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../small.bend as Sb
import ./heads_typed.bend as Hd
import ./small_law.bend as Sm
import ./solver_check.bend as Ck
import ./solver_shelf.bend as Ss

# The small book that is made
# ===========================
#
#   Law.Made     for any choice of names and real bodies, what Small.book of ../small.bend makes is right for Law.Kept of
#                ./small_law.bend: when the core says 1 of a def in it, this and the names s can be kept for the def

def Made(b: Sb.Small, ds: List<&2, Bk.Def>) -> Data:
  match b:
    case Sb.Small{+s, S}:
      Hd.Heads(S, Sm.Small.of(s, ds))

def Law.Made() -> Type:
  @+x: Sh.Shelf -> @+ds: List<&2, Bk.Def> -> Sp.Shelf.For<x, ds> ->
    @+asked: List<&2, Sm.Name()> -> @+shown: List<&2, Sm.Name()> -> @+more: List<&2, Sm.Name()> -> Made(Sb.Small.book(x, asked, shown, more), ds)

# The names
# ---------

def all_put(b: Bool, +j: Sm.Name(), +k: Sm.Name(), +c: Bool, +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{c}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{c}, s)) == True{} : Bool}
      Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{c}, s)), Some{c}, Np.get.same(Bool, j, Some{c}, s))
    case False{}:
      Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{c}, s)), Y.Marks.has(k, s), r,
        Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{c}, s)), Nm.Trie.get(Bool, k, s),
          Np.get.other(Bool, k, j, Some{c}, s, Np.name.sym(j, k, e))), ih)

# the set of ks before more, when s is the set of more
def all_has(ks: List<&2, Sm.Name()>, +c: Bool, +s: Nm.Trie<Bool>, +more: List<&2, Sm.Name()>, +k: Sm.Name(), +h: {Y.Marks.has(k, s) == Th.Names.has(more, k) : Bool}) ->
  {Y.Marks.has(k, Sb.Names.all(ks, c, s)) == Th.Names.has(List.append(&2, Sm.Name(), ks, more), k) : Bool}:
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      all_put(Sd.Name.is_eq(j, k), j, k, c, Sb.Names.all(rest, c, s), Th.Names.has(List.append(&2, Sm.Name(), rest, more), k), all_has(rest, c, s, more, k, h), {==})

def app_nil(ks: List<&2, Sm.Name()>, +k: Sm.Name()) -> {Th.Names.has(List.append(&2, Sm.Name(), ks, Nil{}), k) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.cong(Bool, Bool, b => Bool.or(Sd.Name.is_eq(j, k), b), Th.Names.has(List.append(&2, Sm.Name(), rest, Nil{}), k), Th.Names.has(rest, k), app_nil(rest, k))

def small_has(+asked: List<&2, Sm.Name()>, +shown: List<&2, Sm.Name()>, +more: List<&2, Sm.Name()>, +k: Sm.Name()) -> {Y.Marks.has(k, Sb.Small.marks(asked, shown, more)) == Th.Names.has(Sb.Small.names(asked, shown, more), k) : Bool}:
  +m = Sb.Names.all(more, False{}, Nm.Trie.empty{})
  all_has(asked, True{}, Sb.Names.all(shown, True{}, m), List.append(&2, Sm.Name(), shown, more), k,
    all_has(shown, True{}, m, more, k,
      Equal.trans(Bool, Y.Marks.has(k, m), Th.Names.has(List.append(&2, Sm.Name(), more, Nil{}), k), Th.Names.has(more, k), all_has(more, False{}, Nm.Trie.empty{}, Nil{}, k, Ck.marks_empty(k)), app_nil(more, k))))

def all_marks(ks: List<&2, Sm.Name()>) -> {V.Marks.of(ks) == Sb.Names.all(ks, True{}, Nm.Trie.empty{}) : Nm.Trie<Bool>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      Equal.cong(Nm.Trie<Bool>, Nm.Trie<Bool>, s => Nm.Trie.set(Bool, j, Some{True{}}, s), V.Marks.of(rest), Sb.Names.all(rest, True{}, Nm.Trie.empty{}), all_marks(rest))

# The defs
# --------

def made_def(m: Maybe<&2, Bool>, h: Bool, +plain: Bool, +k: Sm.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +s: Nm.Trie<Bool>, +r: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>, +em: {Nm.Trie.get(Bool, k, s) == m : Maybe<&2, Bool>},
  e: {Maybe.is_some(&2, Bool, m) == h : Bool}, ih: Hd.Heads(Sb.Defs.small(r, s, plain), r2)) -> Hd.Heads(Sb.Defs.small(D.Defs.keep.if(h, Bk.Def{k, T, v, o}, r), s, plain), Sm.Of.put(m, k, T, v, o, r2)):
  match m h:
    case None{} False{}:
      ih
    case Some{True{}} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, s), Some{True{}}, em) : Hd.Heads(Con{Sl.Def.headed(Bool.not(Sb.Mark.is_real(_)), plain, k, T, v, o), Sb.Defs.small(r, s, plain)}, Con{Bk.Def{k, T, v, o}, r2})
      ({==}, {==}, Hd.BodyOf.same{{==}}, ih)
    case Some{False{}} True{}:
      %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, s), Some{False{}}, em) : Hd.Heads(Con{Sl.Def.headed(Bool.not(Sb.Mark.is_real(_)), plain, k, T, v, o), Sb.Defs.small(r, s, plain)}, Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, r2})
      ({==}, {==}, Hd.BodyOf.same{{==}}, ih)
    case None{} True{}:
      K.ff(Hd.Heads(Sb.Defs.small(Con{Bk.Def{k, T, v, o}, r}, s, plain), r2), e)
    case Some{b} False{}:
      K.ff(Hd.Heads(Sb.Defs.small(r, s, plain), Sm.Of.put(Some{b}, k, T, v, o, r2)), Equal.sym(Bool, True{}, False{}, e))

def made_go(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, +ks: List<&2, Sm.Name()>, +plain: Bool, +asked: List<&2, Sm.Name()>, +shown: List<&2, Sm.Name()>, +more: List<&2, Sm.Name()>,
  +es: {s == Sb.Small.marks(asked, shown, more) : Nm.Trie<Bool>}, +ek: {ks == Sb.Small.names(asked, shown, more) : List<&2, Sm.Name()>}) -> Hd.Heads(Sb.Defs.small(D.Defs.keep(ds, ks), s, plain), Sm.Small.of(s, ds)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      made_def(Nm.Trie.get(Bool, k, s), Th.Names.has(ks, k), plain, k, T, v, o, s, D.Defs.keep(rest, ks), Sm.Small.of(s, rest), {==},
        (%Equal.sym(Nm.Trie<Bool>, s, Sb.Small.marks(asked, shown, more), es) : {Y.Marks.has(k, _) == Th.Names.has(ks, k) : Bool};
          %Equal.sym(List<&2, Sm.Name()>, ks, Sb.Small.names(asked, shown, more), ek) : {Y.Marks.has(k, Sb.Small.marks(asked, shown, more)) == Th.Names.has(_, k) : Bool};
          small_has(asked, shown, more, k)),
        made_go(rest, s, ks, plain, asked, shown, more, es, ek))

def made(-x: Sh.Shelf, +ds: List<&2, Bk.Def>, p: Sp.Shelf.For<x, ds>, +asked: List<&2, Sm.Name()>, +shown: List<&2, Sm.Name()>, +more: List<&2, Sm.Name()>) -> Made(Sb.Small.book(x, asked, shown, more), ds):
  +ks = Sb.Small.names(asked, shown, more)
  +s = Sb.Small.marks(asked, shown, more)
  +e = {(%all_marks(ks) : {Sh.Shelf.take(x, ks, _) == D.Defs.keep(ds, ks) : List<&2, Bk.Def>}; Ss.take(x, ds, p, ks)) : {Sb.Shelf.names(x, ks) == D.Defs.keep(ds, ks) : List<&2, Bk.Def>}}
  %Equal.sym(List<&2, Bk.Def>, Sb.Shelf.names(x, ks), D.Defs.keep(ds, ks), e) : Hd.Heads(Sb.Defs.made(_, s), Sm.Small.of(s, ds))
  made_go(ds, s, ks, Sb.Defs.is_open(D.Defs.keep(ds, ks), s), asked, shown, more, {==}, {==})

def made_law() -> Law.Made():
  +x => +ds => p => +asked => +shown => +more => made(x, ds, p, asked, shown, more)
