import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./costs_want.bend as Wa
import ./solver_checks.bend as Cs
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_over.bend as Ov
import ./solver_part.bend as Pt
import ./solver_plain.bend as Pl
import ./solver_reach.bend as Re
import ./solver_rest.bend as R
import ./solver_shelf.bend as Sf
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd

# A question that the marks say rests on a hole has a hole in its part
# ====================================================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def there_apart_if(b: Bool, +k: Name(), +there: Names(), +r: Names(), hk: {b == True{} : Bool} -> {Th.Names.has(r, k) == False{} : Bool}, h: {Sl.Names.apart(there, r) == True{} : Bool}) -> {Sl.Names.apart(V.Names.known.if(b, k, there), r) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(r, k), False{}, hk({==})) : {Bool.and(Bool.not(_), Sl.Names.apart(there, r)) == b : Bool}
      h
    case False{}:
      h

def index_get(x: Y.Index, +k: Name(), h: {V.Index.has(x, k) == True{} : Bool}) -> {Maybe.is_some(&2, Names(), Nm.Trie.get(Names(), k, Re.Ix.refs(x))) == True{} : Bool}:
  match x:
    case Y.Index{_, _}:
      h

def some_has(m: Maybe<&2, Names()>, +ds: Defs(), +k: Name(), e: {Re.Spec(ds, k) == m : Maybe<&2, Names()>}, h: {Maybe.is_some(&2, Names(), m) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}:
  match m:
    case Some{js}:
      Re.spec_some(ds, k, js, e)
    case None{}:
      K.ff({Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}, h)

# what the index has is a def of the book
def index_has(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +k: Name(), h: {V.Index.has(Sh.Shelf.x(x), k) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}:
  some_has(Re.Spec(ds, k), ds, k, {==}, (%Sf.serves(x, ds, sf, k) : {Maybe.is_some(&2, Names(), _) == True{} : Bool}; index_get(Sh.Shelf.x(x), k, h)))

# r: the part with the names around it that no def has. An open name with a def is not in the part, so it is not in r
def not_in(+book: Defs(), +open: Names(), +w: Cs.Terms(), +ks: Names(), +k: Name(), +hk: {Th.Names.has(ks, k) == False{} : Bool}, +hd: {Th.Names.has(Sl.Defs.names(book), k) == True{} : Bool}) -> {Th.Names.has(H.Outer(D.Instance{book, open}, w, ks), k) == False{} : Bool}:
  %Equal.sym(Bool, Th.Names.has(H.Outer(D.Instance{book, open}, w, ks), k), Th.Names.has(ks, k), O.defs_same(H.Kept(D.Instance{book, open}, w, ks), H.Known(book), ks, k, H.is_known(book, k, hd))) : {_ == False{} : Bool}
  hk

def there_out(xs: Names(), +book: Defs(), +open: Names(), +w: Cs.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +ap: {Sl.Names.apart(xs, ks) == True{} : Bool}) -> {Sl.Names.apart(V.Names.there(xs, Sh.Shelf.x(x)), H.Outer(D.Instance{book, open}, w, ks)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      there_apart_if(V.Index.has(Sh.Shelf.x(x), k), k, V.Names.there(rest, Sh.Shelf.x(x)), H.Outer(D.Instance{book, open}, w, ks),
        y => not_in(book, open, w, ks, k, Ov.not_true(Th.Names.has(ks, k), K.and.l(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks), ap)),
          (%H.fill_names(book, open, w) : {Th.Names.has(_, k) == True{} : Bool}; index_has(x, D.Defs.fill(book, open, w), sf, k, y))),
        there_out(rest, book, open, w, x, sf, ks, K.and.r(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks), ap)))

def marked_if(m: Bool, h: Bool, no: K.No(m) -> K.No(h)) -> K.Yes.of2(h, m):
  match m h:
    case _ False{}:
      {==}
    case True{} True{}:
      {==}
    case False{} True{}:
      K.ft({m == h : Bool}, no({==}))

def marked(+book: Defs(), +open: Names(), +w: Cs.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +hk: O.In(ks, Pt.C(x, ks))) -> Wa.Marked(ks, x, open, V.Open.over(open, x)):
  +t1: D.Instance = D.Instance{book, open}
  marked_if(V.Part.meets(V.Names.part(ks, x), open), Y.Names.meet(ks, V.Open.over(open, x)), y => (+ds = D.Defs.fill(book, open, w); +c = Pt.C(x, ks); +r = H.Outer(t1, w, c); +ap = there_out(open, book, open, w, x, sf, c, Pl.meets_apart(V.Names.part(ks, x), open, Pt.marked(x, ds, sf, ks), y)); +wi = H.outer_within(t1, w, c, Cs.rest_closed(book, open, w, x, sf, ks)); Ov.meet_no(ks, r, V.Open.over(open, x), Ov.over_there(open, x, ds, sf, r, Pl.flip(V.Names.there(open, Sh.Shelf.x(x)), r, ap), (%H.outer_keep(t1, w, c) : K.Yes(Sl.Defs.within(_, r)); wi)), R.in_trans(ks, c, r, hk, O.defs_tail(H.Kept(t1, w, c), H.Known(book), c, r, O.in_self(r))))))
