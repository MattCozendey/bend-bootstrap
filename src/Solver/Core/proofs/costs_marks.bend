import Base
import ../../../Shared/shared.bend as Sd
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
import ./edit_refs.bend as Er
import ./solver_check.bend as Ck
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

def there_out(xs: Names(), +book: Defs(), +open: Names(), +w: Cs.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +ap: {Sl.Names.apart(xs, ks) == True{} : Bool}) -> {Sl.Names.apart(V.Names.there(xs, Sh.Shelf.x(x)), H.Outer(D.Instance{book, open}, w, ks)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      there_apart_if(V.Index.has(Sh.Shelf.x(x), k), k, V.Names.there(rest, Sh.Shelf.x(x)), H.Outer(D.Instance{book, open}, w, ks),
        y => (%Equal.sym(Bool, Th.Names.has(H.Outer(D.Instance{book, open}, w, ks), k), Th.Names.has(ks, k), O.defs_same(H.Kept(D.Instance{book, open}, w, ks), H.Known(book), ks, k, H.is_known(book, k, (%H.fill_names(book, open, w) : {Th.Names.has(_, k) == True{} : Bool}; By.maybe.of(Names(), Re.Spec(D.Defs.fill(book, open, w), k), m => @h2: {Maybe.is_some(&2, Names(), m) == True{} : Bool} -> {Th.Names.has(Sl.Defs.names(D.Defs.fill(book, open, w)), k) == True{} : Bool}, e => h2 => K.ff({Th.Names.has(Sl.Defs.names(D.Defs.fill(book, open, w)), k) == True{} : Bool}, h2), js => e => h2 => Re.spec_some(D.Defs.fill(book, open, w), k, js, e))((%Sf.serves(x, D.Defs.fill(book, open, w), sf, k) : {Maybe.is_some(&2, Names(), _) == True{} : Bool}; {\{Y.Index: _ => _ => h3 => h3; \{}} : @x2: Y.Index -> @h3: {V.Index.has(x2, k) == True{} : Bool} -> {Maybe.is_some(&2, Names(), Nm.Trie.get(Names(), k, Re.Ix.refs(x2))) == True{} : Bool}}(Sh.Shelf.x(x), y))))))) : {_ == False{} : Bool}; Ov.not_true(Th.Names.has(ks, k), K.and.l(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks), ap))),
        there_out(rest, book, open, w, x, sf, ks, K.and.r(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks), ap)))

def marked_if(m: Bool, h: Bool, no: {m == False{} : Bool} -> {h == False{} : Bool}) -> {Bool.or(Bool.not(h), m) == True{} : Bool}:
  match m h:
    case _ False{}:
      {==}
    case True{} True{}:
      {==}
    case False{} True{}:
      K.ft({m == h : Bool}, no({==}))

def marked(+book: Defs(), +open: Names(), +w: Cs.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +hk: O.In(ks, Pt.C(x, ks))) -> Wa.Marked(ks, x, open, V.Open.over(open, x)):
  marked_if(V.Part.meets(V.Names.part(ks, x), open), Y.Names.meet(ks, V.Open.over(open, x)), y => (+ds = D.Defs.fill(book, open, w); +c = Pt.C(x, ks); +r = H.Outer(D.Instance{book, open}, w, c); +ap = there_out(open, book, open, w, x, sf, c, Pl.meets_apart(V.Names.part(ks, x), open, Pt.marked(x, ds, sf, ks), y)); +wi = H.outer_within(D.Instance{book, open}, w, c, Cs.rest_closed(book, open, w, x, sf, ks)); Ov.meet_no(ks, r, V.Open.over(open, x), Ov.over_there(open, x, ds, sf, r, Pl.flip(V.Names.there(open, Sh.Shelf.x(x)), r, ap), (%H.outer_keep(D.Instance{book, open}, w, c) : {Sl.Defs.within(_, r) == True{} : Bool}; wi)), R.in_trans(ks, c, r, hk, O.defs_tail(H.Kept(D.Instance{book, open}, w, c), H.Known(book), c, r, O.in_self(r))))))
