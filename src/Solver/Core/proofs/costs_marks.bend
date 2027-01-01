import Base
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
import ./ctx.bend as Ctx
import ../../../Shared/proofs/bools.bend as Bo

# A question that the marks say rests on a hole has a hole in its part
# ====================================================================

def some_has(m: Maybe<&2, Ctx.Names()>, +ds: Ctx.Defs(), +k: Ctx.Name(), e: {Re.Spec(ds, k) == m : Maybe<&2, Ctx.Names()>}, h: Bo.True(Maybe.is_some(&2, Ctx.Names(), m))) -> Bo.True(Th.Names.has(Sl.Defs.names(ds), k)):
  match m:
    case Some{js}:
      Re.spec_some(ds, k, js, e)
    case None{}:
      K.ff(Bo.True(Th.Names.has(Sl.Defs.names(ds), k)), h)

def index_get(x: Y.Index, +k: Ctx.Name(), h: Bo.True(V.Index.has(x, k))) -> Bo.True(Maybe.is_some(&2, Ctx.Names(), Nm.Trie.get(Ctx.Names(), k, Re.Ix.refs(x)))):
  match x:
    case Y.Index{_, _}:
      h

# what the index has is a def of the book
def index_has(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +k: Ctx.Name(), h: Bo.True(V.Index.has(Sh.Shelf.x(x), k))) -> Bo.True(Th.Names.has(Sl.Defs.names(ds), k)):
  some_has(Re.Spec(ds, k), ds, k, {==}, (%Sf.serves(x, ds, sf, k) : Bo.True(Maybe.is_some(&2, Ctx.Names(), _)); index_get(Sh.Shelf.x(x), k, h)))

# r: the part with the names around it that no def has. An open name with a def is not in the part, so it is not in r
def not_in(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Cs.Terms(), +ks: Ctx.Names(), +k: Ctx.Name(), +hk: Bo.False(Th.Names.has(ks, k)), +hd: Bo.True(Th.Names.has(Sl.Defs.names(book), k))) -> Bo.False(Th.Names.has(H.Outer(D.Instance{book, open}, w, ks), k)):
  %Equal.sym(Bool, Th.Names.has(H.Outer(D.Instance{book, open}, w, ks), k), Th.Names.has(ks, k), O.defs_same(H.Kept(D.Instance{book, open}, w, ks), H.Known(book), ks, k, H.is_known(book, k, hd))) : Bo.False(_)
  hk

def there_apart_if(b: Bool, +k: Ctx.Name(), +there: Ctx.Names(), +r: Ctx.Names(), hk: Bo.True(b) -> Bo.False(Th.Names.has(r, k)), h: Bo.True(Sl.Names.apart(there, r))) -> Bo.True(Sl.Names.apart(V.Names.known.if(b, k, there), r)):
  match b:
    case True{}:
      %Equal.sym(Bool, Th.Names.has(r, k), False{}, hk({==})) : Bo.True(Bool.and(Bool.not(_), Sl.Names.apart(there, r)))
      h
    case False{}:
      h

def there_out(xs: Ctx.Names(), +book: Ctx.Defs(), +open: Ctx.Names(), +w: Cs.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Ctx.Names(), +ap: Bo.True(Sl.Names.apart(xs, ks))) -> Bo.True(Sl.Names.apart(V.Names.there(xs, Sh.Shelf.x(x)), H.Outer(D.Instance{book, open}, w, ks))):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      there_apart_if(V.Index.has(Sh.Shelf.x(x), k), k, V.Names.there(rest, Sh.Shelf.x(x)), H.Outer(D.Instance{book, open}, w, ks),
        y => not_in(book, open, w, ks, k, K.not.t(Th.Names.has(ks, k), K.and.l(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks), ap)),
          (%H.fill_names(book, open, w) : Bo.True(Th.Names.has(_, k)); index_has(x, D.Defs.fill(book, open, w), sf, k, y))),
        there_out(rest, book, open, w, x, sf, ks, K.and.r(Bool.not(Th.Names.has(ks, k)), Sl.Names.apart(rest, ks), ap)))

# ks: names of the book. When no hole is in their part, no one of them has a mark
def no_mark(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Cs.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Ctx.Names(), +hk: O.In(ks, Pt.C(x, ks)), +no: Bo.False(V.Part.meets(V.Names.part(ks, x), open))) -> Bo.False(Y.Names.meet(ks, V.Open.over(open, x))):
  +ds = D.Defs.fill(book, open, w)
  +c = Pt.C(x, ks)
  +r = H.Outer(D.Instance{book, open}, w, c)
  +ap = there_out(open, book, open, w, x, sf, c, Pl.meets_apart(V.Names.part(ks, x), open, Pt.marked(x, ds, sf, ks), no))
  +wi = H.outer_within(D.Instance{book, open}, w, c, Cs.rest_closed(book, open, w, x, sf, ks))
  Ov.meet_no(ks, r, V.Open.over(open, x),
    Ov.over_there(open, x, ds, sf, r, Pl.flip(V.Names.there(open, Sh.Shelf.x(x)), r, ap), (%H.outer_keep(D.Instance{book, open}, w, c) : Bo.True(Sl.Defs.within(_, r)); wi)),
    R.in_trans(ks, c, r, hk, O.defs_tail(H.Kept(D.Instance{book, open}, w, c), H.Known(book), c, r, O.in_self(r))))

def marked_if(m: Bool, h: Bool, no: Bo.False(m) -> Bo.False(h)) -> Bo.True(Bool.or(Bool.not(h), m)):
  match m h:
    case _ False{}:
      {==}
    case True{} True{}:
      {==}
    case False{} True{}:
      K.ft(Bo.True(False{}), no({==}))

def marked(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Cs.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Ctx.Names(), +hk: O.In(ks, Pt.C(x, ks))) -> Wa.Marked(ks, x, open, V.Open.over(open, x)):
  marked_if(V.Part.meets(V.Names.part(ks, x), open), Y.Names.meet(ks, V.Open.over(open, x)), y => no_mark(book, open, w, x, sf, ks, hk, y))
