import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_parts.bend as Pa
import ./solver_loop.bend as Lp
import ./solver_reach.bend as Re
import ./solver_rest.bend as R
import ./solver_shelf.bend as Sf
import ./ctx.bend as Ctx

# The part that the solver takes for some names
# =============================================

def P(+x: Sh.Shelf, +ks: Ctx.Names()) -> V.Part:
  V.Names.part(ks, x)

def C(+x: Sh.Shelf, +ks: Ctx.Names()) -> Ctx.Names():
  Sp.Part.ks(P(x, ks))

# a part has the names of Rest.names, and its set is the one of its list
type Same<-ds: Ctx.Defs(), -ks: Ctx.Names(), -p: V.Part> is Data:
  Same{e: {p == V.Part.of(Sp.Part.ks(p)) : V.Part}, less: O.In(Sp.Part.ks(p), R.Of(ds, ks)), more: O.In(R.Of(ds, ks), Sp.Part.ks(p))}

def same_seen(-ds: Ctx.Defs(), -ks: Ctx.Names(), -m: Maybe<&2, Y.Seen>, -rest: Unit -> V.Part, h: Lp.Reached<ds, ks, m>) -> Same<ds, ks, V.Part.seen(m, rest)>:
  match h:
    case Lp.Reached{+r, e, less, more}:
      %Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r, V.Marks.of(r)}}, e) : Same<ds, ks, V.Part.seen(_, rest)>
      Same{{==}, less, more}

def same(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> Same<ds, ks, P(x, ks)>:
  same_seen(ds, ks, Y.Index.reach(Sh.Shelf.x(x), ks), u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(ks))), Lp.reached(x, ds, sf, ks))

def same_is(-ds: Ctx.Defs(), -ks: Ctx.Names(), -p: V.Part, x: Same<ds, ks, p>) -> {p == V.Part.of(Sp.Part.ks(p)) : V.Part}:
  match x:
    case Same{e, _, _}:
      e

def same_less(-ds: Ctx.Defs(), -ks: Ctx.Names(), -p: V.Part, x: Same<ds, ks, p>) -> O.In(Sp.Part.ks(p), R.Of(ds, ks)):
  match x:
    case Same{_, l, _}:
      l

def same_more(-ds: Ctx.Defs(), -ks: Ctx.Names(), -p: V.Part, x: Same<ds, ks, p>) -> O.In(R.Of(ds, ks), Sp.Part.ks(p)):
  match x:
    case Same{_, _, m}:
      m

def part_is(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> {P(x, ks) == V.Part.of(C(x, ks)) : V.Part}:
  same_is(ds, ks, P(x, ks), same(x, ds, sf, ks))

def less(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> O.In(C(x, ks), R.Of(ds, ks)):
  same_less(ds, ks, P(x, ks), same(x, ds, sf, ks))

def more(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> O.In(R.Of(ds, ks), C(x, ks)):
  same_more(ds, ks, P(x, ks), same(x, ds, sf, ks))

def marked(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> Sp.Part.Marked(P(x, ks)):
  %Equal.sym(V.Part, P(x, ks), V.Part.of(C(x, ks)), part_is(x, ds, sf, ks)) : Sp.Part.Marked(_)
  {==}

def keep_is(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> {D.Defs.keep(ds, C(x, ks)) == D.Defs.keep(ds, R.Of(ds, ks)) : Ctx.Defs()}:
  Re.keep_same(ds, C(x, ks), R.Of(ds, ks), less(x, ds, sf, ks), more(x, ds, sf, ks))

# the defs that the part takes from the shelf
def book_is(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> {V.Part.book(P(x, ks), x) == D.Defs.keep(ds, C(x, ks)) : Ctx.Defs()}:
  %Equal.sym(V.Part, P(x, ks), V.Part.of(C(x, ks)), part_is(x, ds, sf, ks)) : {V.Part.book(_, x) == D.Defs.keep(ds, C(x, ks)) : Ctx.Defs()}
  Sf.take(x, ds, sf, C(x, ks))

# the four facts of a part
# ------------------------

def closed(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> {Cl.Defs.closed(D.Defs.keep(ds, C(x, ks)), V.Marks.of(C(x, ks)), H.Known(ds)) == True{} : Bool}:
  %Equal.sym(Ctx.Defs(), D.Defs.keep(ds, C(x, ks)), D.Defs.keep(ds, R.Of(ds, ks)), keep_is(x, ds, sf, ks)) : {Cl.Defs.closed(_, V.Marks.of(C(x, ks)), H.Known(ds)) == True{} : Bool}
  Re.all_more(D.Defs.keep(ds, R.Of(ds, ks)), R.Of(ds, ks), C(x, ks), ds, Pa.cover_sub(R.Of(ds, ks), C(x, ks), Sl.Defs.names(ds), more(x, ds, sf, ks)), R.names_closed(ds, ks))

def asked(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +h: {Th.Names.has(ks, k) == True{} : Bool}, +hd: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Th.Names.has(C(x, ks), k) == True{} : Bool}:
  O.has_in(R.Of(ds, ks), C(x, ks), k, more(x, ds, sf, ks), R.names_asked(ds, ks, k, h, hd))

def known(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> O.In(C(x, ks), Sl.Defs.names(ds)):
  Re.in_two(C(x, ks), R.Of(ds, ks), Sl.Defs.names(ds), less(x, ds, sf, ks), Pa.names_known(ds, ks))

# the part is in each closed list that has the asked names of the book
def least(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +r: Ctx.Names(), +hc: {Cl.Defs.closed(D.Defs.keep(ds, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool}) -> O.In(C(x, ks), r):
  Re.in_two(C(x, ks), R.Of(ds, ks), r, less(x, ds, sf, ks), Pa.closed_less(ds, ks, r, hc, cv))

# so the part of names of a part is in that part
def inner(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names(), +all: Ctx.Names(), +h: O.In(ks, C(x, all))) -> O.In(C(x, ks), C(x, all)):
  least(x, ds, sf, ks, C(x, all), closed(x, ds, sf, all), Pa.cover_sub(ks, C(x, all), Sl.Defs.names(ds), h))

def keep_names_if(b: Bool, +n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, +kept: Ctx.Defs(), +r: Ctx.Names(), e: {Th.Names.has(r, n) == b : Bool}, ih: O.In(Sl.Defs.names(kept), r)) -> O.In(Sl.Defs.names(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, kept)), r):
  match b:
    case True{}:
      K.and.i(Th.Names.has(r, n), Th.Names.within(Sl.Defs.names(kept), r), e, ih)
    case False{}:
      ih

def keep_names(ds: Ctx.Defs(), +r: Ctx.Names()) -> O.In(Sl.Defs.names(D.Defs.keep(ds, r)), r):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      keep_names_if(Th.Names.has(r, n), n, T, v, o, D.Defs.keep(rest, r), r, {==}, keep_names(rest, r))

# All that the defs of a part name: they name nothing else, and each name of it that a def has is in the part
# ----------------------------------------------------------------------------------------------------------
