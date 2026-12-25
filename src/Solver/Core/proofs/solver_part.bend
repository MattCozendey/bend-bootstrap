import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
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

# The part that the solver takes for some names
# =============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def P(+x: Sh.Shelf, +ks: Names()) -> V.Part:
  V.Names.part(ks, x)

def C(+x: Sh.Shelf, +ks: Names()) -> Names():
  Sp.Part.ks(P(x, ks))

# a part has the names of Rest.names, and its set is the one of its list
type Same<-ds: Defs(), -ks: Names(), -p: V.Part> is Data:
  Same{e: {p == V.Part.of(Sp.Part.ks(p)) : V.Part}, less: O.In(Sp.Part.ks(p), R.Of(ds, ks)), more: O.In(R.Of(ds, ks), Sp.Part.ks(p))}

def same_seen(-ds: Defs(), -ks: Names(), -m: Maybe<&2, Y.Seen>, -rest: Unit -> V.Part, h: Lp.Reached<ds, ks, m>) -> Same<ds, ks, V.Part.seen(m, rest)>:
  match h:
    case Lp.Reached{+r, e, less, more}:
      %Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r, V.Marks.of(r)}}, e) : Same<ds, ks, V.Part.seen(_, rest)>
      Same{{==}, less, more}

def same(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> Same<ds, ks, P(x, ks)>:
  same_seen(ds, ks, Y.Index.reach(Sh.Shelf.x(x), ks), u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(ks))), Lp.reached(x, ds, sf, ks))

def same_is(-ds: Defs(), -ks: Names(), -p: V.Part, x: Same<ds, ks, p>) -> {p == V.Part.of(Sp.Part.ks(p)) : V.Part}:
  match x:
    case Same{e, _, _}:
      e

def same_less(-ds: Defs(), -ks: Names(), -p: V.Part, x: Same<ds, ks, p>) -> O.In(Sp.Part.ks(p), R.Of(ds, ks)):
  match x:
    case Same{_, l, _}:
      l

def same_more(-ds: Defs(), -ks: Names(), -p: V.Part, x: Same<ds, ks, p>) -> O.In(R.Of(ds, ks), Sp.Part.ks(p)):
  match x:
    case Same{_, _, m}:
      m

def part_is(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> {P(x, ks) == V.Part.of(C(x, ks)) : V.Part}:
  same_is(ds, ks, P(x, ks), same(x, ds, sf, ks))

def less(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> O.In(C(x, ks), R.Of(ds, ks)):
  same_less(ds, ks, P(x, ks), same(x, ds, sf, ks))

def more(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> O.In(R.Of(ds, ks), C(x, ks)):
  same_more(ds, ks, P(x, ks), same(x, ds, sf, ks))

def marked(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> Sp.Part.Marked(P(x, ks)):
  %Equal.sym(V.Part, P(x, ks), V.Part.of(C(x, ks)), part_is(x, ds, sf, ks)) : Sp.Part.Marked(_)
  {==}

def keep_is(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> {D.Defs.keep(ds, C(x, ks)) == D.Defs.keep(ds, R.Of(ds, ks)) : Defs()}:
  Re.keep_same(ds, C(x, ks), R.Of(ds, ks), less(x, ds, sf, ks), more(x, ds, sf, ks))

# the defs that the part takes from the shelf
def book_is(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> {V.Part.book(P(x, ks), x) == D.Defs.keep(ds, C(x, ks)) : Defs()}:
  %Equal.sym(V.Part, P(x, ks), V.Part.of(C(x, ks)), part_is(x, ds, sf, ks)) : {V.Part.book(_, x) == D.Defs.keep(ds, C(x, ks)) : Defs()}
  Sf.take(x, ds, sf, C(x, ks))

# the four facts of a part
# ------------------------

def closed(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> {Cl.Defs.closed(D.Defs.keep(ds, C(x, ks)), V.Marks.of(C(x, ks)), H.Known(ds)) == True{} : Bool}:
  %Equal.sym(Defs(), D.Defs.keep(ds, C(x, ks)), D.Defs.keep(ds, R.Of(ds, ks)), keep_is(x, ds, sf, ks)) : {Cl.Defs.closed(_, V.Marks.of(C(x, ks)), H.Known(ds)) == True{} : Bool}
  Re.all_more(D.Defs.keep(ds, R.Of(ds, ks)), R.Of(ds, ks), C(x, ks), ds, Pa.cover_sub(R.Of(ds, ks), C(x, ks), Sl.Defs.names(ds), more(x, ds, sf, ks)), R.names_closed(ds, ks))

def asked(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +k: List<&2, Word(8n)>, +h: {Th.Names.has(ks, k) == True{} : Bool}, +hd: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Th.Names.has(C(x, ks), k) == True{} : Bool}:
  O.has_in(R.Of(ds, ks), C(x, ks), k, more(x, ds, sf, ks), R.names_asked(ds, ks, k, h, hd))

def known(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> O.In(C(x, ks), Sl.Defs.names(ds)):
  Re.in_two(C(x, ks), R.Of(ds, ks), Sl.Defs.names(ds), less(x, ds, sf, ks), Pa.names_known(ds, ks))

# the part is in each closed list that has the asked names of the book
def least(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +r: Names(), +hc: {Cl.Defs.closed(D.Defs.keep(ds, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool}) -> O.In(C(x, ks), r):
  Re.in_two(C(x, ks), R.Of(ds, ks), r, less(x, ds, sf, ks), Pa.closed_less(ds, ks, r, hc, cv))

# so the part of names of a part is in that part
def inner(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +all: Names(), +h: O.In(ks, C(x, all))) -> O.In(C(x, ks), C(x, all)):
  least(x, ds, sf, ks, C(x, all), closed(x, ds, sf, all), Pa.cover_sub(ks, C(x, all), Sl.Defs.names(ds), h))

def keep_names_if(b: Bool, +n: List<&2, Word(8n)>, -T: Bk.Term, -v: Bk.Term, -o: Bool, +kept: Defs(), +r: Names(), e: {Th.Names.has(r, n) == b : Bool}, ih: O.In(Sl.Defs.names(kept), r)) -> O.In(Sl.Defs.names(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, kept)), r):
  match b:
    case True{}:
      K.and.i(Th.Names.has(r, n), Th.Names.within(Sl.Defs.names(kept), r), e, ih)
    case False{}:
      ih

def keep_names(ds: Defs(), +r: Names()) -> O.In(Sl.Defs.names(D.Defs.keep(ds, r)), r):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      keep_names_if(Th.Names.has(r, n), n, T, v, o, D.Defs.keep(rest, r), r, {==}, keep_names(rest, r))

def inner_kept(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +all: Names(), +h: O.In(ks, C(x, all))) -> O.In(Sl.Defs.names(D.Defs.keep(ds, C(x, ks))), C(x, all)):
  Re.in_two(Sl.Defs.names(D.Defs.keep(ds, C(x, ks))), C(x, ks), C(x, all), keep_names(ds, C(x, ks)), inner(x, ds, sf, ks, all, h))

# All that the defs of a part name: they name nothing else, and each name of it that a def has is in the part
# ----------------------------------------------------------------------------------------------------------

def Named(xs: Defs()) -> Names():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{_, +T, +v, _}, rest}:
      Re.Join(Re.Ns(T, v), Named(rest))

def named_within(xs: Defs(), +js: Names(), +h: O.In(Named(xs), js)) -> {Sl.Defs.within(xs, js) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      +g = Re.join_in_l(Re.Ns(T, v), Named(rest), js, h)
      K.and.i(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(rest, js),
        K.and.i(Sl.Term.within(T, js), Sl.Term.within(v, js), Re.sn_within(T, Re.Sn(v, Nil{}), js, g), Re.sn_within(v, Nil{}, js, Re.sn_tail(T, Re.Sn(v, Nil{}), js, g))),
        named_within(rest, js, Re.join_in_r(Re.Ns(T, v), Named(rest), js, h)))

def named_cover(xs: Defs(), +r: Names(), +ds: Defs(), +c: Re.AllClosed(xs, r, ds)) -> Re.Cov(Named(xs), r, ds):
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +m = V.Marks.of(r)
      +kn = H.Known(ds)
      Re.join_cover(Re.Ns(T, v), Named(rest), r, ds, Re.ns_cover(T, v, n, o, rest, r, ds, c),
        named_cover(rest, r, ds, K.and.r(Cl.Term.closed(v, m, kn), Cl.Defs.closed(rest, m, kn), K.and.r(Cl.Term.closed(T, m, kn), Bool.and(Cl.Term.closed(v, m, kn), Cl.Defs.closed(rest, m, kn)), c))))

type Held<-ds: Defs(), -cs: Names()> is Data:
  Held{js: Names(), within: {Sl.Defs.within(D.Defs.keep(ds, cs), js) == True{} : Bool}, cover: {R.Cover(js, cs, Sl.Defs.names(ds)) == True{} : Bool}}

def held(+x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names()) -> Held<ds, C(x, ks)>:
  +xs = D.Defs.keep(ds, C(x, ks))
  Held{Named(xs), named_within(xs, Named(xs), O.in_self(Named(xs))), named_cover(xs, C(x, ks), ds, closed(x, ds, sf, ks))}
