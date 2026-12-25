import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_parts.bend as Pa
import ./solver_reach.bend as Re
import ./solver_rest.bend as R

# The part that the solver takes for some names
# =============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def P(+ds: Defs(), +ks: Names()) -> V.Part:
  V.Names.part(ks, Y.Index.of(ds))

def C(+ds: Defs(), +ks: Names()) -> Names():
  V.Part.names(P(ds, ks))

# a part has the names of Rest.names, and its set is the one of its list
type Same<-ds: Defs(), -ks: Names(), -p: V.Part> is Data:
  Same{e: {p == V.Part.of(V.Part.names(p)) : V.Part}, less: O.In(V.Part.names(p), R.Of(ds, ks)), more: O.In(R.Of(ds, ks), V.Part.names(p))}

def same_seen(-ds: Defs(), -ks: Names(), -m: Maybe<&2, Y.Seen>, -rest: Unit -> V.Part, h: Re.Reached<ds, ks, m>) -> Same<ds, ks, V.Part.seen(m, rest)>:
  match h:
    case Re.Reached{+r, e, less, more}:
      %Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r, V.Marks.of(r)}}, e) : Same<ds, ks, V.Part.seen(_, rest)>
      Same{{==}, less, more}

def same(+ds: Defs(), +ks: Names()) -> Same<ds, ks, P(ds, ks)>:
  same_seen(ds, ks, Y.Index.reach(Y.Index.of(ds), ks), u => V.Part.of(Y.Rest.names(Y.Index.ds(Y.Index.of(ds)), V.Marks.of(ks))), Re.reached(ds, ks))

def part_is(+ds: Defs(), +ks: Names()) -> {P(ds, ks) == V.Part.of(C(ds, ks)) : V.Part}:
  match same(ds, ks):
    case Same{e, _, _}:
      e

def less(+ds: Defs(), +ks: Names()) -> O.In(C(ds, ks), R.Of(ds, ks)):
  match same(ds, ks):
    case Same{_, l, _}:
      l

def more(+ds: Defs(), +ks: Names()) -> O.In(R.Of(ds, ks), C(ds, ks)):
  match same(ds, ks):
    case Same{_, _, m}:
      m

def keep_is(+ds: Defs(), +ks: Names()) -> {D.Defs.keep(ds, C(ds, ks)) == D.Defs.keep(ds, R.Of(ds, ks)) : Defs()}:
  Re.keep_same(ds, C(ds, ks), R.Of(ds, ks), less(ds, ks), more(ds, ks))

# the four facts of a part
# ------------------------

def closed(+ds: Defs(), +ks: Names()) -> {Cl.Defs.closed(D.Defs.keep(ds, C(ds, ks)), V.Marks.of(C(ds, ks)), H.Known(ds)) == True{} : Bool}:
  %Equal.sym(Defs(), D.Defs.keep(ds, C(ds, ks)), D.Defs.keep(ds, R.Of(ds, ks)), keep_is(ds, ks)) : {Cl.Defs.closed(_, V.Marks.of(C(ds, ks)), H.Known(ds)) == True{} : Bool}
  Re.all_more(D.Defs.keep(ds, R.Of(ds, ks)), R.Of(ds, ks), C(ds, ks), ds, Pa.cover_sub(R.Of(ds, ks), C(ds, ks), Sl.Defs.names(ds), more(ds, ks)), R.names_closed(ds, ks))

def asked(+ds: Defs(), +ks: Names(), +k: List<&2, Word(8n)>, +h: {Th.Names.has(ks, k) == True{} : Bool}, +hd: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Th.Names.has(C(ds, ks), k) == True{} : Bool}:
  O.has_in(R.Of(ds, ks), C(ds, ks), k, more(ds, ks), R.names_asked(ds, ks, k, h, hd))

def known(+ds: Defs(), +ks: Names()) -> O.In(C(ds, ks), Sl.Defs.names(ds)):
  Re.in_two(C(ds, ks), R.Of(ds, ks), Sl.Defs.names(ds), less(ds, ks), Pa.names_known(ds, ks))

# the part is in each closed list that has the asked names of the book
def least(+ds: Defs(), +ks: Names(), +r: Names(), +hc: {Cl.Defs.closed(D.Defs.keep(ds, r), V.Marks.of(r), H.Known(ds)) == True{} : Bool}, +cv: {R.Cover(ks, r, Sl.Defs.names(ds)) == True{} : Bool}) -> O.In(C(ds, ks), r):
  Re.in_two(C(ds, ks), R.Of(ds, ks), r, less(ds, ks), Pa.closed_less(ds, ks, r, hc, cv))

# so the part of names of a part is in that part
def inner(+ds: Defs(), +ks: Names(), +all: Names(), +h: O.In(ks, C(ds, all))) -> O.In(C(ds, ks), C(ds, all)):
  least(ds, ks, C(ds, all), closed(ds, all), Pa.cover_sub(ks, C(ds, all), Sl.Defs.names(ds), h))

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

def inner_kept(+ds: Defs(), +ks: Names(), +all: Names(), +h: O.In(ks, C(ds, all))) -> O.In(Sl.Defs.names(D.Defs.keep(ds, C(ds, ks))), C(ds, all)):
  Re.in_two(Sl.Defs.names(D.Defs.keep(ds, C(ds, ks))), C(ds, ks), C(ds, all), keep_names(ds, C(ds, ks)), inner(ds, ks, all, h))
