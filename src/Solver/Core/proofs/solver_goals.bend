import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ../turns.bend as T
import ./run_clear.bend as Cr
import ./edit_left.bend as Ef
import ./solver_fill.bend as Fi
import ./solver_jobs.bend as Jb
import ./solver_named.bend as Bo
import ./solver_plain.bend as Pl
import ./solver_shelf.bend as Sf
import ../../../Shared/proofs/split.bend as By
import ./refs.bend as Re
import ./terms.bend as Te

# The goals and the bodies of a try
# =================================
#
# A proposal may be anything. The goals that are taken have new names, no two the same, and each stands before a def of
# the book. The bodies that are taken are for holes.

def Defs() -> Data:
  List<&2, Bk.Def>

def Marks() -> Data:
  Nm.Trie<Bool>

# Fewer names are taken
# ---------------------

def puts(as: Fi.Names(), +s: Marks()) -> Marks():
  match as:
    case Nil{}:
      s
    case Con{+a, rest}:
      Y.Marks.put(a, puts(rest, s))

def Off(s: Marks(), +k: Fi.Name()) -> Data:
  K.No(Y.Marks.has(k, s))

def off_less(as: Fi.Names(), +k: Fi.Name(), +s: Marks(), +j: Fi.Name(), h: Off(puts(as, Y.Marks.put(k, s)), j)) -> Off(puts(as, s), j):
  match as:
    case Nil{}:
      By.bool(Sd.Name.is_eq(k, j), b2 => @h3: K.No(Bool.or(b2, Y.Marks.has(j, s))) -> K.No(Y.Marks.has(j, s)), h3 => K.ft(K.No(Y.Marks.has(j, s)), h3), h3 => h3)((%Ef.put_is(k, s, j) : K.No(_); h))
    case Con{+a, +rest}:
      %Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(a, puts(rest, s))), Bool.or(Sd.Name.is_eq(a, j), Y.Marks.has(j, puts(rest, s))), Ef.put_is(a, puts(rest, s), j)) : K.No(_)
      By.bool(Sd.Name.is_eq(a, j), b => @h2: K.No(Bool.or(b, Y.Marks.has(j, puts(rest, Y.Marks.put(k, s))))) -> K.No(Bool.or(b, Y.Marks.has(j, puts(rest, s)))), h2 => K.ft(K.No(True{}), h2), h2 => off_less(rest, k, s, j, h2))((%Ef.put_is(a, puts(rest, Y.Marks.put(k, s)), j) : K.No(_); h))

def fit_less(ds: Defs(), +as: Fi.Names(), +k: Fi.Name(), +s: Marks(), +h: K.Yes(T.Goals.fit(ds, puts(as, Y.Marks.put(k, s))))) -> K.Yes(T.Goals.fit(ds, puts(as, s))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      +t1 = puts(as, Y.Marks.put(k, s))
      +a = Bool.not(Y.Marks.has(j, t1))
      +b = T.Goals.fit(rest, Y.Marks.put(j, t1))
      K.and.i(Bool.not(Y.Marks.has(j, puts(as, s))), T.Goals.fit(rest, Y.Marks.put(j, puts(as, s))), K.not.f(Y.Marks.has(j, puts(as, s)), off_less(as, k, s, j, By.bool(Y.Marks.has(j, t1), b2 => @h2: K.Yes(Bool.not(b2)) -> K.No(b2), h2 => K.ff(K.No(True{}), h2), h2 => {==})(K.and.l(a, b, h)))),
        fit_less(rest, Con{j, as}, k, s, K.and.r(a, b, h)))

def placed_fit(gs: Defs(), +us: List<&2, T.Use>, +s: Marks(), +h: K.Yes(T.Goals.fit(gs, s))) -> K.Yes(T.Goals.fit(Sp.News.defs(T.Placed.new(T.Goals.place(gs, us))), s)):
  match gs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +t, _, _}, +rest}:
      +t1 = Y.Marks.put(k, s)
      +a = Bool.not(Y.Marks.has(k, s))
      +b = T.Goals.fit(rest, t1)
      {\{None: \{T.Placed: new => _ => g2 => fit_less(Sp.News.defs(new), Nil{}, k, s, g2); \{}}; \{Some: _ => \{T.Placed: new => _ => g2 => K.and.i(Bool.not(Y.Marks.has(k, s)), T.Goals.fit(Sp.News.defs(new), t1), K.and.l(a, b, h), g2); \{}}; \{}}} : @at2: Maybe<&2, Fi.Name()> -> @x2: T.Placed -> @+g2: K.Yes(T.Goals.fit(Sp.News.defs(T.Placed.new(x2)), t1)) -> K.Yes(T.Goals.fit(Sp.News.defs(T.Placed.new(T.Placed.put(at2, k, t, x2))), s))}(T.Uses.first(T.Placed.uses(T.Goals.place(rest, us)), k), T.Goals.place(rest, us), placed_fit(rest, us, t1, K.and.r(a, b, h)))

def fit_apart(new: Fi.News(), +own: Fi.Names(), +s: Marks(), +e: {s == V.Names.of(own) : Marks()}, +h: K.Yes(T.Goals.fit(Sp.News.defs(new), s))) -> Pl.Apart(Sh.News.names(new), own):
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{Bk.Def{+k, _, _, _}, _}, +rest}:
      +a = Bool.not(Y.Marks.has(k, s))
      +b = T.Goals.fit(Sp.News.defs(rest), Y.Marks.put(k, s))
      K.and.i(Te.not.of2(own, k), Sl.Names.apart(Sh.News.names(rest), own), (%Bo.named(own, k) : K.Yes(Bool.not(_)); %e : K.Yes(Bool.not(Y.Marks.has(k, _))); K.and.l(a, b, h)),
        fit_apart(rest, own, s, e, fit_less(Sp.News.defs(rest), Nil{}, k, s, K.and.r(a, b, h))))

def Uses.names(us: List<&2, T.Use>) -> Fi.Names():
  match us:
    case Nil{}:
      us
    case Con{T.Use{k, _}, rest}:
      Con{k, Uses.names(rest)}

def uses_put(us: List<&2, T.Use>, +k: Fi.Name(), +ks: Fi.Names()) -> {Uses.names(T.Uses.put(us, k, ks)) == Uses.names(us) : Fi.Names()}:
  match us:
    case Nil{}:
      {==}
    case Con{T.Use{+j, +js}, +rest}:
      -t1 = T.Uses.put(rest, k, ks)
      By.bool(Sd.Name.is_eq(j, k), b => {Uses.names(Con{T.Use.put(b, T.Use{j, js}, ks), t1}) == Con{j, Uses.names(rest)} : Fi.Names()}, (%uses_put(rest, k, ks) : {Con{j, Uses.names(t1)} == Con{j, _} : Fi.Names()}; {==}), (%uses_put(rest, k, ks) : {Con{j, Uses.names(t1)} == Con{j, _} : Fi.Names()}; {==}))

def uses_of(ds: Defs(), +cs: Fi.Choices()) -> {Uses.names(T.Uses.of(ds, cs)) == Sl.Defs.names(ds) : Fi.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      %uses_of(rest, cs) : {Con{k, Uses.names(T.Uses.of(rest, cs))} == Con{k, _} : Fi.Names()}
      {==}

# the place is one of the names
def At(m: Maybe<&2, Fi.Name()>, +own: Fi.Names()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{k}:
      Pl.Has(own, k)

def first_at(us: List<&2, T.Use>, +k: Fi.Name(), +own: Fi.Names(), +h: Pl.In(Uses.names(us), own)) -> At(T.Uses.first(us, k), own):
  match us:
    case Nil{}:
      Unit{}
    case Con{T.Use{+j, +ks}, +rest}:
      By.bool(Th.Names.has(ks, k), b => At(T.Use.if(b, j, T.Uses.first(rest, k)), own), K.and.l(Th.Names.has(own, j), Th.Names.within(Uses.names(rest), own), h), first_at(rest, k, own, K.and.r(Th.Names.has(own, j), Th.Names.within(Uses.names(rest), own), h)))

def Places(x: T.Placed, +own: Fi.Names()) -> Data:
  Sp.And<Pl.In(Sh.News.places(T.Placed.new(x)), own), Pl.In(Uses.names(T.Placed.uses(x)), own)>

def placed_in(gs: Defs(), +us: List<&2, T.Use>, +own: Fi.Names(), +h: Pl.In(Uses.names(us), own)) -> Places(T.Goals.place(gs, us), own):
  match gs:
    case Nil{}:
      Sp.And{{==}, h}
    case Con{Bk.Def{+k, +t, _, _}, +rest}:
      +t1 = T.Goals.place(rest, us)
      {\{None: x2 => _ => h2 => h2; \{Some: +j => \{T.Placed: new => +us2 => ha2 => \{Sp.And: a => b => Sp.And{K.and.i(Th.Names.has(own, j), Th.Names.within(Sh.News.places(new), own), ha2, a), (%Equal.sym(Fi.Names(), Uses.names(T.Uses.put(us2, j, Y.Term.refs(t))), Uses.names(us2), uses_put(us2, j, Y.Term.refs(t))) : Pl.In(_, own); b)}; \{}}; \{}}; \{}}} : @at2: Maybe<&2, Fi.Name()> -> @x3: T.Placed -> @ha3: At(at2, own) -> @h3: Places(x3, own) -> Places(T.Placed.put(at2, k, t, x3), own)}(T.Uses.first(T.Placed.uses(t1), k), t1, first_at(T.Placed.uses(t1), k, own, {\{Sp.And: _ => b2 => b2; \{}} : @h4: Places(t1, own) -> Pl.In(Uses.names(T.Placed.uses(t1)), own)}(placed_in(rest, us, own, h))), placed_in(rest, us, own, h))

# the goals that a try takes
type Taken<-own: Fi.Names(), -s: Marks(), -new: Fi.News()> is Data:
  Taken{fit: K.Yes(T.Goals.fit(Sp.News.defs(new), s)), places: Pl.In(Sh.News.places(new), own)}

def goals_new(+gs: Defs(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +cs: Fi.Choices(), +own: Fi.Names(), +s: Marks(), +eo: {Sl.Defs.names(ds) == own : Fi.Names()}) -> Taken<own, s, T.Goals.new(gs, x, cs, s)>:
  match gs:
    case Nil{}:
      Taken{{==}, {==}}
    case Con{+g, +rest}:
      By.bool.of(T.Goals.fit(gs, s), ok => Taken<own, s, T.Goals.new.if(ok, gs, x, cs)>, +e => (+ks = Sh.Choices.names(cs); +t1 = Sh.Shelf.take(x, ks, V.Marks.of(ks)); +us = T.Uses.of(t1, cs); Taken{placed_fit(gs, us, s, e), {\{Sp.And: a => _ => a; \{}} : @h2: Places(T.Goals.place(gs, us), own) -> Pl.In(Sh.News.places(T.Placed.new(T.Goals.place(gs, us))), own)}(placed_in(gs, us, own, (%Equal.sym(Fi.Names(), Uses.names(us), Sl.Defs.names(t1), uses_of(t1, cs)) : Pl.In(_, own) %Equal.sym(Defs(), t1, D.Defs.keep(ds, ks), Sf.take(x, ds, sf, ks)) : Pl.In(Sl.Defs.names(_), own) %eo : Pl.In(Te.names.keep(ds, ks), _) Cr.names_in(ds, ks))))}), e => Taken{{==}, {==}})

def drop_in(ks: Fi.Names(), +k: Fi.Name()) -> Pl.In(Sl.Names.drop(ks, k), ks):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +t1 = Pb.within_more(Sl.Names.drop(rest, k), rest, j, drop_in(rest, k))
      By.bool(Sd.Name.is_eq(j, k), b => Pl.In(Sl.Names.drop.if(b, j, Sl.Names.drop(rest, k)), Con{j, rest}), t1, K.and.i(Th.Names.has(Con{j, rest}, j), Th.Names.within(Sl.Names.drop(rest, k), Con{j, rest}), Jb.has_first(j, rest), t1))

def fresh_in(cs: Fi.Choices(), +open: Fi.Names()) -> Pl.In(Sh.Choices.names(T.Choices.fresh(cs, open)), open):
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+k, +v}, +rest}:
      +t1 = T.Choices.fresh(rest, Sl.Names.drop(open, k))
      By.bool.of(Th.Names.has(open, k), b => Pl.In(Sh.Choices.names(T.Choices.fresh.if(b, k, v, t1, T.Choices.fresh(rest, open))), open), e => K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(t1), open), e, Pl.in_two(Sh.Choices.names(t1), Sl.Names.drop(open, k), open, fresh_in(rest, Sl.Names.drop(open, k)), drop_in(open, k))), e => fresh_in(rest, open))

def left_in(cs: Fi.Choices(), +ks: Fi.Names(), +open: Fi.Names(), +h: Pl.In(Sh.Choices.names(cs), open)) -> Pl.In(Sh.Choices.names(T.Choices.left(cs, ks)), open):
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+k, +v}, +rest}:
      -t2 = Th.Names.within(Sh.Choices.names(rest), open)
      +t1 = left_in(rest, ks, open, K.and.r(Th.Names.has(open, k), t2, h))
      By.bool(Th.Names.has(ks, k), b => Pl.In(Sh.Choices.names(T.Choices.left.if(b, Sl.Choice{k, v}, T.Choices.left(rest, ks))), open), t1, K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(T.Choices.left(rest, ks)), open), K.and.l(Th.Names.has(open, k), t2, h), t1))

def app_in(a: Fi.Choices(), +b: Fi.Choices(), +open: Fi.Names(), +ha: Pl.In(Sh.Choices.names(a), open), hb: Pl.In(Sh.Choices.names(b), open)) -> Pl.In(Sh.Choices.names(List.append(&2, Sl.Choice, a, b)), open):
  match a:
    case Nil{}:
      hb
    case Con{Sl.Choice{+k, _}, +rest}:
      -t1 = Th.Names.within(Sh.Choices.names(rest), open)
      K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(List.append(&2, Sl.Choice, rest, b)), open), K.and.l(Th.Names.has(open, k), t1, ha),
        app_in(rest, b, open, K.and.r(Th.Names.has(open, k), t1, ha), hb))

def All(+cs: Fi.Choices(), +filled: Fi.Choices(), +open: Fi.Names()) -> Fi.Choices():
  +new = T.Choices.fresh(cs, open)
  List.append(&2, Sl.Choice, new, T.Choices.left(filled, Sh.Choices.names(new)))
