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
import ./edit_refs.bend as R
import ./edit_left.bend as Ef
import ./solver_check.bend as Ck
import ./solver_failed.bend as Fd
import ./solver_fill.bend as Fi
import ./solver_jobs.bend as Jb
import ./solver_named.bend as Bo
import ./solver_plain.bend as Pl
import ./solver_shelf.bend as Sf
import ./solver_trial.bend as Tr
import ./part_known.bend as Pk
import ../../../Shared/proofs/split.bend as By

# The goals and the bodies of a try
# =================================
#
# A proposal may be anything. The goals that are taken have new names, no two the same, and each stands before a def of
# the book. The bodies that are taken are for holes.

def Defs() -> Data:
  List<&2, Bk.Def>

def Marks() -> Data:
  Nm.Trie<Bool>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# Fewer names are taken
# ---------------------

def puts(as: Fi.Names(), +s: Marks()) -> Marks():
  match as:
    case Nil{}:
      s
    case Con{+a, rest}:
      Y.Marks.put(a, puts(rest, s))

def Off(s: Marks(), +k: Fi.Name()) -> Data:
  {Y.Marks.has(k, s) == False{} : Bool}

def off_less(as: Fi.Names(), +k: Fi.Name(), +s: Marks(), +j: Fi.Name(), h: Off(puts(as, Y.Marks.put(k, s)), j)) -> Off(puts(as, s), j):
  match as:
    case Nil{}:
      By.bool(Sd.Name.is_eq(k, j), b2 => @h3: {Bool.or(b2, Y.Marks.has(j, s)) == False{} : Bool} -> {Y.Marks.has(j, s) == False{} : Bool}, h3 => K.ft({Y.Marks.has(j, s) == False{} : Bool}, h3), h3 => h3)((%Ef.put_is(k, s, j) : {_ == False{} : Bool}; h))
    case Con{+a, +rest}:
      %Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(a, puts(rest, s))), Bool.or(Sd.Name.is_eq(a, j), Y.Marks.has(j, puts(rest, s))), Ef.put_is(a, puts(rest, s), j)) : {_ == False{} : Bool}
      By.bool(Sd.Name.is_eq(a, j), b => @h2: {Bool.or(b, Y.Marks.has(j, puts(rest, Y.Marks.put(k, s)))) == False{} : Bool} -> {Bool.or(b, Y.Marks.has(j, puts(rest, s))) == False{} : Bool}, h2 => K.ft({True{} == False{} : Bool}, h2), h2 => off_less(rest, k, s, j, h2))((%Ef.put_is(a, puts(rest, Y.Marks.put(k, s)), j) : {_ == False{} : Bool}; h))

def fit_less(ds: Defs(), +as: Fi.Names(), +k: Fi.Name(), +s: Marks(), +h: Is(T.Goals.fit(ds, puts(as, Y.Marks.put(k, s))))) -> Is(T.Goals.fit(ds, puts(as, s))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      +a = Bool.not(Y.Marks.has(j, puts(as, Y.Marks.put(k, s))))
      +b = T.Goals.fit(rest, Y.Marks.put(j, puts(as, Y.Marks.put(k, s))))
      K.and.i(Bool.not(Y.Marks.has(j, puts(as, s))), T.Goals.fit(rest, Y.Marks.put(j, puts(as, s))), Pl.not_true(Y.Marks.has(j, puts(as, s)), off_less(as, k, s, j, By.bool(Y.Marks.has(j, puts(as, Y.Marks.put(k, s))), b2 => @h2: Is(Bool.not(b2)) -> {b2 == False{} : Bool}, h2 => K.ff({True{} == False{} : Bool}, h2), h2 => {==})(K.and.l(a, b, h)))),
        fit_less(rest, Con{j, as}, k, s, K.and.r(a, b, h)))

def placed_fit(gs: Defs(), +us: List<&2, T.Use>, +s: Marks(), +h: Is(T.Goals.fit(gs, s))) -> Is(T.Goals.fit(Sp.News.defs(T.Placed.new(T.Goals.place(gs, us))), s)):
  match gs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +t, _, _}, +rest}:
      +a = Bool.not(Y.Marks.has(k, s))
      +b = T.Goals.fit(rest, Y.Marks.put(k, s))
      {\{None: \{T.Placed: +new => _ => +g2 => fit_less(Sp.News.defs(new), Nil{}, k, s, g2); \{}}; \{Some: _ => \{T.Placed: +new => _ => +g2 => K.and.i(Bool.not(Y.Marks.has(k, s)), T.Goals.fit(Sp.News.defs(new), Y.Marks.put(k, s)), K.and.l(a, b, h), g2); \{}}; \{}}} : @at2: Maybe<&2, Fi.Name()> -> @x2: T.Placed -> @+g2: Is(T.Goals.fit(Sp.News.defs(T.Placed.new(x2)), Y.Marks.put(k, s))) -> Is(T.Goals.fit(Sp.News.defs(T.Placed.new(T.Placed.put(at2, k, t, x2))), s))}(T.Uses.first(T.Placed.uses(T.Goals.place(rest, us)), k), T.Goals.place(rest, us), placed_fit(rest, us, Y.Marks.put(k, s), K.and.r(a, b, h)))

def fit_apart(new: Fi.News(), +own: Fi.Names(), +s: Marks(), +e: {s == V.Names.of(own) : Marks()}, +h: Is(T.Goals.fit(Sp.News.defs(new), s))) -> Pl.Apart(Sh.News.names(new), own):
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{Bk.Def{+k, _, _, _}, _}, +rest}:
      +a = Bool.not(Y.Marks.has(k, s))
      +b = T.Goals.fit(Sp.News.defs(rest), Y.Marks.put(k, s))
      K.and.i(Bool.not(Th.Names.has(own, k)), Sl.Names.apart(Sh.News.names(rest), own), (%Bo.named(own, k) : Is(Bool.not(_)); %e : Is(Bool.not(Y.Marks.has(k, _))); K.and.l(a, b, h)),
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
      By.bool(Sd.Name.is_eq(j, k), b => {Uses.names(Con{T.Use.put(b, T.Use{j, js}, ks), T.Uses.put(rest, k, ks)}) == Con{j, Uses.names(rest)} : Fi.Names()}, Equal.cong(Fi.Names(), Fi.Names(), x => Con{j, x}, Uses.names(T.Uses.put(rest, k, ks)), Uses.names(rest), uses_put(rest, k, ks)), Equal.cong(Fi.Names(), Fi.Names(), x => Con{j, x}, Uses.names(T.Uses.put(rest, k, ks)), Uses.names(rest), uses_put(rest, k, ks)))

def uses_of(ds: Defs(), +cs: Fi.Choices()) -> {Uses.names(T.Uses.of(ds, cs)) == Sl.Defs.names(ds) : Fi.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Equal.cong(Fi.Names(), Fi.Names(), x => Con{k, x}, Uses.names(T.Uses.of(rest, cs)), Sl.Defs.names(rest), uses_of(rest, cs))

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
      {\{None: x2 => _ => h2 => h2; \{Some: +j => \{T.Placed: +new => +us2 => ha2 => \{Sp.And: a => b => Sp.And{K.and.i(Th.Names.has(own, j), Th.Names.within(Sh.News.places(new), own), ha2, a), (%Equal.sym(Fi.Names(), Uses.names(T.Uses.put(us2, j, Y.Term.refs(t))), Uses.names(us2), uses_put(us2, j, Y.Term.refs(t))) : Pl.In(_, own); b)}; \{}}; \{}}; \{}}} : @at2: Maybe<&2, Fi.Name()> -> @x3: T.Placed -> @ha3: At(at2, own) -> @h3: Places(x3, own) -> Places(T.Placed.put(at2, k, t, x3), own)}(T.Uses.first(T.Placed.uses(T.Goals.place(rest, us)), k), T.Goals.place(rest, us), first_at(T.Placed.uses(T.Goals.place(rest, us)), k, own, {\{Sp.And: _ => b2 => b2; \{}} : @h4: Places(T.Goals.place(rest, us), own) -> Pl.In(Uses.names(T.Placed.uses(T.Goals.place(rest, us))), own)}(placed_in(rest, us, own, h))), placed_in(rest, us, own, h))

# the goals that a try takes
type Taken<-own: Fi.Names(), -s: Marks(), -new: Fi.News()> is Data:
  Taken{fit: Is(T.Goals.fit(Sp.News.defs(new), s)), places: Pl.In(Sh.News.places(new), own)}

def goals_new(+gs: Defs(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +cs: Fi.Choices(), +own: Fi.Names(), +s: Marks(), +eo: {Sl.Defs.names(ds) == own : Fi.Names()}) -> Taken<own, s, T.Goals.new(gs, x, cs, s)>:
  match gs:
    case Nil{}:
      Taken{{==}, {==}}
    case Con{+g, +rest}:
      By.bool.of(T.Goals.fit(gs, s), ok => Taken<own, s, T.Goals.new.if(ok, gs, x, cs)>, +e => (+ks = Sh.Choices.names(cs); +us = T.Uses.of(Sh.Shelf.take(x, ks, V.Marks.of(ks)), cs); Taken{placed_fit(gs, us, s, e), {\{Sp.And: a => _ => a; \{}} : @h2: Places(T.Goals.place(gs, us), own) -> Pl.In(Sh.News.places(T.Placed.new(T.Goals.place(gs, us))), own)}(placed_in(gs, us, own, (%Equal.sym(Fi.Names(), Uses.names(us), Sl.Defs.names(Sh.Shelf.take(x, ks, V.Marks.of(ks))), uses_of(Sh.Shelf.take(x, ks, V.Marks.of(ks)), cs)) : Pl.In(_, own) %Equal.sym(Defs(), Sh.Shelf.take(x, ks, V.Marks.of(ks)), D.Defs.keep(ds, ks), Sf.take(x, ds, sf, ks)) : Pl.In(Sl.Defs.names(_), own) %eo : Pl.In(Sl.Defs.names(D.Defs.keep(ds, ks)), _) Cr.names_in(ds, ks))))}), +e => Taken{{==}, {==}})

def drop_in(ks: Fi.Names(), +k: Fi.Name()) -> Pl.In(Sl.Names.drop(ks, k), ks):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool(Sd.Name.is_eq(j, k), b => Pl.In(Sl.Names.drop.if(b, j, Sl.Names.drop(rest, k)), Con{j, rest}), Pb.within_more(Sl.Names.drop(rest, k), rest, j, drop_in(rest, k)), K.and.i(Th.Names.has(Con{j, rest}, j), Th.Names.within(Sl.Names.drop(rest, k), Con{j, rest}), Jb.has_first(j, rest), Pb.within_more(Sl.Names.drop(rest, k), rest, j, drop_in(rest, k))))

def fresh_in(cs: Fi.Choices(), +open: Fi.Names()) -> Pl.In(Sh.Choices.names(T.Choices.fresh(cs, open)), open):
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+k, +v}, +rest}:
      By.bool.of(Th.Names.has(open, k), b => Pl.In(Sh.Choices.names(T.Choices.fresh.if(b, k, v, T.Choices.fresh(rest, Sl.Names.drop(open, k)), T.Choices.fresh(rest, open))), open), e => K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(T.Choices.fresh(rest, Sl.Names.drop(open, k))), open), e, Pl.in_two(Sh.Choices.names(T.Choices.fresh(rest, Sl.Names.drop(open, k))), Sl.Names.drop(open, k), open, fresh_in(rest, Sl.Names.drop(open, k)), drop_in(open, k))), e => fresh_in(rest, open))

def left_in(cs: Fi.Choices(), +ks: Fi.Names(), +open: Fi.Names(), +h: Pl.In(Sh.Choices.names(cs), open)) -> Pl.In(Sh.Choices.names(T.Choices.left(cs, ks)), open):
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+k, +v}, +rest}:
      By.bool(Th.Names.has(ks, k), b => Pl.In(Sh.Choices.names(T.Choices.left.if(b, Sl.Choice{k, v}, T.Choices.left(rest, ks))), open), left_in(rest, ks, open, K.and.r(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), h)), K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(T.Choices.left(rest, ks)), open), K.and.l(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), h), left_in(rest, ks, open, K.and.r(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), h))))

def app_in(a: Fi.Choices(), +b: Fi.Choices(), +open: Fi.Names(), +ha: Pl.In(Sh.Choices.names(a), open), hb: Pl.In(Sh.Choices.names(b), open)) -> Pl.In(Sh.Choices.names(List.append(&2, Sl.Choice, a, b)), open):
  match a:
    case Nil{}:
      hb
    case Con{Sl.Choice{+k, _}, +rest}:
      K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(List.append(&2, Sl.Choice, rest, b)), open), K.and.l(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), ha),
        app_in(rest, b, open, K.and.r(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), ha), hb))

def All(+cs: Fi.Choices(), +filled: Fi.Choices(), +open: Fi.Names()) -> Fi.Choices():
  +new = T.Choices.fresh(cs, open)
  List.append(&2, Sl.Choice, new, T.Choices.left(filled, Sh.Choices.names(new)))

def all_in(+cs: Fi.Choices(), +filled: Fi.Choices(), +open: Fi.Names(), +h: Pl.In(Sh.Choices.names(filled), open)) -> Pl.In(Sh.Choices.names(All(cs, filled, open)), open):
  +new = T.Choices.fresh(cs, open)
  app_in(new, T.Choices.left(filled, Sh.Choices.names(new)), open, fresh_in(cs, open), left_in(filled, Sh.Choices.names(new), open, h))
