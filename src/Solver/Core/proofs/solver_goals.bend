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
    case Nil{}: s
    case Con{+a, rest}: Y.Marks.put(a, puts(rest, s))

def Off(s: Marks(), +k: Fi.Name()) -> Data:
  {Y.Marks.has(k, s) == False{} : Bool}

def off_of(b: Bool, c: Bool, -d: Bool, h: {Bool.or(b, c) == False{} : Bool}, go: {c == False{} : Bool} -> {d == False{} : Bool}) -> {Bool.or(b, d) == False{} : Bool}:
  match b:
    case True{}: K.ft({True{} == False{} : Bool}, h)
    case False{}: go(h)

def off_right(b: Bool, -c: Bool, h: {Bool.or(b, c) == False{} : Bool}) -> {c == False{} : Bool}:
  match b:
    case True{}: K.ft({c == False{} : Bool}, h)
    case False{}: h

def off_less(as: Fi.Names(), +k: Fi.Name(), +s: Marks(), +j: Fi.Name(), h: Off(puts(as, Y.Marks.put(k, s)), j)) -> Off(puts(as, s), j):
  match as:
    case Nil{}: off_right(Sd.Name.is_eq(k, j), Y.Marks.has(j, s), (%Ef.put_is(k, s, j) : {_ == False{} : Bool}; h))
    case Con{+a, +rest}: %Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(a, puts(rest, s))), Bool.or(Sd.Name.is_eq(a, j), Y.Marks.has(j, puts(rest, s))), Ef.put_is(a, puts(rest, s), j)) : {_ == False{} : Bool}; off_of(Sd.Name.is_eq(a, j), Y.Marks.has(j, puts(rest, Y.Marks.put(k, s))), Y.Marks.has(j, puts(rest, s)), (%Ef.put_is(a, puts(rest, Y.Marks.put(k, s)), j) : {_ == False{} : Bool}; h), x => off_less(rest, k, s, j, x))

def not_off(b: Bool, h: Is(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}: K.ff({True{} == False{} : Bool}, h)
    case False{}: {==}

def fit_go_eq(rest: Defs(), seen: Bool, +s: Marks()) -> {T.Goals.fit.go(rest, seen, s) == Bool.and(Bool.not(seen), T.Goals.fit(rest, s)) : Bool}:
  match rest seen:
    case Nil{} True{}: {==}
    case Con{Bk.Def{_, _, _, _}, _} True{}: {==}
    case Nil{} False{}: {==}
    case Con{Bk.Def{_, _, _, _}, _} False{}: {==}

def fit_less(ds: Defs(), +as: Fi.Names(), +k: Fi.Name(), +s: Marks(), +h: Is(T.Goals.fit(ds, puts(as, Y.Marks.put(k, s))))) -> Is(T.Goals.fit(ds, puts(as, s))):
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      +s1 = puts(as, Y.Marks.put(k, s))
      +s0 = puts(as, s)
      +h0 = {(%fit_go_eq(rest, Y.Marks.has(j, s1), Y.Marks.put(j, s1)) : Is(_); h) : Is(Bool.and(Bool.not(Y.Marks.has(j, s1)), T.Goals.fit(rest, Y.Marks.put(j, s1))))}
      +a = Bool.not(Y.Marks.has(j, s1))
      +b = T.Goals.fit(rest, Y.Marks.put(j, s1))
      %Equal.sym(Bool, T.Goals.fit.go(rest, Y.Marks.has(j, s0), Y.Marks.put(j, s0)), Bool.and(Bool.not(Y.Marks.has(j, s0)), T.Goals.fit(rest, Y.Marks.put(j, s0))), fit_go_eq(rest, Y.Marks.has(j, s0), Y.Marks.put(j, s0))) : Is(_)
      K.and.i(Bool.not(Y.Marks.has(j, s0)), T.Goals.fit(rest, Y.Marks.put(j, s0)), Pl.not_true(Y.Marks.has(j, s0), off_less(as, k, s, j, not_off(Y.Marks.has(j, s1), K.and.l(a, b, h0)))), fit_less(rest, Con{j, as}, k, s, K.and.r(a, b, h0)))

# The goals that stand before a def
# ---------------------------------

def place_fit(at: Maybe<&2, Fi.Name()>, x: T.Placed, +k: Fi.Name(), +t: Bk.Term, +s: Marks(), +h: Is(Bool.not(Y.Marks.has(k, s))), +g: Is(T.Goals.fit(Sp.News.defs(T.Placed.new(x)), Y.Marks.put(k, s)))) -> Is(T.Goals.fit(Sp.News.defs(T.Placed.new(T.Placed.put(at, k, t, x))), s)):
  match at x:
    case None{} T.Placed{+new, _}: fit_less(Sp.News.defs(new), Nil{}, k, s, g)
    case Some{_} T.Placed{+new, _}: %Equal.sym(Bool, T.Goals.fit.go(Sp.News.defs(new), Y.Marks.has(k, s), Y.Marks.put(k, s)), Bool.and(Bool.not(Y.Marks.has(k, s)), T.Goals.fit(Sp.News.defs(new), Y.Marks.put(k, s))), fit_go_eq(Sp.News.defs(new), Y.Marks.has(k, s), Y.Marks.put(k, s))) : Is(_); K.and.i(Bool.not(Y.Marks.has(k, s)), T.Goals.fit(Sp.News.defs(new), Y.Marks.put(k, s)), h, g)

def placed_fit(gs: Defs(), +us: List<&2, T.Use>, +s: Marks(), +h: Is(T.Goals.fit(gs, s))) -> Is(T.Goals.fit(Sp.News.defs(T.Placed.new(T.Goals.place(gs, us))), s)):
  match gs:
    case Nil{}: {==}
    case Con{Bk.Def{+k, +t, _, _}, +rest}:
      +h0 = {(%fit_go_eq(rest, Y.Marks.has(k, s), Y.Marks.put(k, s)) : Is(_); h) : Is(Bool.and(Bool.not(Y.Marks.has(k, s)), T.Goals.fit(rest, Y.Marks.put(k, s))))}
      +a = Bool.not(Y.Marks.has(k, s))
      +b = T.Goals.fit(rest, Y.Marks.put(k, s))
      place_fit(T.Uses.first(T.Placed.uses(T.Goals.place(rest, us)), k), T.Goals.place(rest, us), k, t, s, K.and.l(a, b, h0), placed_fit(rest, us, Y.Marks.put(k, s), K.and.r(a, b, h0)))

def fit_apart(new: Fi.News(), +own: Fi.Names(), +s: Marks(), +e: {s == V.Names.of(own) : Marks()}, +h: Is(T.Goals.fit(Sp.News.defs(new), s))) -> Pl.Apart(Sh.News.names(new), own):
  match new:
    case Nil{}: {==}
    case Con{Sh.New{Bk.Def{+k, _, _, _}, _}, +rest}:
      +h0 = {(%fit_go_eq(Sp.News.defs(rest), Y.Marks.has(k, s), Y.Marks.put(k, s)) : Is(_); h) : Is(Bool.and(Bool.not(Y.Marks.has(k, s)), T.Goals.fit(Sp.News.defs(rest), Y.Marks.put(k, s))))}
      +a = Bool.not(Y.Marks.has(k, s))
      +b = T.Goals.fit(Sp.News.defs(rest), Y.Marks.put(k, s))
      K.and.i(Bool.not(Th.Names.has(own, k)), Sl.Names.apart(Sh.News.names(rest), own), (%Bo.named(own, k) : Is(Bool.not(_)); %e : Is(Bool.not(Y.Marks.has(k, _))); K.and.l(a, b, h0)), fit_apart(rest, own, s, e, fit_less(Sp.News.defs(rest), Nil{}, k, s, K.and.r(a, b, h0))))

def Uses.names(us: List<&2, T.Use>) -> Fi.Names():
  match us:
    case Nil{}: Nil{}
    case Con{T.Use{k, _}, rest}: Con{k, Uses.names(rest)}

def uses_put_if(b: Bool, +j: Fi.Name(), +js: Fi.Names(), +ks: Fi.Names(), -us: List<&2, T.Use>, -vs: List<&2, T.Use>, ih: {Uses.names(vs) == Uses.names(us) : Fi.Names()}) -> {Uses.names(Con{T.Use.put(b, T.Use{j, js}, ks), vs}) == Con{j, Uses.names(us)} : Fi.Names()}:
  match b:
    case True{}: Equal.cong(Fi.Names(), Fi.Names(), x => Con{j, x}, Uses.names(vs), Uses.names(us), ih)
    case False{}: Equal.cong(Fi.Names(), Fi.Names(), x => Con{j, x}, Uses.names(vs), Uses.names(us), ih)

def uses_put(us: List<&2, T.Use>, +k: Fi.Name(), +ks: Fi.Names()) -> {Uses.names(T.Uses.put(us, k, ks)) == Uses.names(us) : Fi.Names()}:
  match us:
    case Nil{}: {==}
    case Con{T.Use{+j, +js}, +rest}: uses_put_if(Sd.Name.is_eq(j, k), j, js, ks, rest, T.Uses.put(rest, k, ks), uses_put(rest, k, ks))

def uses_of(ds: Defs(), +cs: Fi.Choices()) -> {Uses.names(T.Uses.of(ds, cs)) == Sl.Defs.names(ds) : Fi.Names()}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}: Equal.cong(Fi.Names(), Fi.Names(), x => Con{k, x}, Uses.names(T.Uses.of(rest, cs)), Sl.Defs.names(rest), uses_of(rest, cs))

# the place is one of the names
def At(m: Maybe<&2, Fi.Name()>, +own: Fi.Names()) -> Data:
  match m:
    case None{}: Unit
    case Some{k}: Pl.Has(own, k)

def first_if(rest: List<&2, T.Use>, b: Bool, +j: Fi.Name(), +k: Fi.Name(), +own: Fi.Names(), hj: Pl.Has(own, j), h: At(T.Uses.first(rest, k), own)) -> At(T.Uses.first.go(rest, b, j, k), own):
  match rest b:
    case Nil{} True{}: hj
    case Con{T.Use{_, _}, _} True{}: hj
    case Nil{} False{}: h
    case Con{T.Use{_, _}, _} False{}: h

def first_at(us: List<&2, T.Use>, +k: Fi.Name(), +own: Fi.Names(), +h: Pl.In(Uses.names(us), own)) -> At(T.Uses.first(us, k), own):
  match us:
    case Nil{}: Unit{}
    case Con{T.Use{+j, +ks}, +rest}: first_if(rest, Th.Names.has(ks, k), j, k, own, K.and.l(Th.Names.has(own, j), Th.Names.within(Uses.names(rest), own), h), first_at(rest, k, own, K.and.r(Th.Names.has(own, j), Th.Names.within(Uses.names(rest), own), h)))

def Places(x: T.Placed, +own: Fi.Names()) -> Data:
  Sp.And<Pl.In(Sh.News.places(T.Placed.new(x)), own), Pl.In(Uses.names(T.Placed.uses(x)), own)>

def place_in(at: Maybe<&2, Fi.Name()>, x: T.Placed, +k: Fi.Name(), +t: Bk.Term, +own: Fi.Names(), ha: At(at, own), h: Places(x, own)) -> Places(T.Placed.put(at, k, t, x), own):
  match at x ha h:
    case None{} x _ h: h
    case Some{+j} T.Placed{+new, +us} ha Sp.And{a, b}: Sp.And{K.and.i(Th.Names.has(own, j), Th.Names.within(Sh.News.places(new), own), ha, a), (%Equal.sym(Fi.Names(), Uses.names(T.Uses.put(us, j, Y.Term.refs(t))), Uses.names(us), uses_put(us, j, Y.Term.refs(t))) : Pl.In(_, own); b)}

def uses_in(-own: Fi.Names(), +x: T.Placed, h: Places(x, own)) -> Pl.In(Uses.names(T.Placed.uses(x)), own):
  match h:
    case Sp.And{_, b}: b

def placed_next(+x: T.Placed, +k: Fi.Name(), +t: Bk.Term, +own: Fi.Names(), +h: Places(x, own)) -> Places(T.Placed.put(T.Uses.first(T.Placed.uses(x), k), k, t, x), own):
  place_in(T.Uses.first(T.Placed.uses(x), k), x, k, t, own, first_at(T.Placed.uses(x), k, own, uses_in(own, x, h)), h)

def placed_in(gs: Defs(), +us: List<&2, T.Use>, +own: Fi.Names(), +h: Pl.In(Uses.names(us), own)) -> Places(T.Goals.place(gs, us), own):
  match gs:
    case Nil{}: Sp.And{{==}, h}
    case Con{Bk.Def{+k, +t, _, _}, +rest}: placed_next(T.Goals.place(rest, us), k, t, own, placed_in(rest, us, own, h))

# the goals that a try takes
type Taken<-own: Fi.Names(), -s: Marks(), -new: Fi.News()> is Data:
  Taken{fit: Is(T.Goals.fit(Sp.News.defs(new), s)), places: Pl.In(Sh.News.places(new), own)}

def places_of(+x: T.Placed, -own: Fi.Names(), h: Places(x, own)) -> Pl.In(Sh.News.places(T.Placed.new(x)), own):
  match h:
    case Sp.And{a, _}: a

def new_if(ok: Bool, +gs: Defs(), +x: Sh.Shelf, +ds: Defs(), sf: Sp.Shelf.For<x, ds>, +cs: Fi.Choices(), +own: Fi.Names(), +s: Marks(), +eo: {Sl.Defs.names(ds) == own : Fi.Names()}, +e: {T.Goals.fit(gs, s) == ok : Bool}) -> Taken<own, s, T.Goals.new.if(ok, gs, x, cs)>:
  match ok:
    case False{}: Taken{{==}, {==}}
    case True{}:
      +ks = Sh.Choices.names(cs)
      +us = T.Uses.of(Sh.Shelf.take(x, ks, V.Marks.of(ks)), cs)
      Taken{placed_fit(gs, us, s, e), places_of(T.Goals.place(gs, us), own, placed_in(gs, us, own,
        (%Equal.sym(Fi.Names(), Uses.names(us), Sl.Defs.names(Sh.Shelf.take(x, ks, V.Marks.of(ks))), uses_of(Sh.Shelf.take(x, ks, V.Marks.of(ks)), cs)) : Pl.In(_, own) %Equal.sym(Defs(), Sh.Shelf.take(x, ks, V.Marks.of(ks)), D.Defs.keep(ds, ks), Sf.take(x, ds, sf, ks)) : Pl.In(Sl.Defs.names(_), own) %eo : Pl.In(Sl.Defs.names(D.Defs.keep(ds, ks)), _) Cr.names_in(ds, ks))))}

def goals_new(gs: Defs(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +cs: Fi.Choices(), +own: Fi.Names(), +s: Marks(), +eo: {Sl.Defs.names(ds) == own : Fi.Names()}) -> Taken<own, s, T.Goals.new(gs, x, cs, s)>:
  match gs:
    case Nil{}: Taken{{==}, {==}}
    case Con{+g, +rest}: new_if(T.Goals.fit(Con{g, rest}, s), Con{g, rest}, x, ds, sf, cs, own, s, eo, {==})

# The bodies
# ----------

# The bodies
# ----------

def drop_in_if(b: Bool, +j: Fi.Name(), +rest: Fi.Names(), +ks: Fi.Names(), h: Pl.In(rest, ks)) -> Pl.In(Sl.Names.drop.if(b, j, rest), Con{j, ks}):
  match b:
    case True{}: Pb.within_more(rest, ks, j, h)
    case False{}: K.and.i(Th.Names.has(Con{j, ks}, j), Th.Names.within(rest, Con{j, ks}), Jb.has_first(j, ks), Pb.within_more(rest, ks, j, h))

def drop_in(ks: Fi.Names(), +k: Fi.Name()) -> Pl.In(Sl.Names.drop(ks, k), ks):
  match ks:
    case Nil{}: {==}
    case Con{+j, +rest}: drop_in_if(Sd.Name.is_eq(j, k), j, Sl.Names.drop(rest, k), rest, drop_in(rest, k))

def fresh_if(b: Bool, +k: Fi.Name(), +v: Bk.Term, -rest: Unit -> Fi.Choices(), -none: Unit -> Fi.Choices(), +open: Fi.Names(), e: {Th.Names.has(open, k) == b : Bool}, h: Pl.In(Sh.Choices.names(rest(Unit{})), open), h2: Pl.In(Sh.Choices.names(none(Unit{})), open)) -> Pl.In(Sh.Choices.names(T.Choices.fresh.if(b, k, v, rest, none)), open):
  match b:
    case True{}: K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest(Unit{})), open), e, h)
    case False{}: h2

def fresh_in(cs: Fi.Choices(), +open: Fi.Names()) -> Pl.In(Sh.Choices.names(T.Choices.fresh(cs, open)), open):
  match cs:
    case Nil{}: {==}
    case Con{Sl.Choice{+k, +v}, +rest}: fresh_if(Th.Names.has(open, k), k, v, u => T.Choices.fresh(rest, Sl.Names.drop(open, k)), u => T.Choices.fresh(rest, open), open, {==}, Pl.in_two(Sh.Choices.names(T.Choices.fresh(rest, Sl.Names.drop(open, k))), Sl.Names.drop(open, k), open, fresh_in(rest, Sl.Names.drop(open, k)), drop_in(open, k)), fresh_in(rest, open))

def left_if(b: Bool, +k: Fi.Name(), +v: Bk.Term, +rest: Fi.Choices(), +open: Fi.Names(), hk: Pl.Has(open, k), h: Pl.In(Sh.Choices.names(rest), open)) -> Pl.In(Sh.Choices.names(T.Choices.left.if(b, Sl.Choice{k, v}, rest)), open):
  match b:
    case True{}: h
    case False{}: K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), hk, h)

def left_in(cs: Fi.Choices(), +ks: Fi.Names(), +open: Fi.Names(), +h: Pl.In(Sh.Choices.names(cs), open)) -> Pl.In(Sh.Choices.names(T.Choices.left(cs, ks)), open):
  match cs:
    case Nil{}: {==}
    case Con{Sl.Choice{+k, +v}, +rest}: left_if(Th.Names.has(ks, k), k, v, T.Choices.left(rest, ks), open, K.and.l(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), h), left_in(rest, ks, open, K.and.r(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), h)))

def app_in(a: Fi.Choices(), +b: Fi.Choices(), +open: Fi.Names(), +ha: Pl.In(Sh.Choices.names(a), open), hb: Pl.In(Sh.Choices.names(b), open)) -> Pl.In(Sh.Choices.names(List.append(&2, Sl.Choice, a, b)), open):
  match a:
    case Nil{}: hb
    case Con{Sl.Choice{+k, _}, +rest}: K.and.i(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(List.append(&2, Sl.Choice, rest, b)), open), K.and.l(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), ha), app_in(rest, b, open, K.and.r(Th.Names.has(open, k), Th.Names.within(Sh.Choices.names(rest), open), ha), hb))

def All(+cs: Fi.Choices(), +filled: Fi.Choices(), +open: Fi.Names()) -> Fi.Choices():
  +new = T.Choices.fresh(cs, open)
  List.append(&2, Sl.Choice, new, T.Choices.left(filled, Sh.Choices.names(new)))

def all_in(+cs: Fi.Choices(), +filled: Fi.Choices(), +open: Fi.Names(), +h: Pl.In(Sh.Choices.names(filled), open)) -> Pl.In(Sh.Choices.names(All(cs, filled, open)), open):
  +new = T.Choices.fresh(cs, open)
  app_in(new, T.Choices.left(filled, Sh.Choices.names(new)), open, fresh_in(cs, open), left_in(filled, Sh.Choices.names(new), open, h))
