import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ../shelf.bend as Sh
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_rest.bend as R
import ./solver_run.bend as Rn
import ./solver_whole.bend as Wh
import ../../../Shared/proofs/split.bend as By

# The hints of a failed run are true
# ==================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Filled(i: D.Instance, w: Terms()) -> Defs():
  D.Instance.fill(i, w)

def names_fill(i: D.Instance, +w: Terms()) -> {Sl.Defs.names(Filled(i, w)) == Sl.Defs.names(Sl.Instance.book(i)) : Names()}:
  match i:
    case D.Instance{+book, +open}:
      H.fill_names(book, open, w)

def Heard.why(x: V.Heard) -> List<&2, V.Why>:
  match x:
    case V.Heard{why, _}:
      why

def closed_at(+i: D.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names()) -> {H.Closed(i, w, Pt.C(x, ks)) == True{} : Bool}:
  %{\{D.Instance: +book => +open => Equal.cong(Names(), Nm.Trie<Bool>, x2 => V.Names.of(x2), Sl.Defs.names(H.Fill(book, open, w)), Sl.Defs.names(book), H.fill_names(book, open, w)); \{}} : @i2: D.Instance -> {H.Known(Filled(i2, w)) == H.Known(Sl.Instance.book(i2)) : Nm.Trie<Bool>}}(i) : {Cl.Defs.closed(H.Kept(i, w, Pt.C(x, ks)), V.Marks.of(Pt.C(x, ks)), _) == True{} : Bool}
  Pt.closed(x, Filled(i, w), sf, ks)

# the job for some names, written out
def Fit(+i: D.Instance, +ds: Defs()) -> Bool:
  Bool.and(V.Index.fits(List.length(&2, Bk.Def, ds)), Sl.Choices.fit(V.Choices.of(ds, Sl.Instance.open(i)), Sl.Instance.open(i), Sl.Defs.names(ds)))

def Made(+i: D.Instance, +w: Terms(), +x: Sh.Shelf, +ks: Names(), old: V.Part, step: Nat) -> V.Job:
  V.Job{ks, Pt.P(x, ks), old, step, H.Chosen(i, w, Pt.C(x, ks)), Fit(i, H.Kept(i, w, Pt.C(x, ks)))}

def job_is(+i: D.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names(), +old: V.Part, +step: Nat) -> {Sp.Job.over(ks, old, step, i, x) == Made(i, w, x, ks, old, step) : V.Job}:
  +p = Pt.P(x, ks)
  %Equal.sym(Defs(), V.Part.book(p, x), H.Kept(i, w, Pt.C(x, ks)), Pt.book_is(x, Filled(i, w), sf, ks)) : {V.Job.with(ks, old, step, p, _, Sl.Instance.open(i)) == Made(i, w, x, ks, old, step) : V.Job}
  {==}

def heard_whys(-ds: Defs(), -old: Nm.Trie<Bool>, x: V.Heard, -y: V.Heard, e: {x == y : V.Heard}, h: Rn.Heard.Ok(ds, old, x)) -> H.Whys(ds, Heard.why(y)):
  match x h:
    case V.Heard{_, _} Rn.Heard.Of{w, _}:
      %e : H.Whys(ds, Heard.why(_))
      w

def whys_of(+i: D.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names(), +old: V.Part, +step: Nat, -why: List<&2, V.Why>, -sure: Bool, e: {V.Job.heard(Made(i, w, x, ks, old, step), x) == V.Heard{why, sure} : V.Heard}) -> H.Whys(H.Kept(i, w, Pt.C(x, ks)), why):
  +p = Pt.P(x, ks)
  %Pt.book_is(x, Filled(i, w), sf, ks) : H.Whys(_, why)
  By.bool(Y.Names.in(V.Part.ks(p), V.Part.s(old)), all => @e2: {V.Job.heard.if(all, p, old, step, x) == V.Heard{why, sure} : V.Heard} -> H.Whys(V.Part.book(p, x), why), e2 => (%Equal.cong(V.Heard, List<&2, V.Why>, y => Heard.why(y), V.Heard{Nil{}, True{}}, V.Heard{why, sure}, e2) : H.Whys(V.Part.book(p, x), _); Unit{}), e2 => (+ds = V.Part.book(p, x); heard_whys(ds, Rn.Part.s(old), V.Part.heard(V.Sizes.of(step, ds), ds, old), V.Heard{why, sure}, e2, Rn.part_heard(V.Sizes.of(step, ds), ds, old, Wh.whole_read(V.Sizes.of(step, ds), ds)))))(e)

# Choices that fit the holes and the names of a part fit the ones of the book
def fit_more(cs: List<&2, Sl.Choice>, +open: Names(), +a: Names(), +b: Names(), +hi: O.In(a, b), +h: {Sl.Choices.fit(cs, open, a) == True{} : Bool}) -> {Sl.Choices.fit(cs, open, b) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+k, _}, +rest}:
      +o = Th.Names.has(open, k)
      +m = Sl.Choices.fit(rest, Sl.Names.drop(open, k), a)
      +oa = Bool.and(o, Th.Names.has(a, k))
      +t = K.and.l(oa, m, h)
      K.and.i(Bool.and(o, Th.Names.has(b, k)), Sl.Choices.fit(rest, Sl.Names.drop(open, k), b),
        K.and.i(o, Th.Names.has(b, k), K.and.l(o, Th.Names.has(a, k), t), O.has_in(a, b, k, hi, K.and.r(o, Th.Names.has(a, k), t))), fit_more(rest, Sl.Names.drop(open, k), a, b, hi, K.and.r(oa, m, h)))

def fit_any(cs: List<&2, Sl.Choice>, +f: Bool, +open: Names(), +a: Names(), +b: Names(), +hi: O.In(a, b), h: {Bool.or(Bool.and(f, Sl.Choices.fit(cs, open, a)), Bool.not(V.Choices.any(cs))) == True{} : Bool}) -> {Sl.Choices.fit(cs, open, b) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      fit_more(cs, open, a, b, hi, K.and.r(f, Sl.Choices.fit(cs, open, a), By.bool(Bool.and(f, Sl.Choices.fit(cs, open, a)), a2 => @h2: {Bool.or(a2, False{}) == True{} : Bool} -> {a2 == True{} : Bool}, h2 => {==}, h2 => h2)(h)))

def kept_names(+i: D.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names()) -> O.In(Sl.Defs.names(H.Kept(i, w, Pt.C(x, ks))), Sl.Defs.names(Sl.Instance.book(i))):
  +c = Pt.C(x, ks)
  %names_fill(i, w) : O.In(Sl.Defs.names(H.Kept(i, w, c)), _)
  R.in_trans(Sl.Defs.names(H.Kept(i, w, c)), c, Sl.Defs.names(Filled(i, w)), Pt.keep_names(Filled(i, w), c), Pt.known(x, Filled(i, w), sf, ks))

# A failed run of the core that stays
# -----------------------------------
#
# The core got the whole book, so what it said of a def is at the def's own index there, and the book holds all that the
# def rests on. A def that it did not accept gives a hint with the whole book as its part

# what the core that stays said of a def that it did not accept
type Said.Kept<-ds: Defs(), -k: List<&2, Word(8n)>, -b: Word(8n)> is Data:
  Said.Kept{j: Nat, at: Sp.Def.At<ds, j, k>, h: {Sd.Byte.is_eq(b, Sd.Byte.from_u32(49)) == False{} : Bool}, told: Sl.Told<ds, j, b>}

def Kept.Why(-ds: Defs(), y: V.Why) -> Data:
  match y:
    case V.Why{_, k, b}:
      Said.Kept<ds, k, b>

def Kept.Whys(-ds: Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, y => Kept.Why(ds, y))

def not_one(b: Bool, +c: Bool, h: {Bool.and(c, Bool.not(b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({b == False{} : Bool}, K.and.r(c, Bool.not(b), h))
    case False{}:
      {==}

# the defs that the core that stays did not accept, among the defs rest from the index from on
def heard_kept(rest: Defs(), bs: List<&2, Word(8n)>, +from: Nat, +why: List<&2, V.Why>, sure: Bool, -ds: Defs(), +old: Nm.Trie<Bool>, said: Sp.Said.all(ds, rest, old, bs), +x: Kept.Whys(ds, why)) ->
  Kept.Whys(ds, Sp.Heard.why(V.Heard.of(rest, bs, from, why, sure))):
  match rest bs said:
    case Nil{} _ _:
      x
    case Con{_, _} Nil{} _:
      x
    case Con{Bk.Def{+k, T, _, _}, more} Con{+b, +bs2} Sp.And{s, said2}:
      +c = V.Index.fits(from)
      heard_kept(more, bs2, 1n+from, V.Why.put(Bool.and(c, Bool.not(V.Byte.is_one(b))), k, from, b, why), Bool.and(sure, c), ds, old, said2,
        By.bool.of(Bool.and(c, Bool.not(V.Byte.is_one(b))), bad => Kept.Whys(ds, V.Why.put(bad, k, from, b, why)), +eb => By.bool(Y.Marks.has(k, old), old2 => @s2: Sp.Said.if(old2, ds, k, b) -> Kept.Whys(ds, Con{V.Why{from, k, b}, why}), s2 => K.ft(Kept.Whys(ds, Con{V.Why{from, k, b}, why}), Equal.trans(Bool, True{}, V.Byte.is_one(b), False{}, (%Equal.sym(Word(8n), b, Sd.Byte.from_u32(49), s2) : {True{} == V.Byte.is_one(_) : Bool}; {==}), not_one(V.Byte.is_one(b), c, eb))), s2 => {\{Sp.Said.At: n => at => told => Sp.And{Said.Kept{n, at, not_one(V.Byte.is_one(b), c, eb), told}, x}; \{}} : @s3: Sp.Said.At<ds, k, b> -> Kept.Whys(ds, Con{V.Why{from, k, b}, why})}(s2))(s), +eb => x))

def fill_open(ds: Defs(), +w: Terms()) -> {D.Defs.fill(ds, Nil{}, w) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Defs(), D.Defs.fill(rest, Nil{}, w), rest, fill_open(rest, w)) : {Con{Bk.Def{k, T, v, o}, _} == ds : Defs()}
      {==}

def choices_nil(ds: Defs()) -> {V.Choices.of(ds, Nil{}) == Nil{} : List<&2, Sl.Choice>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, T, _, _}, +rest}:
      choices_nil(rest)

def kept_all(why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +rest: List<&2, Sl.Hint>, +book: Defs(), +ps: Names(), +wb: {Sl.Defs.within(D.Defs.keep(book, ps), ps) == True{} : Bool}, x: Kept.Whys(D.Defs.keep(book, ps), why),
  +a: H.Listed(D.Instance{book, Nil{}}, rest)) -> H.Listed(D.Instance{book, Nil{}}, V.Whys.hints(why, Nil{}, s, rest)):
  match why x:
    case Nil{} _:
      a
    case Con{V.Why{_, +k, +b}, +more} Sp.And{y, z}:
      kept_all(more, s, V.Why.put.hint(Y.Marks.has(k, s), Nil{}, k, b, rest), book, ps, wb, z, By.bool(Y.Marks.has(k, s), is_in => H.Listed(D.Instance{book, Nil{}}, V.Why.put.hint(is_in, Nil{}, k, b, rest)), {\{Said.Kept: +j => +at => +h => +told => (+F = D.Defs.keep(D.Defs.fill(book, Nil{}, Nil{}), ps); +eF : {D.Defs.keep(book, ps) == F : Defs()} = Equal.cong(Defs(), Defs(), d => D.Defs.keep(d, ps), book, D.Defs.fill(book, Nil{}, Nil{}), Equal.sym(Defs(), D.Defs.fill(book, Nil{}, Nil{}), book, fill_open(book, Nil{}))); Sp.And{H.said_if(Sl.Letter.refuses(Sd.Byte.to_u32(b)), D.Instance{book, Nil{}}, Nil{}, k, b, {==}, h, Sp.Said.Of{Nil{}, ps, j, (%eF : {Sl.Defs.within(_, ps) == True{} : Bool}; wb), Equal.sym(List<&2, Sl.Choice>, V.Choices.of(F, Nil{}), Nil{}, choices_nil(F)), {==}, (%eF : Sp.Def.At<_, j, k>; at), (%eF : Sl.Told<_, j, b>; told)}), a}); \{}} : @y2: Said.Kept<D.Defs.keep(book, ps), k, b> -> H.Listed(D.Instance{book, Nil{}}, V.Why.put.hint(True{}, Nil{}, k, b, rest))}(y), a))

def kept_nil(+book: Defs(), +open: Names(), +w: Terms(), +cs: Names(), +why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +eo: {open == Nil{} : Names()}, +ps: Names(),
  +wb: {Sl.Defs.within(D.Defs.keep(D.Defs.fill(book, open, w), ps), ps) == True{} : Bool}, x: Kept.Whys(D.Defs.keep(D.Defs.fill(book, open, w), ps), why)) ->
  H.Listed(D.Instance{book, open}, V.Whys.hints(why, V.Choices.of(D.Defs.keep(D.Defs.fill(book, open, w), cs), open), s, Nil{})):
  +K = D.Defs.keep(D.Defs.fill(book, Nil{}, w), cs)
  +ef : {D.Defs.keep(D.Defs.fill(book, Nil{}, w), ps) == D.Defs.keep(book, ps) : Defs()} = Equal.cong(Defs(), Defs(), d => D.Defs.keep(d, ps), D.Defs.fill(book, Nil{}, w), book, fill_open(book, w))
  %Equal.sym(Names(), open, Nil{}, eo) : H.Listed(D.Instance{book, _}, V.Whys.hints(why, V.Choices.of(D.Defs.keep(D.Defs.fill(book, _, w), cs), _), s, Nil{}))
  %Equal.sym(List<&2, Sl.Choice>, V.Choices.of(K, Nil{}), Nil{}, choices_nil(K)) : H.Listed(D.Instance{book, Nil{}}, V.Whys.hints(why, _, s, Nil{}))
  kept_all(why, s, Nil{}, book, ps, (%ef : {Sl.Defs.within(_, ps) == True{} : Bool}; (%eo : {Sl.Defs.within(D.Defs.keep(D.Defs.fill(book, _, w), ps), ps) == True{} : Bool}; wb)),
    (%ef : Kept.Whys(_, why); (%eo : Kept.Whys(D.Defs.keep(D.Defs.fill(book, _, w), ps), why); x)), Unit{})

def said_true(fs: List<&2, V.Failed>, +i: D.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names(), +c: V.Part, +open: Names(), h: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))) -> H.Listed(i, V.Fails.said(fs, ks, c, open)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{+f, +rest} Sp.And{a, b}:
      H.append_all(V.Failed.hints(f, ks, c, open), i, V.Fails.said(rest, ks, c, open), {\{V.Failed: \{V.Job: +asked => +p => +old => +step => +choices => +fit => +why => +sure => \{Sp.And: \{Sp.And: +ej => _ => eh => (+j = {V.Job{asked, p, old, step, choices, fit} : V.Job}; +e = Equal.trans(V.Job, j, Sp.Job.over(asked, old, step, i, x), Made(i, w, x, asked, old, step), ej, job_is(i, w, x, sf, asked, old, step)); %Equal.sym(V.Job, j, Made(i, w, x, asked, old, step), e) : H.Listed(i, V.Failed.hints(V.Failed{_, why, sure}, ks, c, open)); {\{Sp.Heard.fresh: e3 => (+fit2 = Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))); +r = V.Job.serves(Made(i, w, x, asked, old, step), ks, c, open); By.bool(Bool.and(fit2, r), b2 => @+e2: {Bool.and(Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))), r) == b2 : Bool} -> H.Listed(i, V.Failed.hints.if(b2, H.Chosen(i, w, Pt.C(x, asked)), why, c)), +e2 => (+ds = H.Kept(i, w, Pt.C(x, asked)); +open2 = Sl.Instance.open(i); H.part_said(i, w, Pt.C(x, asked), why, V.Part.s(c), closed_at(i, w, x, sf, asked), fit_any(H.Chosen(i, w, Pt.C(x, asked)), V.Index.fits(List.length(&2, Bk.Def, ds)), open2, Sl.Defs.names(ds), Sl.Defs.names(Sl.Instance.book(i)), kept_names(i, w, x, sf, asked), K.and.l(Bool.or(Fit(i, ds), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))), r, e2)), whys_of(i, w, x, sf, asked, old, step, why, sure, e3))), +e2 => Unit{})({==})); \{Sp.Heard.kept: +bs => +fits => _ => e3 => +ps => +closed => said => (+j2 = Made(i, w, x, asked, old, step); +fit3 = Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))); +kb = V.Kept.book(asked, x); By.bool(Bool.and(fit3, V.Job.serves(j2, ks, c, open)), b3 => H.Listed(i, V.Failed.hints.if(b3, H.Chosen(i, w, Pt.C(x, asked)), why, c)), {\{D.Instance: +book => +open3 => +fits2 => +wb2 => x2 => (+bad = V.Hints.bad(book, Sp.Names.marked(D.Instance{book, open3})); +A = Bool.and(V.Hints.none(bad), V.Names.none(open3)); +B = Bool.and(V.Names.are_once(Sl.Defs.names(book), Sp.Names.marked(D.Instance{book, open3})), V.Index.fits(List.length(&2, Bk.Def, book))); kept_nil(book, open3, w, Pt.C(x, asked), why, V.Part.s(c), {\{Nil: h2 => {==}; \{Con: +w2923 => +w2924 => h2 => K.ff({Con{w2923, w2924} == Nil{} : Names()}, h2); \{}}} : @ks2: Names() -> @h2: {V.Names.none(ks2) == True{} : Bool} -> {ks2 == Nil{} : Names()}}(open3, K.and.r(V.Hints.none(bad), V.Names.none(open3), K.and.l(A, B, fits2))), ps, wb2, x2)); \{}} : @i2: D.Instance -> @+fits2: Sp.Fits(i2) -> @+wb2: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(i2, w), ps), ps) == True{} : Bool} -> @x2: Kept.Whys(D.Defs.keep(D.Instance.fill(i2, w), ps), why) -> H.Listed(i2, V.Whys.hints(why, H.Chosen(i2, w, Pt.C(x, asked)), V.Part.s(c), Nil{}))}(i, fits, closed, (%Equal.cong(V.Heard, List<&2, V.Why>, y => Sp.Heard.why(y), V.Heard{Sp.Heard.why(V.Heard.of(kb, bs, 0n, Nil{}, True{})), False{}}, V.Heard{why, sure}, e3) : Kept.Whys(D.Defs.keep(D.Instance.fill(i, w), ps), _); heard_kept(kb, bs, 0n, Nil{}, True{}, D.Defs.keep(D.Instance.fill(i, w), ps), V.Part.s(old), said, Unit{}))), Unit{})); \{}}} : @eh2: Sp.Heard.Of<i, w, x, Made(i, w, x, asked, old, step), V.Heard{why, sure}> -> H.Listed(i, V.Failed.hints(V.Failed{Made(i, w, x, asked, old, step), why, sure}, ks, c, open))}((%e : Sp.Heard.Of<i, w, x, _, V.Heard{why, sure}>; eh))); \{}}; \{}}; \{}}; \{}} : @f2: V.Failed -> @h3: Sp.Failed.Ok(i, w, x, f2) -> H.Listed(i, V.Failed.hints(f2, ks, c, open))}(f, a), said_true(rest, i, w, x, sf, ks, c, open, b))

# the hints of the failed runs, and the missing and doubled names: what Names.hints puts after the asked name
def after_true(+i: D.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +fs: List<&2, V.Failed>, +ks: Names(), +c: V.Part, +open: Names(), h: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))) ->
  H.Listed(i, List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), V.Hints.within(V.Hints.bad(Sl.Instance.book(i), H.Known(Sl.Instance.book(i))), V.Part.s(c)))):
  +bad = V.Hints.bad(Sl.Instance.book(i), H.Known(Sl.Instance.book(i)))
  H.append_all(V.Fails.hints(fs, ks, c, open), i, V.Hints.within(bad, V.Part.s(c)), H.once_all(V.Fails.said(fs, ks, c, open), i, Nm.Trie.empty{}, said_true(fs, i, w, x, sf, ks, c, open, h)), H.within_all(bad, i, V.Part.s(c), {\{D.Instance: +book => +open2 => H.bad_all(book, Nil{}, open2); \{}} : @i2: D.Instance -> H.Listed(i2, V.Hints.bad(Sl.Instance.book(i2), H.Known(Sl.Instance.book(i2))))}(i)))
