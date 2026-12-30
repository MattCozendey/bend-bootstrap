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
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_rest.bend as R
import ./solver_run.bend as Rn
import ./solver_whole.bend as Wh
import ./ctx.bend as Ctx

# The hints of a failed run are true
# ==================================

def Filled(i: D.Instance, w: Ctx.Terms()) -> Ctx.Defs():
  D.Instance.fill(i, w)

def fill_known(i: D.Instance, +w: Ctx.Terms()) -> {H.Known(Filled(i, w)) == H.Known(Sl.Instance.book(i)) : Nm.Trie<Bool>}:
  match i:
    case D.Instance{+book, +open}:
      Equal.cong(Ctx.Names(), Nm.Trie<Bool>, x => V.Names.of(x), Sl.Defs.names(H.Fill(book, open, w)), Sl.Defs.names(book), H.fill_names(book, open, w))

def names_fill(i: D.Instance, +w: Ctx.Terms()) -> {Sl.Defs.names(Filled(i, w)) == Sl.Defs.names(Sl.Instance.book(i)) : Ctx.Names()}:
  match i:
    case D.Instance{+book, +open}:
      H.fill_names(book, open, w)

def Heard.why(x: V.Heard) -> List<&2, V.Why>:
  match x:
    case V.Heard{why, _}:
      why

def or_false(a: Bool, h: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def closed_at(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Ctx.Names()) -> {H.Closed(i, w, Pt.C(x, ks)) == True{} : Bool}:
  %fill_known(i, w) : {Cl.Defs.closed(H.Kept(i, w, Pt.C(x, ks)), V.Marks.of(Pt.C(x, ks)), _) == True{} : Bool}
  Pt.closed(x, Filled(i, w), sf, ks)

# the job for some names, written out
def Fit(+i: D.Instance, +ds: Ctx.Defs()) -> Bool:
  Bool.and(V.Index.fits(List.length(&2, Bk.Def, ds)), Sl.Choices.fit(V.Choices.of(ds, Sl.Instance.open(i)), Sl.Instance.open(i), Sl.Defs.names(ds)))

def Made(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +ks: Ctx.Names(), old: V.Part, step: Nat) -> V.Job:
  V.Job{ks, Pt.P(x, ks), old, step, H.Chosen(i, w, Pt.C(x, ks)), Fit(i, H.Kept(i, w, Pt.C(x, ks)))}

def job_is(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Ctx.Names(), +old: V.Part, +step: Nat) -> {Sp.Job.over(ks, old, step, i, x) == Made(i, w, x, ks, old, step) : V.Job}:
  +p = Pt.P(x, ks)
  %Equal.sym(Ctx.Defs(), V.Part.book(p, x), H.Kept(i, w, Pt.C(x, ks)), Pt.book_is(x, Filled(i, w), sf, ks)) : {V.Job.with(ks, old, step, p, _, Sl.Instance.open(i)) == Made(i, w, x, ks, old, step) : V.Job}
  {==}

def heard_whys(-ds: Ctx.Defs(), -old: Nm.Trie<Bool>, x: V.Heard, -y: V.Heard, e: {x == y : V.Heard}, h: Rn.Heard.Ok(ds, old, x)) -> H.Whys(ds, Heard.why(y)):
  match x h:
    case V.Heard{_, _} Rn.Heard.Of{w, _}:
      %e : H.Whys(ds, Heard.why(_))
      w

# what a run says of the defs that it does not accept, the core did say
def heard_if(all: Bool, +x: Sh.Shelf, +p: V.Part, +old: V.Part, +step: Nat, -why: List<&2, V.Why>, -sure: Bool, e: {V.Job.heard.if(all, p, old, step, x) == V.Heard{why, sure} : V.Heard}) -> H.Whys(V.Part.book(p, x), why):
  match all:
    case True{}:
      %Equal.cong(V.Heard, List<&2, V.Why>, y => Heard.why(y), V.Heard{Nil{}, True{}}, V.Heard{why, sure}, e) : H.Whys(V.Part.book(p, x), _)
      Unit{}
    case False{}:
      +ds = V.Part.book(p, x)
      heard_whys(ds, Rn.Part.s(old), V.Part.heard(V.Sizes.of(step, ds), ds, old), V.Heard{why, sure}, e, Rn.part_heard(V.Sizes.of(step, ds), ds, old, Wh.whole_read(V.Sizes.of(step, ds), ds)))

def whys_of(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Ctx.Names(), +old: V.Part, +step: Nat, -why: List<&2, V.Why>, -sure: Bool, e: {V.Job.heard(Made(i, w, x, ks, old, step), x) == V.Heard{why, sure} : V.Heard}) -> H.Whys(H.Kept(i, w, Pt.C(x, ks)), why):
  +p = Pt.P(x, ks)
  %Pt.book_is(x, Filled(i, w), sf, ks) : H.Whys(_, why)
  heard_if(Y.Names.in(V.Part.ks(p), V.Part.s(old)), x, p, old, step, why, sure, e)

# Choices that fit the holes and the names of a part fit the ones of the book
def fit_more(cs: List<&2, Sl.Choice>, +open: Ctx.Names(), +a: Ctx.Names(), +b: Ctx.Names(), +hi: O.In(a, b), +h: {Sl.Choices.fit(cs, open, a) == True{} : Bool}) -> {Sl.Choices.fit(cs, open, b) == True{} : Bool}:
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

def fit_any(cs: List<&2, Sl.Choice>, +f: Bool, +open: Ctx.Names(), +a: Ctx.Names(), +b: Ctx.Names(), +hi: O.In(a, b), h: {Bool.or(Bool.and(f, Sl.Choices.fit(cs, open, a)), Bool.not(V.Choices.any(cs))) == True{} : Bool}) -> {Sl.Choices.fit(cs, open, b) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      fit_more(Con{c, rest}, open, a, b, hi, K.and.r(f, Sl.Choices.fit(Con{c, rest}, open, a), or_false(Bool.and(f, Sl.Choices.fit(Con{c, rest}, open, a)), h)))

def kept_names(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Ctx.Names()) -> O.In(Sl.Defs.names(H.Kept(i, w, Pt.C(x, ks))), Sl.Defs.names(Sl.Instance.book(i))):
  +c = Pt.C(x, ks)
  %names_fill(i, w) : O.In(Sl.Defs.names(H.Kept(i, w, c)), _)
  R.in_trans(Sl.Defs.names(H.Kept(i, w, c)), c, Sl.Defs.names(Filled(i, w)), Pt.keep_names(Filled(i, w), c), Pt.known(x, Filled(i, w), sf, ks))

def hints_if(b: Bool, +i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: Ctx.Names(), +why: List<&2, V.Why>, +c: V.Part, -r: Bool, hw: H.Whys(H.Kept(i, w, Pt.C(x, asked)), why),
  +e: {Bool.and(Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))), r) == b : Bool}) -> H.Listed(i, V.Failed.hints.if(b, H.Chosen(i, w, Pt.C(x, asked)), why, c)):
  match b:
    case True{}:
      +ds = H.Kept(i, w, Pt.C(x, asked))
      +open = Sl.Instance.open(i)
      H.part_said(i, w, Pt.C(x, asked), why, V.Part.s(c), closed_at(i, w, x, sf, asked),
        fit_any(H.Chosen(i, w, Pt.C(x, asked)), V.Index.fits(List.length(&2, Bk.Def, ds)), open, Sl.Defs.names(ds), Sl.Defs.names(Sl.Instance.book(i)), kept_names(i, w, x, sf, asked),
          K.and.l(Bool.or(Fit(i, ds), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))), r, e)), hw)
    case False{}:
      Unit{}

def made_true(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: Ctx.Names(), +old: V.Part, +step: Nat, +why: List<&2, V.Why>, -sure: Bool, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), hw: H.Whys(H.Kept(i, w, Pt.C(x, asked)), why)) ->
  H.Listed(i, V.Failed.hints(V.Failed{Made(i, w, x, asked, old, step), why, sure}, ks, c, open)):
  +fit = Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked)))))
  +r = V.Job.serves(Made(i, w, x, asked, old, step), ks, c, open)
  hints_if(Bool.and(fit, r), i, w, x, sf, asked, why, c, r, hw, {==})

# A failed run of the core that stays
# -----------------------------------
#
# The core got the whole book, so what it said of a def is at the def's own index there, and the book holds all that the
# def rests on. A def that it did not accept gives a hint with the whole book as its part

# what the core that stays said of a def that it did not accept
type Said.Kept<-ds: Ctx.Defs(), -k: List<&2, Word(8n)>, -b: Word(8n)> is Data:
  Said.Kept{j: Nat, at: Sp.Def.At<ds, j, k>, h: {Sd.Byte.is_eq(b, Sd.Byte.from_u32(49)) == False{} : Bool}, told: Sl.Told<ds, j, b>}

def Kept.Why(-ds: Ctx.Defs(), y: V.Why) -> Data:
  match y:
    case V.Why{_, k, b}:
      Said.Kept<ds, k, b>

def Kept.Whys(-ds: Ctx.Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, y => Kept.Why(ds, y))

def not_one(b: Bool, +c: Bool, h: {Bool.and(c, Bool.not(b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, K.and.r(c, Bool.not(True{}), h))
    case False{}:
      {==}

def put_at(-ds: Ctx.Defs(), -k: List<&2, Word(8n)>, -b: Word(8n), -j: Nat, -why: List<&2, V.Why>, s: Sp.Said.At<ds, k, b>, h: {V.Byte.is_one(b) == False{} : Bool}, x: Kept.Whys(ds, why)) -> Kept.Whys(ds, Con{V.Why{j, k, b}, why}):
  match s:
    case Sp.Said.At{n, at, told}:
      Sp.And{Said.Kept{n, at, h, told}, x}

def put_said(old: Bool, -ds: Ctx.Defs(), +k: List<&2, Word(8n)>, +j: Nat, +b: Word(8n), +c: Bool, -why: List<&2, V.Why>, s: Sp.Said.if(old, ds, k, b), hb: {Bool.and(c, Bool.not(V.Byte.is_one(b))) == True{} : Bool},
  x: Kept.Whys(ds, why)) -> Kept.Whys(ds, Con{V.Why{j, k, b}, why}):
  match old:
    case True{}:
      K.ft(Kept.Whys(ds, Con{V.Why{j, k, b}, why}), Equal.trans(Bool, True{}, V.Byte.is_one(b), False{}, (%Equal.sym(Word(8n), b, Sd.Byte.from_u32(49), s) : {True{} == V.Byte.is_one(_) : Bool}; {==}), not_one(V.Byte.is_one(b), c, hb)))
    case False{}:
      put_at(ds, k, b, j, why, s, not_one(V.Byte.is_one(b), c, hb), x)

def put_ok(bad: Bool, old: Bool, -ds: Ctx.Defs(), +k: List<&2, Word(8n)>, +j: Nat, +b: Word(8n), +c: Bool, -why: List<&2, V.Why>, eb: {Bool.and(c, Bool.not(V.Byte.is_one(b))) == bad : Bool}, s: Sp.Said.if(old, ds, k, b),
  x: Kept.Whys(ds, why)) -> Kept.Whys(ds, V.Why.put(bad, k, j, b, why)):
  match bad:
    case True{}:
      put_said(old, ds, k, j, b, c, why, s, eb, x)
    case False{}:
      x

# the defs that the core that stays did not accept, among the defs rest from the index from on
def heard_kept(rest: Ctx.Defs(), bs: List<&2, Word(8n)>, +from: Nat, why: List<&2, V.Why>, sure: Bool, -ds: Ctx.Defs(), +old: Nm.Trie<Bool>, said: Sp.Said.all(ds, rest, old, bs), x: Kept.Whys(ds, why)) ->
  Kept.Whys(ds, Sp.Heard.why(V.Heard.of(rest, bs, from, why, sure))):
  match rest bs said:
    case Nil{} _ _:
      x
    case Con{_, _} Nil{} _:
      x
    case Con{Bk.Def{+k, T, v, o}, more} Con{+b, +bs2} Sp.And{s, said2}:
      +c = V.Index.fits(from)
      heard_kept(more, bs2, 1n+from, V.Why.put(Bool.and(c, Bool.not(V.Byte.is_one(b))), k, from, b, why), Bool.and(sure, c), ds, old, said2,
        put_ok(Bool.and(c, Bool.not(V.Byte.is_one(b))), Y.Marks.has(k, old), ds, k, from, b, c, why, {==}, s, x))

def fill_open(ds: Ctx.Defs(), +w: Ctx.Terms()) -> {D.Defs.fill(ds, Nil{}, w) == ds : Ctx.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Ctx.Defs(), D.Defs.fill(rest, Nil{}, w), rest, fill_open(rest, w)) : {Con{Bk.Def{k, T, v, o}, _} == Con{Bk.Def{k, T, v, o}, rest} : Ctx.Defs()}
      {==}

def choices_nil(ds: Ctx.Defs()) -> {V.Choices.of(ds, Nil{}) == Nil{} : List<&2, Sl.Choice>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, +v, o}, +rest}:
      choices_nil(rest)

def names_nil(ks: Ctx.Names(), h: {V.Names.none(ks) == True{} : Bool}) -> {ks == Nil{} : Ctx.Names()}:
  match ks:
    case Nil{}:
      {==}
    case Con{y, more}:
      K.ff({Con{y, more} == Nil{} : Ctx.Names()}, h)

def kept_said(+k: List<&2, Word(8n)>, +b: Word(8n), -rest: List<&2, Sl.Hint>, +book: Ctx.Defs(), +ps: Ctx.Names(), +wb: {Sl.Defs.within(D.Defs.keep(book, ps), ps) == True{} : Bool},
  y: Said.Kept<D.Defs.keep(book, ps), k, b>, a: H.Listed(D.Instance{book, Nil{}}, rest)) -> H.Listed(D.Instance{book, Nil{}}, V.Why.put.hint(True{}, Nil{}, k, b, rest)):
  match y:
    case Said.Kept{+j, +at, +h, +told}:
      +F = D.Defs.keep(D.Defs.fill(book, Nil{}, Nil{}), ps)
      +eF : {D.Defs.keep(book, ps) == F : Ctx.Defs()} = Equal.cong(Ctx.Defs(), Ctx.Defs(), d => D.Defs.keep(d, ps), book, D.Defs.fill(book, Nil{}, Nil{}), Equal.sym(Ctx.Defs(), D.Defs.fill(book, Nil{}, Nil{}), book, fill_open(book, Nil{})))
      Sp.And{H.said_if(Sl.Letter.refuses(Sd.Byte.to_u32(b)), D.Instance{book, Nil{}}, Nil{}, k, b, {==}, h,
        Sp.Said.Of{Nil{}, ps, j, (%eF : {Sl.Defs.within(_, ps) == True{} : Bool}; wb), Equal.sym(List<&2, Sl.Choice>, V.Choices.of(F, Nil{}), Nil{}, choices_nil(F)), {==},
          (%eF : Sp.Def.At<_, j, k>; at), (%eF : Sl.Told<_, j, b>; told)}), a}

# the core that stays did not accept the def k: a hint with the part ps that the core got as its part
def kept_put(is_in: Bool, +k: List<&2, Word(8n)>, +b: Word(8n), -rest: List<&2, Sl.Hint>, +book: Ctx.Defs(), +ps: Ctx.Names(), +wb: {Sl.Defs.within(D.Defs.keep(book, ps), ps) == True{} : Bool},
  y: Said.Kept<D.Defs.keep(book, ps), k, b>, a: H.Listed(D.Instance{book, Nil{}}, rest)) -> H.Listed(D.Instance{book, Nil{}}, V.Why.put.hint(is_in, Nil{}, k, b, rest)):
  match is_in:
    case True{}:
      kept_said(k, b, rest, book, ps, wb, y, a)
    case False{}:
      a

def kept_all(why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +rest: List<&2, Sl.Hint>, +book: Ctx.Defs(), +ps: Ctx.Names(), +wb: {Sl.Defs.within(D.Defs.keep(book, ps), ps) == True{} : Bool}, x: Kept.Whys(D.Defs.keep(book, ps), why),
  a: H.Listed(D.Instance{book, Nil{}}, rest)) -> H.Listed(D.Instance{book, Nil{}}, V.Whys.hints(why, Nil{}, s, rest)):
  match why x:
    case Nil{} _:
      a
    case Con{V.Why{+j, +k, +b}, +more} Sp.And{y, z}:
      kept_all(more, s, V.Why.put.hint(Y.Marks.has(k, s), Nil{}, k, b, rest), book, ps, wb, z, kept_put(Y.Marks.has(k, s), k, b, rest, book, ps, wb, y, a))

def kept_nil(+book: Ctx.Defs(), +open: Ctx.Names(), +w: Ctx.Terms(), +cs: Ctx.Names(), +why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +eo: {open == Nil{} : Ctx.Names()}, +ps: Ctx.Names(),
  +wb: {Sl.Defs.within(D.Defs.keep(D.Defs.fill(book, open, w), ps), ps) == True{} : Bool}, x: Kept.Whys(D.Defs.keep(D.Defs.fill(book, open, w), ps), why)) ->
  H.Listed(D.Instance{book, open}, V.Whys.hints(why, V.Choices.of(D.Defs.keep(D.Defs.fill(book, open, w), cs), open), s, Nil{})):
  +K = D.Defs.keep(D.Defs.fill(book, Nil{}, w), cs)
  +ef : {D.Defs.keep(D.Defs.fill(book, Nil{}, w), ps) == D.Defs.keep(book, ps) : Ctx.Defs()} = Equal.cong(Ctx.Defs(), Ctx.Defs(), d => D.Defs.keep(d, ps), D.Defs.fill(book, Nil{}, w), book, fill_open(book, w))
  %Equal.sym(Ctx.Names(), open, Nil{}, eo) : H.Listed(D.Instance{book, _}, V.Whys.hints(why, V.Choices.of(D.Defs.keep(D.Defs.fill(book, _, w), cs), _), s, Nil{}))
  %Equal.sym(List<&2, Sl.Choice>, V.Choices.of(K, Nil{}), Nil{}, choices_nil(K)) : H.Listed(D.Instance{book, Nil{}}, V.Whys.hints(why, _, s, Nil{}))
  kept_all(why, s, Nil{}, book, ps, (%ef : {Sl.Defs.within(_, ps) == True{} : Bool}; (%eo : {Sl.Defs.within(D.Defs.keep(D.Defs.fill(book, _, w), ps), ps) == True{} : Bool}; wb)),
    (%ef : Kept.Whys(_, why); (%eo : Kept.Whys(D.Defs.keep(D.Defs.fill(book, _, w), ps), why); x)), Unit{})

# The hints of the core that stays, in an instance that fits it: it has no hole, so its book is filled as it is, and
# no choice is made. ps: the closed part that the core got
def kept_inst(i: D.Instance, +w: Ctx.Terms(), +cs: Ctx.Names(), +why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +fits: Sp.Fits(i), +ps: Ctx.Names(), +wb: {Sl.Defs.within(D.Defs.keep(D.Instance.fill(i, w), ps), ps) == True{} : Bool},
  x: Kept.Whys(D.Defs.keep(D.Instance.fill(i, w), ps), why)) -> H.Listed(i, V.Whys.hints(why, H.Chosen(i, w, cs), s, Nil{})):
  match i:
    case D.Instance{+book, +open}:
      +bad = V.Hints.bad(book, Sp.Names.marked(D.Instance{book, open}))
      +A = Bool.and(V.Hints.none(bad), V.Names.none(open))
      +B = Bool.and(V.Names.are_once(Sl.Defs.names(book), Sp.Names.marked(D.Instance{book, open})), V.Index.fits(List.length(&2, Bk.Def, book)))
      kept_nil(book, open, w, cs, why, s, names_nil(open, K.and.r(V.Hints.none(bad), V.Names.none(open), K.and.l(A, B, fits))), ps, wb, x)

def hints_kept(b: Bool, -i: D.Instance, -ch: List<&2, Sl.Choice>, -why: List<&2, V.Why>, -c: V.Part, x: H.Listed(i, V.Whys.hints(why, ch, V.Part.s(c), Nil{}))) -> H.Listed(i, V.Failed.hints.if(b, ch, why, c)):
  match b:
    case True{}:
      x
    case False{}:
      Unit{}

def why_of(-h: V.Heard, -why: List<&2, V.Why>, -sure: Bool, e: {V.Heard{Sp.Heard.why(h), False{}} == V.Heard{why, sure} : V.Heard}) -> {Sp.Heard.why(h) == why : List<&2, V.Why>}:
  Equal.cong(V.Heard, List<&2, V.Why>, y => Sp.Heard.why(y), V.Heard{Sp.Heard.why(h), False{}}, V.Heard{why, sure}, e)

def failed_heard(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: Ctx.Names(), +old: V.Part, +step: Nat, +why: List<&2, V.Why>, +sure: Bool, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(),
  eh: Sp.Heard.Of<i, w, x, Made(i, w, x, asked, old, step), V.Heard{why, sure}>) -> H.Listed(i, V.Failed.hints(V.Failed{Made(i, w, x, asked, old, step), why, sure}, ks, c, open)):
  match eh:
    case Sp.Heard.fresh{e}:
      made_true(i, w, x, sf, asked, old, step, why, sure, ks, c, open, whys_of(i, w, x, sf, asked, old, step, why, sure, e))
    case Sp.Heard.kept{+bs, +fits, _, e, +ps, +closed, said}:
      +j = Made(i, w, x, asked, old, step)
      +fit = Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked)))))
      +kb = V.Kept.book(asked, x)
      hints_kept(Bool.and(fit, V.Job.serves(j, ks, c, open)), i, H.Chosen(i, w, Pt.C(x, asked)), why, c,
        kept_inst(i, w, Pt.C(x, asked), why, V.Part.s(c), fits, ps, closed,
          (%why_of(V.Heard.of(kb, bs, 0n, Nil{}, True{}), why, sure, e) : Kept.Whys(D.Defs.keep(D.Instance.fill(i, w), ps), _);
            heard_kept(kb, bs, 0n, Nil{}, True{}, D.Defs.keep(D.Instance.fill(i, w), ps), V.Part.s(old), said, Unit{}))))

# each hint that a question gets from a failed run is true, for all names ks and parts c
def failed_true(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, f: V.Failed, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), h: Sp.Failed.Ok(i, w, x, f)) -> H.Listed(i, V.Failed.hints(f, ks, c, open)):
  match f h:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure} Sp.And{Sp.And{+ej, _}, eh}:
      +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
      +e = Equal.trans(V.Job, j, Sp.Job.over(asked, old, step, i, x), Made(i, w, x, asked, old, step), ej, job_is(i, w, x, sf, asked, old, step))
      %Equal.sym(V.Job, j, Made(i, w, x, asked, old, step), e) : H.Listed(i, V.Failed.hints(V.Failed{_, why, sure}, ks, c, open))
      failed_heard(i, w, x, sf, asked, old, step, why, sure, ks, c, open, (%e : Sp.Heard.Of<i, w, x, _, V.Heard{why, sure}>; eh))

def said_true(fs: List<&2, V.Failed>, +i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), h: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))) -> H.Listed(i, V.Fails.said(fs, ks, c, open)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{+f, +rest} Sp.And{a, b}:
      H.append_all(V.Failed.hints(f, ks, c, open), i, V.Fails.said(rest, ks, c, open), failed_true(i, w, x, sf, f, ks, c, open, a), said_true(rest, i, w, x, sf, ks, c, open, b))

def book_bad(i: D.Instance) -> H.Listed(i, V.Hints.bad(Sl.Instance.book(i), H.Known(Sl.Instance.book(i)))):
  match i:
    case D.Instance{+book, +open}:
      H.bad_all(book, Nil{}, open)

# the hints of the failed runs, and the missing and doubled names: what Names.hints puts after the asked name
def after_true(+i: D.Instance, +w: Ctx.Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +fs: List<&2, V.Failed>, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), h: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))) ->
  H.Listed(i, List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), V.Hints.within(V.Hints.bad(Sl.Instance.book(i), H.Known(Sl.Instance.book(i))), V.Part.s(c)))):
  +bad = V.Hints.bad(Sl.Instance.book(i), H.Known(Sl.Instance.book(i)))
  H.append_all(V.Fails.hints(fs, ks, c, open), i, V.Hints.within(bad, V.Part.s(c)), H.once_all(V.Fails.said(fs, ks, c, open), i, Nm.Trie.empty{}, said_true(fs, i, w, x, sf, ks, c, open, h)), H.within_all(bad, i, V.Part.s(c), book_bad(i)))
