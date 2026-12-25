import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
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

# The hints of a failed run are true
# ==================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

def Filled(i: S.Instance, w: Terms()) -> Defs():
  D.Instance.fill(i, w)

def fill_known(i: S.Instance, +w: Terms()) -> {H.Known(Filled(i, w)) == H.Known(Old.Instance.book(i)) : Nm.Trie<Bool>}:
  match i:
    case S.Instance{+book, +open}:
      Equal.cong(Names(), Nm.Trie<Bool>, x => V.Names.of(x), Sl.Defs.names(H.Fill(book, open, w)), Sl.Defs.names(book), H.fill_names(book, open, w))

def names_fill(i: S.Instance, +w: Terms()) -> {Sl.Defs.names(Filled(i, w)) == Sl.Defs.names(Old.Instance.book(i)) : Names()}:
  match i:
    case S.Instance{+book, +open}:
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

def closed_at(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names()) -> {H.Closed(i, w, Pt.C(x, ks)) == True{} : Bool}:
  %fill_known(i, w) : {Cl.Defs.closed(H.Kept(i, w, Pt.C(x, ks)), V.Marks.of(Pt.C(x, ks)), _) == True{} : Bool}
  Pt.closed(x, Filled(i, w), sf, ks)

# the job for some names, written out
def Fit(+i: S.Instance, +ds: Defs()) -> Bool:
  Bool.and(V.Index.fits(List.length(&2, Bk.Def, ds)), Sl.Choices.fit(V.Choices.of(ds, Sl.Instance.open(i)), Sl.Instance.open(i), Sl.Defs.names(ds)))

def Made(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +ks: Names(), old: V.Part, step: Nat) -> V.Job:
  V.Job{ks, Pt.P(x, ks), old, step, H.Chosen(i, w, Pt.C(x, ks)), Fit(i, H.Kept(i, w, Pt.C(x, ks)))}

def job_is(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names(), +old: V.Part, +step: Nat) -> {Sp.Job.over(ks, old, step, i, x) == Made(i, w, x, ks, old, step) : V.Job}:
  +p = Pt.P(x, ks)
  %Equal.sym(Defs(), V.Part.book(p, x), H.Kept(i, w, Pt.C(x, ks)), Pt.book_is(x, Filled(i, w), sf, ks)) : {V.Job.with(ks, old, step, p, _, Sl.Instance.open(i)) == Made(i, w, x, ks, old, step) : V.Job}
  {==}

def heard_whys(-ds: Defs(), -old: Nm.Trie<Bool>, x: V.Heard, -y: V.Heard, e: {x == y : V.Heard}, h: Rn.Heard.Ok(ds, old, x)) -> H.Whys(ds, Heard.why(y)):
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

def whys_of(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names(), +old: V.Part, +step: Nat, -why: List<&2, V.Why>, -sure: Bool, e: {V.Job.heard(Made(i, w, x, ks, old, step), x) == V.Heard{why, sure} : V.Heard}) -> H.Whys(H.Kept(i, w, Pt.C(x, ks)), why):
  +p = Pt.P(x, ks)
  %Pt.book_is(x, Filled(i, w), sf, ks) : H.Whys(_, why)
  heard_if(Y.Names.in(V.Part.ks(p), V.Part.s(old)), x, p, old, step, why, sure, e)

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
      fit_more(Con{c, rest}, open, a, b, hi, K.and.r(f, Sl.Choices.fit(Con{c, rest}, open, a), or_false(Bool.and(f, Sl.Choices.fit(Con{c, rest}, open, a)), h)))

def kept_names(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names()) -> O.In(Sl.Defs.names(H.Kept(i, w, Pt.C(x, ks))), Sl.Defs.names(Old.Instance.book(i))):
  +c = Pt.C(x, ks)
  %names_fill(i, w) : O.In(Sl.Defs.names(H.Kept(i, w, c)), _)
  R.in_trans(Sl.Defs.names(H.Kept(i, w, c)), c, Sl.Defs.names(Filled(i, w)), Pt.keep_names(Filled(i, w), c), Pt.known(x, Filled(i, w), sf, ks))

def hints_if(b: Bool, +i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: Names(), +why: List<&2, V.Why>, +c: V.Part, -r: Bool, hw: H.Whys(H.Kept(i, w, Pt.C(x, asked)), why),
  +e: {Bool.and(Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))), r) == b : Bool}) -> H.Listed(i, V.Failed.hints.if(b, H.Chosen(i, w, Pt.C(x, asked)), why, c)):
  match b:
    case True{}:
      +ds = H.Kept(i, w, Pt.C(x, asked))
      +open = Sl.Instance.open(i)
      H.part_said(i, w, Pt.C(x, asked), why, V.Part.s(c), closed_at(i, w, x, sf, asked),
        fit_any(H.Chosen(i, w, Pt.C(x, asked)), V.Index.fits(List.length(&2, Bk.Def, ds)), open, Sl.Defs.names(ds), Sl.Defs.names(Old.Instance.book(i)), kept_names(i, w, x, sf, asked),
          K.and.l(Bool.or(Fit(i, ds), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked))))), r, e)), hw)
    case False{}:
      Unit{}

def made_true(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: Names(), +old: V.Part, +step: Nat, +why: List<&2, V.Why>, -sure: Bool, +ks: Names(), +c: V.Part, +open: Names(), hw: H.Whys(H.Kept(i, w, Pt.C(x, asked)), why)) ->
  H.Listed(i, V.Failed.hints(V.Failed{Made(i, w, x, asked, old, step), why, sure}, ks, c, open)):
  +fit = Bool.or(Fit(i, H.Kept(i, w, Pt.C(x, asked))), Bool.not(V.Choices.any(H.Chosen(i, w, Pt.C(x, asked)))))
  +r = V.Job.serves(Made(i, w, x, asked, old, step), ks, c, open)
  hints_if(Bool.and(fit, r), i, w, x, sf, asked, why, c, r, hw, {==})

# each hint that a question gets from a failed run is true, for all names ks and parts c
def failed_true(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), h: Sp.Failed.Ok(i, w, x, f)) -> H.Listed(i, V.Failed.hints(f, ks, c, open)):
  match f h:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure} Sp.And{Sp.And{+ej, _}, eh}:
      +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
      +e = Equal.trans(V.Job, j, Sp.Job.over(asked, old, step, i, x), Made(i, w, x, asked, old, step), ej, job_is(i, w, x, sf, asked, old, step))
      %Equal.sym(V.Job, j, Made(i, w, x, asked, old, step), e) : H.Listed(i, V.Failed.hints(V.Failed{_, why, sure}, ks, c, open))
      made_true(i, w, x, sf, asked, old, step, why, sure, ks, c, open, whys_of(i, w, x, sf, asked, old, step, why, sure, (%e : {V.Job.heard(_, x) == V.Heard{why, sure} : V.Heard}; eh)))

def said_true(fs: List<&2, V.Failed>, +i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ks: Names(), +c: V.Part, +open: Names(), h: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))) -> H.Listed(i, V.Fails.said(fs, ks, c, open)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{+f, +rest} Sp.And{a, b}:
      H.append_all(V.Failed.hints(f, ks, c, open), i, V.Fails.said(rest, ks, c, open), failed_true(i, w, x, sf, f, ks, c, open, a), said_true(rest, i, w, x, sf, ks, c, open, b))

def book_bad(i: S.Instance) -> H.Listed(i, V.Hints.bad(Old.Instance.book(i), H.Known(Old.Instance.book(i)))):
  match i:
    case S.Instance{+book, +open}:
      H.bad_all(book, Nil{}, open)

# the hints of the failed runs, and the missing and doubled names: what Names.hints puts after the asked name
def after_true(+i: S.Instance, +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +fs: List<&2, V.Failed>, +ks: Names(), +c: V.Part, +open: Names(), h: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))) ->
  H.Listed(i, List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), V.Hints.within(V.Hints.bad(Old.Instance.book(i), H.Known(Old.Instance.book(i))), V.Part.s(c)))):
  +bad = V.Hints.bad(Old.Instance.book(i), H.Known(Old.Instance.book(i)))
  H.append_all(V.Fails.hints(fs, ks, c, open), i, V.Hints.within(bad, V.Part.s(c)), H.once_all(V.Fails.said(fs, ks, c, open), i, Nm.Trie.empty{}, said_true(fs, i, w, x, sf, ks, c, open, h)), H.within_all(bad, i, V.Part.s(c), book_bad(i)))
