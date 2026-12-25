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
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_part.bend as Pt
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

def put_ds(x: Y.Index, -k: List<&2, Word(8n)>, -js: Names(), -ds: Defs()) -> {Y.Index.ds(Y.Index.put(k, js, ds, x)) == ds : Defs()}:
  match x:
    case Y.Index{_, _, _}:
      {==}

def index_ds(ds: Defs()) -> {Y.Index.ds(Y.Index.of(ds)) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      put_ds(Y.Index.of(rest), n, Y.Seen.ks(Y.Term.seen(T, Y.Term.seen(v, Y.Seen{Nil{}, Nm.Trie.empty{}}))), Con{Bk.Def{n, T, v, o}, rest})

# the names of the part of a job, and its book
def At(+i: S.Instance, w: Terms(), +asked: Names()) -> Names():
  Pt.C(Filled(i, w), asked)

def book_is(+ds: Defs(), +ks: Names()) -> {V.Part.book(Pt.P(ds, ks), ds) == D.Defs.keep(ds, Pt.C(ds, ks)) : Defs()}:
  %Equal.sym(V.Part, Pt.P(ds, ks), V.Part.of(Pt.C(ds, ks)), Pt.part_is(ds, ks)) : {V.Part.book(_, ds) == D.Defs.keep(ds, Pt.C(ds, ks)) : Defs()}
  Ck.part_keep(ds, Pt.C(ds, ks))

def closed_at(+i: S.Instance, +w: Terms(), +ks: Names()) -> {H.Closed(i, w, At(i, w, ks)) == True{} : Bool}:
  %fill_known(i, w) : {Cl.Defs.closed(H.Kept(i, w, At(i, w, ks)), V.Marks.of(At(i, w, ks)), _) == True{} : Bool}
  Pt.closed(Filled(i, w), ks)

# the job for some names, written out
def Made(+i: S.Instance, +w: Terms(), +ks: Names(), big: Bool) -> V.Job:
  V.Job{ks, Pt.P(Filled(i, w), ks), big, H.Chosen(i, w, At(i, w, ks)), Bool.and(V.Index.fits(List.length(&2, Bk.Def, H.Kept(i, w, At(i, w, ks)))), H.Fits(i, w, At(i, w, ks)))}

def with_is(i: S.Instance, +ks: Names(), +big: Bool, +p: V.Part, +ds: Defs()) ->
  {V.Job.with(ks, big, p, ds, i) == V.Job{ks, p, big, V.Choices.of(ds, Sl.Instance.open(i)), Bool.and(V.Index.fits(List.length(&2, Bk.Def, ds)), Sl.Choices.fit(V.Choices.of(ds, Sl.Instance.open(i)), Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))))} : V.Job}:
  match i:
    case S.Instance{_, _}:
      {==}

def job_is(+i: S.Instance, +w: Terms(), +ks: Names(), +big: Bool) -> {V.Job.of(ks, big, i, Sp.Book.index(i, w)) == Made(i, w, ks, big) : V.Job}:
  +ds = Filled(i, w)
  +p = Pt.P(ds, ks)
  %Equal.sym(Defs(), Y.Index.ds(Y.Index.of(ds)), ds, index_ds(ds)) : {V.Job.with(ks, big, p, V.Part.book(p, _), i) == Made(i, w, ks, big) : V.Job}
  %Equal.sym(Defs(), V.Part.book(p, ds), H.Kept(i, w, At(i, w, ks)), book_is(ds, ks)) : {V.Job.with(ks, big, p, _, i) == Made(i, w, ks, big) : V.Job}
  with_is(i, ks, big, p, H.Kept(i, w, At(i, w, ks)))

def heard_whys(-ds: Defs(), -why: List<&2, V.Why>, -sure: Bool, x: Rn.Heard.Of<ds, why, sure>) -> H.Whys(ds, why):
  match x:
    case Rn.Heard.Of{w, _}:
      w

def whys_of(+i: S.Instance, +w: Terms(), +ks: Names(), +big: Bool, -why: List<&2, V.Why>, -sure: Bool, e: {V.Job.heard(Made(i, w, ks, big), Filled(i, w)) == V.Heard{why, sure} : V.Heard}) -> H.Whys(H.Kept(i, w, At(i, w, ks)), why):
  +ds = V.Part.book(Pt.P(Filled(i, w), ks), Filled(i, w))
  %book_is(Filled(i, w), ks) : H.Whys(_, why)
  heard_whys(ds, why, sure, (%e : Rn.Heard.Ok(ds, _); Rn.core_heard(V.Sizes.of(big, ds), ds, Wh.whole_read(V.Sizes.of(big, ds), ds))))

def hints_if(b: Bool, +i: S.Instance, +w: Terms(), +asked: Names(), +why: List<&2, V.Why>, +c: V.Part, -r: Bool, x: H.Whys(H.Kept(i, w, At(i, w, asked)), why),
  +e: {Bool.and(Bool.and(V.Index.fits(List.length(&2, Bk.Def, H.Kept(i, w, At(i, w, asked)))), H.Fits(i, w, At(i, w, asked))), r) == b : Bool}) -> H.Listed(i, V.Failed.hints.if(b, H.Chosen(i, w, At(i, w, asked)), why, c)):
  match b:
    case True{}:
      +f = V.Index.fits(List.length(&2, Bk.Def, H.Kept(i, w, At(i, w, asked))))
      H.part_said(i, w, At(i, w, asked), why, V.Part.s(c), closed_at(i, w, asked), K.and.r(f, H.Fits(i, w, At(i, w, asked)), K.and.l(Bool.and(f, H.Fits(i, w, At(i, w, asked))), r, e)), x)
    case False{}:
      Unit{}

def made_true(+i: S.Instance, +w: Terms(), +asked: Names(), +big: Bool, +why: List<&2, V.Why>, -sure: Bool, +ks: Names(), +c: V.Part, +open: Names(), x: H.Whys(H.Kept(i, w, At(i, w, asked)), why)) ->
  H.Listed(i, V.Failed.hints(V.Failed{Made(i, w, asked, big), why, sure}, ks, c, open)):
  +fit = Bool.and(V.Index.fits(List.length(&2, Bk.Def, H.Kept(i, w, At(i, w, asked)))), H.Fits(i, w, At(i, w, asked)))
  +r = V.Job.serves(Made(i, w, asked, big), ks, c, open)
  hints_if(Bool.and(fit, r), i, w, asked, why, c, r, x, {==})

# each hint that a question gets from a failed run is true, for all names ks and parts c
def failed_true(+i: S.Instance, +w: Terms(), f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), x: Sp.Failed.Ok(i, w, f)) -> H.Listed(i, V.Failed.hints(f, ks, c, open)):
  match f x:
    case V.Failed{V.Job{+asked, +p, +big, +choices, +fit}, +why, +sure} Sp.And{+ej, eh}:
      +e = Equal.trans(V.Job, V.Job{asked, p, big, choices, fit}, V.Job.of(asked, big, i, Sp.Book.index(i, w)), Made(i, w, asked, big), ej, job_is(i, w, asked, big))
      %Equal.sym(V.Job, V.Job{asked, p, big, choices, fit}, Made(i, w, asked, big), e) : H.Listed(i, V.Failed.hints(V.Failed{_, why, sure}, ks, c, open))
      made_true(i, w, asked, big, why, sure, ks, c, open, whys_of(i, w, asked, big, why, sure, (%e : {V.Job.heard(_, Filled(i, w)) == V.Heard{why, sure} : V.Heard}; eh)))

def said_true(fs: List<&2, V.Failed>, +i: S.Instance, +w: Terms(), +ks: Names(), +c: V.Part, +open: Names(), x: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f))) -> H.Listed(i, V.Fails.said(fs, ks, c, open)):
  match fs x:
    case Nil{} _:
      Unit{}
    case Con{+f, +rest} Sp.And{a, b}:
      H.append_all(V.Failed.hints(f, ks, c, open), i, V.Fails.said(rest, ks, c, open), failed_true(i, w, f, ks, c, open, a), said_true(rest, i, w, ks, c, open, b))

def book_bad(i: S.Instance) -> H.Listed(i, V.Hints.bad(Old.Instance.book(i), H.Known(Old.Instance.book(i)))):
  match i:
    case S.Instance{+book, +open}:
      H.bad_all(book, Nil{}, open)

# the hints of the failed runs, and the missing and doubled names: what Names.hints puts after the asked name
def after_true(+i: S.Instance, +w: Terms(), +fs: List<&2, V.Failed>, +ks: Names(), +c: V.Part, +open: Names(), x: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f))) ->
  H.Listed(i, List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), V.Hints.within(V.Hints.bad(Old.Instance.book(i), H.Known(Old.Instance.book(i))), V.Part.s(c)))):
  +bad = V.Hints.bad(Old.Instance.book(i), H.Known(Old.Instance.book(i)))
  H.append_all(V.Fails.hints(fs, ks, c, open), i, V.Hints.within(bad, V.Part.s(c)), H.once_all(V.Fails.said(fs, ks, c, open), i, Nm.Trie.empty{}, said_true(fs, i, w, ks, c, open, x)), H.within_all(bad, i, V.Part.s(c), book_bad(i)))
