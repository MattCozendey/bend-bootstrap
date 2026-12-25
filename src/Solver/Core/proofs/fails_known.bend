import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./solver_every.bend as Ev
import ./solver_hints.bend as H
import ./solver_part.bend as Pt
import ./run_clear.bend as Cr
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_stay.bend as St
import ./edit_fails.bend as Fa

# What failed runs prove, as parts
# ================================
#
# When a failed run clears a question, the parts that the edit makes of the failed runs have all that it asks for. So a
# found rests on good parts only.

def Defs() -> Data:
  List<&2, Bk.Def>

def job_p(i: S.Instance, +asked: R.Names(), +step: Nat, +p: V.Part, +ds: Defs()) -> {V.Job.p(V.Job.with(asked, step, p, ds, i)) == p : V.Part}:
  match i:
    case S.Instance{+book, +open}:
      {==}

# the part of a job is the one of the names that it was asked for
def job_part(+i: S.Instance, +w: List<&2, Bk.Term>, +asked: R.Names(), -p: V.Part, +step: Nat, -ch: List<&2, Sl.Choice>, -fit: Bool, e: Sp.Job.Ok(i, w, V.Job{asked, p, step, ch, fit})) -> {p == V.Names.part(asked, Sp.Book.index(i, w)) : V.Part}:
  +x = Sp.Book.index(i, w)
  Equal.trans(V.Part, p, V.Job.p(V.Job.of(asked, step, i, x)), V.Names.part(asked, x),
    Equal.cong(V.Job, V.Part, j => V.Job.p(j), V.Job{asked, p, step, ch, fit}, V.Job.of(asked, step, i, x), e),
    job_p(i, asked, step, V.Names.part(asked, x), V.Part.book(V.Names.part(asked, x), Y.Index.ds(x))))

# the part of each run that failed is marked
def fails_marked(fs: List<&2, V.Failed>, +i: S.Instance, +w: List<&2, Bk.Term>, ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f))) -> Sp.Every(V.Failed, fs, Fa.Marked):
  match fs ok:
    case Nil{} _:
      Unit{}
    case Con{V.Failed{V.Job{+asked, +p, +step, +ch, +fit}, why, sure}, +rest} Sp.And{Sp.And{e, _}, b}:
      Sp.And{
        (%Equal.sym(V.Part, p, V.Names.part(asked, Sp.Book.index(i, w)), job_part(i, w, asked, p, step, ch, fit, e)) : Sp.Part.Marked(_)
          Pt.marked(D.Instance.fill(i, w), asked)),
        fails_marked(rest, i, w, b)}

# The names of a cleared question
# -------------------------------

def why_apart_step(b: Bool, +n: R.Name(), +j: R.Name(), +s: Nm.Trie<Bool>, eb: {Sd.Name.is_eq(n, j) == b : Bool}, hj: {Y.Marks.has(j, s) == True{} : Bool}, hn: {Y.Marks.has(n, s) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Cr.yes_no({True{} == False{} : Bool}, Y.Marks.has(n, s), (%Equal.sym(R.Name(), n, j, Np.name.eq(n, j, eb)) : {Y.Marks.has(_, s) == True{} : Bool}; hj), hn)
    case False{}:
      {==}

# a name of s is not one of the refused ones
def why_apart(why: List<&2, V.Why>, +j: R.Name(), +s: Nm.Trie<Bool>, +hj: {Y.Marks.has(j, s) == True{} : Bool}, +m: Cr.Not(V.Whys.meet(why, s))) -> {Y.Marks.has(j, V.Whys.marks(why)) == False{} : Bool}:
  match why:
    case Nil{}:
      Ck.marks_empty(j)
    case Con{V.Why{_, +n, _}, +rest}:
      %Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(n, V.Whys.marks(rest))), Bool.or(Sd.Name.is_eq(n, j), Y.Marks.has(j, V.Whys.marks(rest))), Lf.put_is(n, V.Whys.marks(rest), j)) : {_ == False{} : Bool}
      R.or_no(Sd.Name.is_eq(n, j), Y.Marks.has(j, V.Whys.marks(rest)), why_apart_step(Sd.Name.is_eq(n, j), n, j, s, {==}, hj, R.or_l(Y.Marks.has(n, s), V.Whys.meet(rest, s), m)),
        why_apart(rest, j, s, hj, R.or_r(Y.Marks.has(n, s), V.Whys.meet(rest, s), m)))

def all_apart(xs: R.Names(), +why: List<&2, V.Why>, +cs: R.Names(), +h: {Th.Names.within(xs, cs) == True{} : Bool}, +m: Cr.Not(V.Whys.meet(why, V.Marks.of(cs)))) -> R.Apart(xs, V.Whys.marks(why)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +more}:
      Sp.And{why_apart(why, j, V.Marks.of(cs), St.in_part(cs, j, K.and.l(Th.Names.has(cs, j), Th.Names.within(more, cs), h)), m), all_apart(more, why, cs, K.and.r(Th.Names.has(cs, j), Th.Names.within(more, cs), h), m)}

def piece_closed(+f: Defs(), +cs: R.Names(), x: Sp.Piece<cs, D.Defs.keep(f, cs)>) -> St.Closed(f, cs):
  match x:
    case Sp.Piece{+bs, _, eq, c}:
      %Equal.sym(Defs(), D.Defs.keep(f, cs), D.Defs.keep(bs, cs), eq) : {Sl.Defs.within(_, cs) == True{} : Bool}
      c

def names_in(js: R.Names(), +ps: R.Names(), h: {Y.Names.in(js, V.Marks.of(ps)) == True{} : Bool}) -> {Th.Names.within(js, ps) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      +h2 = h
      K.and.i(Th.Names.has(ps, j), Th.Names.within(more, ps),
        (%Ck.marks(ps, j) : {_ == True{} : Bool}; K.and.l(Y.Marks.has(j, V.Marks.of(ps)), Y.Names.in(more, V.Marks.of(ps)), h2)),
        names_in(more, ps, K.and.r(Y.Marks.has(j, V.Marks.of(ps)), Y.Names.in(more, V.Marks.of(ps)), h2)))

# One failed run
# --------------

def Jb(+f: Defs(), +asked: R.Names(), step: Nat, ch: List<&2, Sl.Choice>, fit: Bool) -> V.Job:
  V.Job{asked, V.Part.of(Pt.C(f, asked)), step, ch, fit}

# js: the names of the question, which the book has. Each one stays in what is left of the run's part
def one_known(+i: S.Instance, +w: List<&2, Bk.Term>, +asked: R.Names(), +step: Nat, +ch: List<&2, Sl.Choice>, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, +js: R.Names(), +j: R.Name(), +hj: {Th.Names.has(js, j) == True{} : Bool},
  hb: {Th.Names.has(Sl.Defs.names(D.Instance.fill(i, w)), j) == True{} : Bool}, ok: Sp.Failed.Ok(i, w, V.Failed{Jb(D.Instance.fill(i, w), asked, step, ch, fit), why, sure}),
  +e: {V.Failed.clears(V.Failed{Jb(D.Instance.fill(i, w), asked, step, ch, fit), why, sure}, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js))) == True{} : Bool}) ->
  {Th.Names.has(E.Names.out(Pt.C(D.Instance.fill(i, w), asked), Lf.Out(D.Defs.keep(D.Instance.fill(i, w), Pt.C(D.Instance.fill(i, w), asked)), V.Whys.marks(why))), j) == True{} : Bool}:
  +f = D.Instance.fill(i, w)
  +cs = Pt.C(f, js)
  +ps = Pt.C(f, asked)
  +r = K.and.r(sure, Bool.and(Y.Names.in(js, V.Marks.of(ps)), Bool.not(V.Whys.meet(why, V.Marks.of(cs)))), e)
  +m = Cr.not_true(V.Whys.meet(why, V.Marks.of(cs)), K.and.r(Y.Names.in(js, V.Marks.of(ps)), Bool.not(V.Whys.meet(why, V.Marks.of(cs))), r))
  +hp = names_in(js, ps, K.and.l(Y.Names.in(js, V.Marks.of(ps)), Bool.not(V.Whys.meet(why, V.Marks.of(cs))), r))
  St.stays(f, ps, V.Whys.marks(why), cs, j,
    piece_closed(f, cs, Cr.failed_piece(i, w, V.Failed{Jb(f, asked, step, ch, fit), why, sure}, js, cs, {==}, Pt.inner(f, js, asked, hp), Pt.closed(f, js), ok, e)),
    all_apart(cs, why, cs, Pb.within_self(cs), m), Pt.asked(f, js, j, hj, hb), Cr.within_has(js, ps, j, hp, hj))

# All failed runs
# ---------------

def known_first(sure: Bool, +i: S.Instance, +w: List<&2, Bk.Term>, +asked: R.Names(), +step: Nat, +ch: List<&2, Sl.Choice>, +fit: Bool, +why: List<&2, V.Why>, +rest: List<&2, V.Failed>, +parts: List<&2, V.Part>, +j: R.Name(), hs: {sure == True{} : Bool},
  h: {Th.Names.has(E.Names.out(Pt.C(D.Instance.fill(i, w), asked), Lf.Out(D.Defs.keep(D.Instance.fill(i, w), Pt.C(D.Instance.fill(i, w), asked)), V.Whys.marks(why))), j) == True{} : Bool}) ->
  {V.Parts.has(E.Fails.parts(Con{V.Failed{Jb(D.Instance.fill(i, w), asked, step, ch, fit), why, sure}, rest}, D.Instance.fill(i, w), parts), j) == True{} : Bool}:
  match sure:
    case True{}:
      +f = D.Instance.fill(i, w)
      +ps = Pt.C(f, asked)
      %Equal.sym(Defs(), V.Defs.part(f, V.Marks.of(ps)), D.Defs.keep(f, ps), Ck.part_keep(f, ps)) : {V.Parts.has(E.Parts.put(E.Names.out(ps, Lf.Out(_, V.Whys.marks(why))), E.Fails.parts(rest, f, parts)), j) == True{} : Bool}
      St.put_new(E.Names.out(ps, Lf.Out(D.Defs.keep(f, ps), V.Whys.marks(why))), E.Fails.parts(rest, f, parts), j, h)
    case False{}:
      K.ff({V.Parts.has(E.Fails.parts(rest, D.Instance.fill(i, w), parts), j) == True{} : Bool}, hs)

def known_old(f: V.Failed, +ds: Defs(), +rest: List<&2, V.Failed>, +parts: List<&2, V.Part>, +j: R.Name(), h: {V.Parts.has(E.Fails.parts(rest, ds, parts), j) == True{} : Bool}) -> {V.Parts.has(E.Fails.parts(Con{f, rest}, ds, parts), j) == True{} : Bool}:
  match f:
    case V.Failed{V.Job{_, V.Part{+ks, +s}, _, _, _}, +why, True{}}:
      St.put_old(E.Names.out(ks, Lf.Out(V.Defs.part(ds, s), V.Whys.marks(why))), E.Fails.parts(rest, ds, parts), j, h)
    case V.Failed{V.Job{_, V.Part{ks, s}, _, _, _}, why, False{}}:
      h

def known_if(b: Bool, +i: S.Instance, +w: List<&2, Bk.Term>, +asked: R.Names(), +step: Nat, +ch: List<&2, Sl.Choice>, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, +rest: List<&2, V.Failed>, +parts: List<&2, V.Part>, +js: R.Names(), +j: R.Name(), +hj: {Th.Names.has(js, j) == True{} : Bool},
  hb: {Th.Names.has(Sl.Defs.names(D.Instance.fill(i, w)), j) == True{} : Bool}, ok: Sp.Failed.Ok(i, w, V.Failed{Jb(D.Instance.fill(i, w), asked, step, ch, fit), why, sure}),
  +eb: {V.Failed.clears(V.Failed{Jb(D.Instance.fill(i, w), asked, step, ch, fit), why, sure}, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js))) == b : Bool},
  h: {Bool.or(b, V.Fails.clear(rest, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js)))) == True{} : Bool},
  go: {V.Fails.clear(rest, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js))) == True{} : Bool} -> {V.Parts.has(E.Fails.parts(rest, D.Instance.fill(i, w), parts), j) == True{} : Bool}) ->
  {V.Parts.has(E.Fails.parts(Con{V.Failed{Jb(D.Instance.fill(i, w), asked, step, ch, fit), why, sure}, rest}, D.Instance.fill(i, w), parts), j) == True{} : Bool}:
  match b:
    case True{}:
      +f = D.Instance.fill(i, w)
      known_first(sure, i, w, asked, step, ch, fit, why, rest, parts, j, K.and.l(sure, Bool.and(Y.Names.in(js, V.Marks.of(Pt.C(f, asked))), Bool.not(V.Whys.meet(why, V.Marks.of(Pt.C(f, js))))), eb),
        one_known(i, w, asked, step, ch, fit, why, sure, js, j, hj, hb, ok, eb))
    case False{}:
      known_old(V.Failed{Jb(D.Instance.fill(i, w), asked, step, ch, fit), why, sure}, D.Instance.fill(i, w), rest, parts, j, go(h))

def known(fs: List<&2, V.Failed>, +i: S.Instance, +w: List<&2, Bk.Term>, +parts: List<&2, V.Part>, +js: R.Names(), +j: R.Name(), +hj: {Th.Names.has(js, j) == True{} : Bool}, +hb: {Th.Names.has(Sl.Defs.names(D.Instance.fill(i, w)), j) == True{} : Bool},
  ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f)), h: {V.Fails.clear(fs, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js))) == True{} : Bool}) -> {V.Parts.has(E.Fails.parts(fs, D.Instance.fill(i, w), parts), j) == True{} : Bool}:
  match fs ok:
    case Nil{} _:
      K.ff({V.Parts.has(parts, j) == True{} : Bool}, h)
    case Con{V.Failed{V.Job{+asked, +p, +step, +ch, +fit}, +why, +sure}, +rest} Sp.And{a0, b}:
      +f = D.Instance.fill(i, w)
      +a : Sp.Failed.Ok(i, w, V.Failed{V.Job{asked, p, step, ch, fit}, why, sure}) = a0
      +ep : {p == V.Part.of(Pt.C(f, asked)) : V.Part} = Equal.trans(V.Part, p, Pt.P(f, asked), V.Part.of(Pt.C(f, asked)), job_part(i, w, asked, p, step, ch, fit, Ev.And.l(Sp.Job.Ok(i, w, V.Job{asked, p, step, ch, fit}), {V.Job.heard(V.Job{asked, p, step, ch, fit}, f) == V.Heard{why, sure} : V.Heard}, a)), Pt.part_is(f, asked))
      %Equal.sym(V.Part, p, V.Part.of(Pt.C(f, asked)), ep) : {V.Parts.has(E.Fails.parts(Con{V.Failed{V.Job{asked, _, step, ch, fit}, why, sure}, rest}, f, parts), j) == True{} : Bool}
      known_if(V.Failed.clears(V.Failed{Jb(f, asked, step, ch, fit), why, sure}, js, V.Part.of(Pt.C(f, js))), i, w, asked, step, ch, fit, why, sure, rest, parts, js, j, hj, hb,
        (%ep : Sp.Failed.Ok(i, w, V.Failed{V.Job{asked, _, step, ch, fit}, why, sure}); a), {==},
        (%ep : {Bool.or(V.Failed.clears(V.Failed{V.Job{asked, _, step, ch, fit}, why, sure}, js, V.Part.of(Pt.C(f, js))), V.Fails.clear(rest, js, V.Part.of(Pt.C(f, js)))) == True{} : Bool}; h),
        x => known(rest, i, w, parts, js, j, hj, hb, b, x))

# All that is proven in a world
# -----------------------------

def fails_old(fs: List<&2, V.Failed>, +ds: Defs(), +parts: List<&2, V.Part>, +j: R.Name(), h: {V.Parts.has(parts, j) == True{} : Bool}) -> {V.Parts.has(E.Fails.parts(fs, ds, parts), j) == True{} : Bool}:
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      known_old(f, ds, rest, parts, j, fails_old(rest, ds, parts, j, h))

def all_old(js: R.Names(), +fs: List<&2, V.Failed>, +ds: Defs(), +parts: List<&2, V.Part>, +h: {V.Parts.all(js, parts) == True{} : Bool}) -> {V.Parts.all(js, E.Fails.parts(fs, ds, parts)) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(V.Parts.has(E.Fails.parts(fs, ds, parts), j), V.Parts.all(more, E.Fails.parts(fs, ds, parts)), fails_old(fs, ds, parts, j, K.and.l(V.Parts.has(parts, j), V.Parts.all(more, parts), h)),
        all_old(more, fs, ds, parts, K.and.r(V.Parts.has(parts, j), V.Parts.all(more, parts), h)))

def Clear(+i: S.Instance, +w: List<&2, Bk.Term>, fs: List<&2, V.Failed>, +js: R.Names()) -> Data:
  {V.Fails.clear(fs, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js))) == True{} : Bool}

def all_new(xs: R.Names(), +i: S.Instance, +w: List<&2, Bk.Term>, +fs: List<&2, V.Failed>, +parts: List<&2, V.Part>, +js: R.Names(), +hx: {Th.Names.within(xs, js) == True{} : Bool}, +hb: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool},
  +ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f)), +h: Clear(i, w, fs, js)) -> {V.Parts.all(xs, E.Fails.parts(fs, D.Instance.fill(i, w), parts)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      +f = D.Instance.fill(i, w)
      +hj = K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), hx)
      K.and.i(V.Parts.has(E.Fails.parts(fs, f, parts), j), V.Parts.all(more, E.Fails.parts(fs, f, parts)),
        known(fs, i, w, parts, js, j, hj, Cr.within_has(js, Sl.Defs.names(f), j, hb, hj), ok, h),
        all_new(more, i, w, fs, parts, js, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), hx), hb, ok, h))

def has_if(b: Bool, +i: S.Instance, +w: List<&2, Bk.Term>, +fs: List<&2, V.Failed>, +parts: List<&2, V.Part>, +js: R.Names(), +hb: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f)),
  eb: {V.Parts.all(js, parts) == b : Bool}, h: {Bool.or(b, V.Fails.clear(fs, js, V.Part.of(Pt.C(D.Instance.fill(i, w), js)))) == True{} : Bool}) -> {V.Parts.all(js, E.Fails.parts(fs, D.Instance.fill(i, w), parts)) == True{} : Bool}:
  match b:
    case True{}:
      all_old(js, fs, D.Instance.fill(i, w), parts, eb)
    case False{}:
      all_new(js, i, w, fs, parts, js, Pb.within_self(js), hb, ok, h)

# the names that are proven in the world are in good parts
def in_parts(+i: S.Instance, +w: List<&2, Bk.Term>, +x: Y.Index, +parts: List<&2, V.Part>, +fs: List<&2, V.Failed>, -runs: List<&2, V.Run>, +js: R.Names(), hb: {Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w))) == True{} : Bool}, ok: Sp.Tried.Of<i, w, x, parts, fs, runs>,
  h: {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, x))) == True{} : Bool}) -> {V.Parts.all(js, E.Fails.parts(fs, D.Instance.fill(i, w), parts)) == True{} : Bool}:
  match ok:
    case Sp.Tried.Of{_, ex, _, ok2, _}:
      +f = D.Instance.fill(i, w)
      has_if(V.Parts.all(js, parts), i, w, fs, parts, js, hb, ok2, {==},
        (%Pt.part_is(f, js) : {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, _)) == True{} : Bool}
          %ex : {Bool.or(V.Parts.all(js, parts), V.Fails.clear(fs, js, V.Names.part(js, _))) == True{} : Bool}
          h))

def names_filled(i: S.Instance, +w: List<&2, Bk.Term>) -> {Sl.Defs.names(D.Instance.fill(i, w)) == Sl.Defs.names(Old.Instance.book(i)) : R.Names()}:
  match i:
    case S.Instance{+ds, +open}:
      H.fill_names(ds, open, w)
