import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_part.bend as Pt
import ./run_clear.bend as Cr
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_stay.bend as St
import ./edit_fails.bend as Fa
import ./part_known.bend as Pk
import ../shelf.bend as Sh
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./solver_reach.bend as Sol
import ./solver_rest.bend as Sol2
import ./solver_parts.bend as Sol3
import ./terms.bend as Te

# What failed runs prove, as parts
# ================================
#
# When a failed run clears a question, the parts that the edit makes of the failed runs have all that it asks for. So a
# found rests on good parts only.

def Defs() -> Data:
  List<&2, Bk.Def>

# a name of s is not one of the refused ones
def why_apart(why: List<&2, V.Why>, +j: R.Name(), +s: Nm.Trie<Bool>, +hj: K.Yes(Y.Marks.has(j, s)), +m: K.No(V.Whys.meet(why, s))) -> K.No(Y.Marks.has(j, V.Whys.marks(why))):
  match why:
    case Nil{}:
      Ck.marks_empty(j)
    case Con{V.Why{_, +n, _}, +rest}:
      +t1 = V.Whys.marks(rest)
      %Equal.sym(Bool, Y.Marks.has(j, Y.Marks.put(n, t1)), Bool.or(Sd.Name.is_eq(n, j), Y.Marks.has(j, t1)), Lf.put_is(n, t1, j)) : K.No(_)
      Bo.or.no(Sd.Name.is_eq(n, j), Y.Marks.has(j, t1), By.bool.of(Sd.Name.is_eq(n, j), b => K.No(b), eb => Cr.yes_no(K.No(True{}), Y.Marks.has(n, s), (%Equal.sym(R.Name(), n, j, Np.name.eq(n, j, eb)) : K.Yes(Y.Marks.has(_, s)); hj), K.or.l(Y.Marks.has(n, s), V.Whys.meet(rest, s), m)), eb => {==}), why_apart(rest, j, s, hj, K.or.r(Y.Marks.has(n, s), V.Whys.meet(rest, s), m)))

def all_apart(xs: R.Names(), +why: List<&2, V.Why>, +cs: R.Names(), +h: K.Yes(Th.Names.within(xs, cs)), +m: K.No(V.Whys.meet(why, V.Marks.of(cs)))) -> R.Apart(xs, V.Whys.marks(why)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +more}:
      Sp.And{why_apart(why, j, V.Marks.of(cs), St.in_part(cs, j, K.and.l(Th.Names.has(cs, j), Th.Names.within(more, cs), h)), m), all_apart(more, why, cs, K.and.r(Th.Names.has(cs, j), Th.Names.within(more, cs), h), m)}

def names_in(js: R.Names(), +ps: R.Names(), h: K.Yes(Y.Names.in(js, V.Marks.of(ps)))) -> K.Yes(Th.Names.within(js, ps)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      +h2 = h
      K.and.i(Th.Names.has(ps, j), Th.Names.within(more, ps),
        (%Ck.marks(ps, j) : K.Yes(_); K.and.l(Y.Marks.has(j, V.Marks.of(ps)), Y.Names.in(more, V.Marks.of(ps)), h2)),
        names_in(more, ps, K.and.r(Y.Marks.has(j, V.Marks.of(ps)), Y.Names.in(more, V.Marks.of(ps)), h2)))

# One failed run
# --------------
#
# x: the shelf of the filled book ds

def Jb(+x: Sh.Shelf, +asked: R.Names(), old: V.Part, step: Nat, ch: List<&2, Sl.Choice>, fit: Bool) -> V.Job:
  V.Job{asked, V.Part.of(Pt.C(x, asked)), old, step, ch, fit}

# the part of a job is the one of the names that it was asked for
def job_part(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: R.Names(), -p: V.Part, +old: V.Part, +step: Nat, -ch: List<&2, Sl.Choice>, -fit: Bool, e: Sp.Job.Ok(i, w, x, V.Job{asked, p, old, step, ch, fit})) -> {p == V.Part.of(Pt.C(x, asked)) : V.Part}:
  match e:
    case Sp.And{ej, _}:
      %Pt.part_is(x, D.Instance.fill(i, w), sf, asked) : {p == _ : V.Part}
      %ej : {Fa.Job.p(V.Job{asked, p, old, step, ch, fit}) == Fa.Job.p(_) : V.Part}
      {==}

# e: the run clears the names js
def Clears(+x: Sh.Shelf, +asked: R.Names(), old: V.Part, step: Nat, ch: List<&2, Sl.Choice>, fit: Bool, why: List<&2, V.Why>, sure: Bool, +js: R.Names()) -> Bool:
  V.Failed.clears(V.Failed{Jb(x, asked, old, step, ch, fit), why, sure}, js, V.Part.of(Pt.C(x, js)))

def clears_in(+x: Sh.Shelf, +asked: R.Names(), +old: V.Part, +step: Nat, +ch: List<&2, Sl.Choice>, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, +js: R.Names(), +e: K.Yes(Clears(x, asked, old, step, ch, fit, why, sure, js))) -> K.Yes(Th.Names.within(js, Pt.C(x, asked))):
  +t2 = Y.Names.in(js, V.Marks.of(Pt.C(x, asked)))
  -t1 = Bool.not(V.Whys.meet(why, V.Marks.of(Pt.C(x, js))))
  names_in(js, Pt.C(x, asked), K.and.l(t2, t1, K.and.r(sure, Bool.and(t2, t1), e)))

# then these and all that they rest on are a piece
def one_piece(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: R.Names(), +old: V.Part, +step: Nat, +ch: List<&2, Sl.Choice>, +fit: Bool, +why: List<&2, V.Why>, +sure: Bool, +js: R.Names(),
  ok: Sp.Failed.Ok(i, w, x, V.Failed{Jb(x, asked, old, step, ch, fit), why, sure}), +e: K.Yes(Clears(x, asked, old, step, ch, fit, why, sure, js))) -> Sp.Piece<Pt.C(x, js), D.Defs.keep(D.Instance.fill(i, w), Pt.C(x, js))>:
  +ds = D.Instance.fill(i, w)
  Cr.failed_piece(i, w, x, V.Failed{Jb(x, asked, old, step, ch, fit), why, sure}, js, Pt.C(x, js), (%Pt.part_is(x, ds, sf, asked) : {V.Part.book(_, x) == D.Defs.keep(ds, Pt.C(x, asked)) : Defs()}; Pt.book_is(x, ds, sf, asked)),
    Sol.in_two(Pt.C(x, js), Sol2.Of(ds, js), Pt.C(x, asked), Pt.less(x, ds, sf, js), Sol3.closed_less(ds, js, Pt.C(x, asked), Pt.closed(x, ds, sf, asked), Sol3.cover_sub(js, Pt.C(x, asked), Sl.Defs.names(ds), clears_in(x, asked, old, step, ch, fit, why, sure, js, e)))), Pt.closed(x, ds, sf, js), ok, e)

def known_old(f: V.Failed, +ds: Defs(), +rest: List<&2, V.Failed>, +parts: List<&2, V.Part>, +j: R.Name(), h: K.Yes(V.Parts.has(E.Fails.parts(rest, ds, parts), j))) -> K.Yes(V.Parts.has(E.Fails.parts(Con{f, rest}, ds, parts), j)):
  match f:
    case V.Failed{V.Job{_, V.Part{+ks, +s}, _, _, _, _}, +why, True{}}:
      St.put_old(E.Names.out(ks, Lf.Out(Sh.Defs.part(ds, s), V.Whys.marks(why))), E.Fails.parts(rest, ds, parts), j, h)
    case V.Failed{V.Job{_, V.Part{_, _}, _, _, _, _}, _, False{}}:
      h

def known(fs: List<&2, V.Failed>, +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +parts: List<&2, V.Part>, +js: R.Names(), +j: R.Name(), +hj: K.Yes(Th.Names.has(js, j)), +hb: K.Yes(Th.Names.has(Sl.Defs.names(D.Instance.fill(i, w)), j)),
  ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), h: K.Yes(V.Fails.clear(fs, js, V.Part.of(Pt.C(x, js))))) -> K.Yes(V.Parts.has(E.Fails.parts(fs, D.Instance.fill(i, w), parts), j)):
  match fs ok:
    case Nil{} _:
      K.ff(K.Yes(V.Parts.has(parts, j)), h)
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +ch, +fit}, +why, +sure}, +rest} Sp.And{Sp.And{+a, a2}, b}:
      -t5 = V.Fails.clear(rest, js, V.Part.of(Pt.C(x, js)))
      +t3 = Jb(x, asked, old, step, ch, fit)
      +t1 = D.Instance.fill(i, w)
      +t4 = E.Fails.parts(rest, t1, parts)
      +f = t1
      +ep = job_part(i, w, x, sf, asked, p, old, step, ch, fit, a)
      %Equal.sym(V.Part, p, V.Part.of(Pt.C(x, asked)), ep) : K.Yes(V.Parts.has(E.Fails.parts(Con{V.Failed{V.Job{asked, _, old, step, ch, fit}, why, sure}, rest}, f, parts), j))
      By.bool.of(Clears(x, asked, old, step, ch, fit, why, sure, js), b2 => @h3: K.Yes(Bool.or(b2, t5)) -> K.Yes(V.Parts.has(E.Fails.parts(Con{V.Failed{t3, why, sure}, rest}, t1, parts), j)), +eb => h3 => By.bool(sure, sure2 => @hs: K.Yes(sure2) -> K.Yes(V.Parts.has(E.Fails.parts(Con{V.Failed{t3, why, sure2}, rest}, t1, parts), j)), hs => (+ps = Pt.C(x, asked); %Equal.sym(Defs(), Sh.Defs.part(t1, V.Marks.of(ps)), Te.keep.fill(i, w, ps), Ck.part_keep(t1, ps)) : K.Yes(V.Parts.has(E.Parts.put(E.Names.out(ps, Lf.Out(_, V.Whys.marks(why))), t4), j)); St.put_new(E.Names.out(ps, Lf.Out(Te.keep.fill(i, w, ps), V.Whys.marks(why))), t4, j, (+ds = t1; +cs = Pt.C(x, js); +t2 = V.Whys.meet(why, V.Marks.of(cs)); +ps2 = Pt.C(x, asked); +m = K.not_has(t2, K.and.r(Y.Names.in(js, V.Marks.of(ps2)), Bool.not(t2), K.and.r(sure, Bool.and(Y.Names.in(js, V.Marks.of(ps2)), Bool.not(t2)), eb))); St.stays(ds, ps2, V.Whys.marks(why), cs, j, {\{Sp.Piece: c => _ => c; \{}} : @x2: Sp.Piece<cs, D.Defs.keep(ds, cs)> -> St.Closed(ds, cs)}(one_piece(i, w, x, sf, asked, old, step, ch, fit, why, sure, js, (%ep : Sp.Failed.Ok(i, w, x, V.Failed{V.Job{asked, _, old, step, ch, fit}, why, sure}); Sp.And{a, a2}), eb)), all_apart(cs, why, cs, Pb.within_self(cs), m), Pt.asked(x, ds, sf, js, j, hj, hb), Pk.within_has(js, ps2, j, clears_in(x, asked, old, step, ch, fit, why, sure, js, eb), hj))))), hs => K.ff(K.Yes(V.Parts.has(t4, j)), hs))(K.and.l(sure, Bool.and(Y.Names.in(js, V.Marks.of(Pt.C(x, asked))), Bool.not(V.Whys.meet(why, V.Marks.of(Pt.C(x, js))))), eb)), eb => h3 => known_old(V.Failed{t3, why, sure}, t1, rest, parts, j, known(rest, i, w, x, sf, parts, js, j, hj, hb, b, h3)))((%ep : K.Yes(Bool.or(V.Failed.clears(V.Failed{V.Job{asked, _, old, step, ch, fit}, why, sure}, js, V.Part.of(Pt.C(x, js))), t5)); h))

def clear_go(fs: List<&2, V.Failed>, +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +js: R.Names(), ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), h: K.Yes(V.Fails.clear(fs, js, V.Part.of(Pt.C(x, js))))) ->
  Sp.Piece<Pt.C(x, js), D.Defs.keep(D.Instance.fill(i, w), Pt.C(x, js))>:
  match fs ok:
    case Nil{} _:
      K.ff(Sp.Piece<Pt.C(x, js), D.Defs.keep(D.Instance.fill(i, w), Pt.C(x, js))>, h)
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +ch, +fit}, +why, +sure}, +rest} Sp.And{Sp.And{+a, a2}, b}:
      -t1 = V.Fails.clear(rest, js, V.Part.of(Pt.C(x, js)))
      +ep = job_part(i, w, x, sf, asked, p, old, step, ch, fit, a)
      By.bool.of(Clears(x, asked, old, step, ch, fit, why, sure, js), b2 => @h3: K.Yes(Bool.or(b2, t1)) -> Sp.Piece<Pt.C(x, js), D.Defs.keep(D.Instance.fill(i, w), Pt.C(x, js))>, eb => h3 => one_piece(i, w, x, sf, asked, old, step, ch, fit, why, sure, js, (%ep : Sp.Failed.Ok(i, w, x, V.Failed{V.Job{asked, _, old, step, ch, fit}, why, sure}); Sp.And{a, a2}), eb), eb => h3 => clear_go(rest, i, w, x, sf, js, b, h3))((%ep : K.Yes(Bool.or(V.Failed.clears(V.Failed{V.Job{asked, _, old, step, ch, fit}, why, sure}, js, V.Part.of(Pt.C(x, js))), t1)); h))

# All that is proven in a world
# -----------------------------

def fails_old(fs: List<&2, V.Failed>, +ds: Defs(), +parts: List<&2, V.Part>, +j: R.Name(), h: K.Yes(V.Parts.has(parts, j))) -> K.Yes(V.Parts.has(E.Fails.parts(fs, ds, parts), j)):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      known_old(f, ds, rest, parts, j, fails_old(rest, ds, parts, j, h))

def all_old(js: R.Names(), +fs: List<&2, V.Failed>, +ds: Defs(), +parts: List<&2, V.Part>, +h: K.Yes(V.Parts.all(js, parts))) -> K.Yes(V.Parts.all(js, E.Fails.parts(fs, ds, parts))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(V.Parts.has(E.Fails.parts(fs, ds, parts), j), V.Parts.all(more, E.Fails.parts(fs, ds, parts)), fails_old(fs, ds, parts, j, K.and.l(V.Parts.has(parts, j), V.Parts.all(more, parts), h)),
        all_old(more, fs, ds, parts, K.and.r(V.Parts.has(parts, j), V.Parts.all(more, parts), h)))

def all_new(xs: R.Names(), +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +fs: List<&2, V.Failed>, +parts: List<&2, V.Part>, +js: R.Names(), +hx: K.Yes(Th.Names.within(xs, js)), +hb: K.Yes(Th.Names.within(js, Sl.Defs.names(D.Instance.fill(i, w)))),
  +ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), +h: K.Yes(V.Fails.clear(fs, js, V.Part.of(Pt.C(x, js))))) -> K.Yes(V.Parts.all(xs, E.Fails.parts(fs, D.Instance.fill(i, w), parts))):
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      +f = D.Instance.fill(i, w)
      +hj = K.and.l(Th.Names.has(js, j), Th.Names.within(more, js), hx)
      K.and.i(V.Parts.has(E.Fails.parts(fs, f, parts), j), V.Parts.all(more, E.Fails.parts(fs, f, parts)),
        known(fs, i, w, x, sf, parts, js, j, hj, Pk.within_has(js, Sl.Defs.names(f), j, hb, hj), ok, h),
        all_new(more, i, w, x, sf, fs, parts, js, K.and.r(Th.Names.has(js, j), Th.Names.within(more, js), hx), hb, ok, h))

def names_filled(i: D.Instance, +w: List<&2, Bk.Term>) -> {Sl.Defs.names(D.Instance.fill(i, w)) == Sl.Defs.names(Sl.Instance.book(i)) : R.Names()}:
  match i:
    case D.Instance{+ds, +open}:
      H.fill_names(ds, open, w)
