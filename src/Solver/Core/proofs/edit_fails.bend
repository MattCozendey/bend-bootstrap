import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ../shelf.bend as Sh
import ../../../Theory/proofs/part_book.bend as Pb
import ./solver_closed.bend as Cl
import ./solver_part.bend as Pt
import ./part_proof.bend as Pp
import ./part_piece.bend as Pi
import ./solver_check.bend as Ck
import ./solver_every.bend as Ev
import ./solver_run.bend as Ru
import ./run_clear.bend as Cr
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ./edit_less.bend as Le

# The parts that the edit makes of failed runs
# ============================================
#
# ks: the names of the run's part. why: the defs that the core refused. What does not go with these defs is a piece.

def Defs() -> Data:
  List<&2, Bk.Def>

def Whys() -> Data:
  List<&2, V.Why>

# the names that go with the refused ones
def Out(+f: Defs(), +ks: R.Names(), why: Whys()) -> Lf.Gone():
  Lf.Out(D.Defs.keep(f, ks), V.Whys.marks(why))

def Left(+f: Defs(), +ks: R.Names(), why: Whys()) -> R.Names():
  E.Names.out(ks, Out(f, ks, why))

# No refused def is left
# ----------------------

def Why.k(w: V.Why) -> R.Name():
  match w:
    case V.Why{_, k, _}:
      k

def gone_not(-ks: R.Names(), -gone: Lf.Gone(), -n: R.Name(), h: Lf.In(gone, n), x: Le.Stays<ks, gone, n>) -> Empty:
  Cr.yes_no(Empty, Y.Marks.has(n, gone), h, Le.stays_not(ks, gone, n, x))

def why_step(b: Bool, +n: R.Name(), +cs: R.Names(), eb: {Y.Marks.has(n, V.Marks.of(cs)) == b : Bool}, go: {Th.Names.has(cs, n) == True{} : Bool} -> Empty) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, go((%Ck.marks(cs, n) : {_ == True{} : Bool}; eb)))
    case False{}:
      {==}

def none_left(why: Whys(), +ks: R.Names(), +gone: Lf.Gone(), +h: Sp.Every(V.Why, why, w => Lf.In(gone, Why.k(w)))) -> Cr.Not(V.Whys.meet(why, V.Marks.of(E.Names.out(ks, gone)))):
  match why h:
    case Nil{} _:
      {==}
    case Con{V.Why{_, +n, _}, +rest} Sp.And{a, b}:
      R.or_no(Y.Marks.has(n, V.Marks.of(E.Names.out(ks, gone))), V.Whys.meet(rest, V.Marks.of(E.Names.out(ks, gone))),
        why_step(Y.Marks.has(n, V.Marks.of(E.Names.out(ks, gone))), n, E.Names.out(ks, gone), {==}, x => gone_not(ks, gone, n, a, Le.out_in(ks, gone, n, x))),
        none_left(rest, ks, gone, b))

def marks_more(why: Whys(), +n: R.Name(), -g: Lf.Gone(), +gone: Lf.Gone(), h: Sp.Every(V.Why, why, w => Lf.In(gone, Why.k(w)))) -> Sp.Every(V.Why, why, w => Lf.In(Y.Marks.put(n, gone), Why.k(w))):
  match why h:
    case Nil{} _:
      Unit{}
    case Con{V.Why{_, +k, _}, +rest} Sp.And{a, b}:
      Sp.And{Lf.in_put(n, gone, k, a), marks_more(rest, n, g, gone, b)}

def marks_all(why: Whys()) -> Sp.Every(V.Why, why, w => Lf.In(V.Whys.marks(why), Why.k(w))):
  match why:
    case Nil{}:
      Unit{}
    case Con{V.Why{_, +n, _}, +rest}:
      Sp.And{Lf.in_new(n, V.Whys.marks(rest)), marks_more(rest, n, V.Whys.marks(rest), V.Whys.marks(rest), marks_all(rest))}

def all_out(why: Whys(), +ds: Defs(), +g: Lf.Gone(), h: Sp.Every(V.Why, why, w => Lf.In(g, Why.k(w)))) -> Sp.Every(V.Why, why, w => Lf.In(Lf.Out(ds, g), Why.k(w))):
  match why h:
    case Nil{} _:
      Unit{}
    case Con{V.Why{_, +n, _}, +rest} Sp.And{a, b}:
      Sp.And{Lf.out_has(ds, g, n, a), all_out(rest, ds, g, b)}

# What is left names only what is left
# ------------------------------------
#
# hr: the defs of the part name only names of the part, and names that no def has

def tail_rests(+ds: Defs(), +ks: R.Names(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +h: Cr.Rests(ds, ks, Con{Bk.Def{k, T, v, o}, a})) -> Cr.Rests(ds, ks, a):
  +s = V.Marks.of(ks)
  +n = V.Names.of(Sl.Defs.names(ds))
  K.and.r(Cl.Term.closed(v, s, n), Cl.Defs.closed(a, s, n), K.and.r(Cl.Term.closed(T, s, n), Bool.and(Cl.Term.closed(v, s, n), Cl.Defs.closed(a, s, n)), h))

def pair_in(+ds: Defs(), +ks: R.Names(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +a: Defs(), +h: Cr.Rests(ds, ks, Con{Bk.Def{k, T, v, o}, a}), w: Sp.And<R.Within(T, Sl.Defs.names(ds)), R.Within(v, Sl.Defs.names(ds))>) -> Sp.And<R.Within(T, ks), R.Within(v, ks)>:
  match w:
    case Sp.And{wT, wv}:
      +s = V.Marks.of(ks)
      +n = V.Names.of(Sl.Defs.names(ds))
      Sp.And{Cr.both_within(T, ks, Sl.Defs.names(ds), wT, K.and.l(Cl.Term.closed(T, s, n), Bool.and(Cl.Term.closed(v, s, n), Cl.Defs.closed(a, s, n)), h)),
        Cr.both_within(v, ks, Sl.Defs.names(ds), wv, K.and.l(Cl.Term.closed(v, s, n), Cl.Defs.closed(a, s, n), K.and.r(Cl.Term.closed(T, s, n), Bool.and(Cl.Term.closed(v, s, n), Cl.Defs.closed(a, s, n)), h)))}

def left_step(b: Bool, m: Bool, +ds: Defs(), +ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +i: Nat, +a: Defs(), -r: Defs(), eb: {Th.Names.has(ks, k) == b : Bool}, em: {Th.Names.has(E.Names.out(ks, gone), k) == m : Bool},
  +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, kp: {Pb.kept(ds, i, ks) == b : Bool}, f: Cr.Fact.if(m, ds, ks, i), +hr: Cr.Rests(ds, ks, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a)),
  x: Sp.Every(Bk.Def, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a), d => Lf.Stay<gone, d, Lf.Clean(gone, d)>),
  go: Cr.Rests(ds, ks, a) -> Sp.Every(Bk.Def, a, d => Lf.Stay<gone, d, Lf.Clean(gone, d)>) -> {Sl.Defs.within(r, E.Names.out(ks, gone)) == True{} : Bool}) ->
  {Sl.Defs.within(D.Defs.keep.if(m, Bk.Def{k, T, v, o}, r), E.Names.out(ks, gone)) == True{} : Bool}:
  match b m x:
    case True{} True{} Sp.And{x, xs}:
      +w = pair_in(ds, ks, k, T, v, o, a, hr, Cr.fact_within(ds, ks, i, k, T, v, o, at, kp, f))
      Pi.three(Sl.Term.within(T, E.Names.out(ks, gone)), Sl.Term.within(v, E.Names.out(ks, gone)), Sl.Defs.within(r, E.Names.out(ks, gone)),
        Le.clean_pair(k, T, v, o, gone, ks, Le.stays_not(ks, gone, k, Le.out_in(ks, gone, k, em)), x, Ev.And.l(R.Within(T, ks), R.Within(v, ks), w), Ev.And.r(R.Within(T, ks), R.Within(v, ks), w)),
        go(tail_rests(ds, ks, k, T, v, o, a, hr), xs))
    case True{} False{} Sp.And{_, xs}:
      go(tail_rests(ds, ks, k, T, v, o, a, hr), xs)
    case False{} True{} _:
      K.ff({Sl.Defs.within(Con{Bk.Def{k, T, v, o}, r}, E.Names.out(ks, gone)) == True{} : Bool}, (%eb : {_ == True{} : Bool}; Le.out_kept(ks, gone, k, Le.out_in(ks, gone, k, em))))
    case False{} False{} x:
      go(hr, x)

def left_within(+ds: Defs(), rest: Defs(), +i: Nat, +ks: R.Names(), +gone: Lf.Gone(), +e: {Pa.drop(ds, i) == rest : Defs()}, fs: Cr.Facts(ds, ks, E.Names.out(ks, gone), i, rest), hr: Cr.Rests(ds, ks, D.Defs.keep(rest, ks)),
  x: Sp.Every(Bk.Def, D.Defs.keep(rest, ks), d => Lf.Stay<gone, d, Lf.Clean(gone, d)>)) -> {Sl.Defs.within(D.Defs.keep(rest, E.Names.out(ks, gone)), E.Names.out(ks, gone)) == True{} : Bool}:
  match rest fs:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, +fr}:
      left_step(Th.Names.has(ks, k), Th.Names.has(E.Names.out(ks, gone), k), ds, ks, gone, k, T, v, o, i, D.Defs.keep(r, ks), D.Defs.keep(r, E.Names.out(ks, gone)), {==}, {==}, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e),
        Pa.kept_drop(ds, i, ks, k, T, v, o, r, e), f, hr, x, h => y => left_within(ds, r, 1n+i, ks, gone, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), fr, h, y))

def out_less_if(m: Bool, +j: R.Name(), +a: R.Names(), +all: R.Names(), hj: {Th.Names.has(all, j) == True{} : Bool}, h: {Th.Names.within(a, all) == True{} : Bool}) -> {Th.Names.within(E.Names.out.if(m, j, a), all) == True{} : Bool}:
  match m:
    case True{}:
      h
    case False{}:
      K.and.i(Th.Names.has(all, j), Th.Names.within(a, all), hj, h)

def out_less(ks: R.Names(), +all: R.Names(), +gone: Lf.Gone(), +h: {Th.Names.within(ks, all) == True{} : Bool}) -> {Th.Names.within(E.Names.out(ks, gone), all) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      out_less_if(Y.Marks.has(j, gone), j, E.Names.out(more, gone), all, K.and.l(Th.Names.has(all, j), Th.Names.within(more, all), h), out_less(more, all, gone, K.and.r(Th.Names.has(all, j), Th.Names.within(more, all), h)))

# what a sure run leaves is a piece of the book
def left_piece(+ds: Defs(), +ks: R.Names(), +old: R.Names(), +why: Whys(), hr: Cr.Rests(ds, ks, D.Defs.keep(ds, ks)), xs: Sp.KnownsIn(ds, old, 0n, ds), h: Ru.Heard.Ok(D.Defs.keep(ds, ks), V.Marks.of(old), V.Heard{why, True{}})) -> Sp.Piece<Left(ds, ks, why), D.Defs.keep(ds, Left(ds, ks, why))>:
  match h:
    case Ru.Heard.Of{_, ec}:
      +bs = D.Defs.keep(ds, ks)
      +gone = Out(ds, ks, why)
      +hp = out_less(ks, ks, gone, Pb.within_self(ks))
      +fs = Cr.facts(ds, ds, ks, old, 0n, why, Left(ds, ks, why), Pa.drop_zero(ds), hp, none_left(why, ks, gone, all_out(why, bs, V.Whys.marks(why), marks_all(why))), xs, ec)
      Cr.facts_piece(ds, ks, Left(ds, ks, why), hp, left_within(ds, ds, 0n, ks, gone, Pa.drop_zero(ds), fs, hr, Lf.out_settled(bs, V.Whys.marks(why))), fs)

# The parts
# ---------

def put_part(js: R.Names(), +ds: Defs(), -rest: List<&2, V.Part>, g: Sp.Piece<js, D.Defs.keep(ds, js)>, r: Sp.Every(V.Part, rest, p => Sp.Part.In(ds, p))) -> Sp.Every(V.Part, E.Parts.put(js, rest), p => Sp.Part.In(ds, p)):
  match js:
    case Nil{}:
      r
    case Con{+k, +more}:
      Sp.And{Sp.And{{==}, g}, r}

def Job.p(j: V.Job) -> V.Part:
  match j:
    case V.Job{_, p, _, _, _, _}:
      p

def fails_step(sure: Bool, +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +asked: R.Names(), +ks: R.Names(), +s: Nm.Trie<Bool>, +old: V.Part, +step: Nat, +ch: List<&2, Sl.Choice>, +fit: Bool, +why: Whys(), +rest: List<&2, V.Failed>, +parts: List<&2, V.Part>,
  ej: {V.Job{asked, V.Part{ks, s}, old, step, ch, fit} == Sp.Job.over(asked, old, step, i, x) : V.Job}, mo: Sp.Part.Marked(old), xs: Sp.KnownsIn(D.Instance.fill(i, w), Sp.Part.ks(old), 0n, D.Instance.fill(i, w)),
  h: Sp.Heard.Of<i, w, x, V.Job{asked, V.Part{ks, s}, old, step, ch, fit}, V.Heard{why, sure}>, r: Sp.Every(V.Part, E.Fails.parts(rest, D.Instance.fill(i, w), parts), p => Sp.Part.In(D.Instance.fill(i, w), p))) ->
  Sp.Every(V.Part, E.Fails.parts(Con{V.Failed{V.Job{asked, V.Part{ks, s}, old, step, ch, fit}, why, sure}, rest}, D.Instance.fill(i, w), parts), p => Sp.Part.In(D.Instance.fill(i, w), p)):
  match sure:
    case True{}:
      +ds = D.Instance.fill(i, w)
      +ep : {V.Part{ks, s} == Pt.P(x, asked) : V.Part} = Equal.cong(V.Job, V.Part, j => Job.p(j), V.Job{asked, V.Part{ks, s}, old, step, ch, fit}, Sp.Job.over(asked, old, step, i, x), ej)
      +ek : {ks == Pt.C(x, asked) : R.Names()} = Equal.cong(V.Part, R.Names(), p => Sp.Part.ks(p), V.Part{ks, s}, Pt.P(x, asked), ep)
      +m : Sp.Part.Marked(V.Part{ks, s}) = (%Equal.sym(V.Part, V.Part{ks, s}, Pt.P(x, asked), ep) : Sp.Part.Marked(_); Pt.marked(x, ds, sf, asked))
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), m) : Sp.Every(V.Part, E.Parts.put(E.Names.out(ks, Lf.Out(Sh.Defs.part(ds, _), V.Whys.marks(why))), E.Fails.parts(rest, ds, parts)), p => Sp.Part.In(ds, p))
      %Equal.sym(Defs(), Sh.Defs.part(ds, V.Marks.of(ks)), D.Defs.keep(ds, ks), Ck.part_keep(ds, ks)) : Sp.Every(V.Part, E.Parts.put(E.Names.out(ks, Lf.Out(_, V.Whys.marks(why))), E.Fails.parts(rest, ds, parts)), p => Sp.Part.In(ds, p))
      put_part(Left(ds, ks, why), ds, E.Fails.parts(rest, ds, parts),
        left_piece(ds, ks, Sp.Part.ks(old), why, (%Equal.sym(R.Names(), ks, Pt.C(x, asked), ek) : Cr.Rests(ds, _, D.Defs.keep(ds, _)); Pt.closed(x, ds, sf, asked)), xs,
          Cr.job_heard(asked, V.Part{ks, s}, old, step, ch, fit, ds, x, V.Heard{why, True{}}, (%Equal.sym(V.Part, V.Part{ks, s}, Pt.P(x, asked), ep) : {V.Part.book(_, x) == D.Defs.keep(ds, Sp.Part.ks(_)) : Defs()}; Pt.book_is(x, ds, sf, asked)), mo, Cr.heard_true(i, w, x, V.Job{asked, V.Part{ks, s}, old, step, ch, fit}, why, True{}, {==}, h))), r)
    case False{}:
      r

def fails_parts(fs: List<&2, V.Failed>, +parts: List<&2, V.Part>, +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), ps: Sp.Every(V.Part, parts, p => Sp.Part.In(D.Instance.fill(i, w), p))) ->
  Sp.Every(V.Part, E.Fails.parts(fs, D.Instance.fill(i, w), parts), p => Sp.Part.In(D.Instance.fill(i, w), p)):
  match fs ok:
    case Nil{} _:
      ps
    case Con{V.Failed{V.Job{+asked, V.Part{+ks, +s}, +old, +step, +ch, +fit}, +why, +sure}, +rest} Sp.And{Sp.And{Sp.And{ej, Sp.And{Sp.And{mo, _}, Sp.And{_, xs}}}, h}, b}:
      fails_step(sure, i, w, x, sf, asked, ks, s, old, step, ch, fit, why, rest, parts, ej, mo, xs, h, fails_parts(rest, parts, i, w, x, sf, b, ps))
