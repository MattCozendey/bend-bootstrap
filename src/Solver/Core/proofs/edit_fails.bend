import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../impl.bend as S
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./laws.bend as Lp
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

def left_step(m: Bool, +bs: Defs(), +ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +i: Nat, -a: Defs(), +hn: {Th.Names.within(Sl.Defs.names(bs), ks) == True{} : Bool}, em: {Th.Names.has(E.Names.out(ks, gone), k) == m : Bool},
  at: {List.get(&2, Bk.Def, bs, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, f: Sp.Found.if(m, bs, i), x: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>, ih: {Sl.Defs.within(a, E.Names.out(ks, gone)) == True{} : Bool}) ->
  {Sl.Defs.within(D.Defs.keep.if(m, Bk.Def{k, T, v, o}, a), E.Names.out(ks, gone)) == True{} : Bool}:
  match m:
    case True{}:
      +w = Cr.one_within(bs, ks, hn, i, k, T, v, o, at, Lp.Law.Def()(bs, i, f))
      Pi.three(Sl.Term.within(T, E.Names.out(ks, gone)), Sl.Term.within(v, E.Names.out(ks, gone)), Sl.Defs.within(a, E.Names.out(ks, gone)),
        Le.clean_pair(k, T, v, o, gone, ks, Le.stays_not(ks, gone, k, Le.out_in(ks, gone, k, em)), x, Ev.And.l(R.Within(T, ks), R.Within(v, ks), w), Ev.And.r(R.Within(T, ks), R.Within(v, ks), w)), ih)
    case False{}:
      ih

def left_within(+bs: Defs(), rest: Defs(), +i: Nat, +ks: R.Names(), +gone: Lf.Gone(), +hn: {Th.Names.within(Sl.Defs.names(bs), ks) == True{} : Bool}, +e: {Pa.drop(bs, i) == rest : Defs()}, fs: Sp.Founds.in(bs, E.Names.out(ks, gone), i, rest),
  x: Sp.Every(Bk.Def, rest, d => Lf.Stay<gone, d, Lf.Clean(gone, d)>)) -> {Sl.Defs.within(D.Defs.keep(rest, E.Names.out(ks, gone)), E.Names.out(ks, gone)) == True{} : Bool}:
  match rest fs x:
    case Nil{} _ _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, fr} Sp.And{a, b}:
      left_step(Th.Names.has(E.Names.out(ks, gone), k), bs, ks, gone, k, T, v, o, i, D.Defs.keep(r, E.Names.out(ks, gone)), hn, {==}, Pp.drop_get(bs, i, Bk.Def{k, T, v, o}, r, e), f, a,
        left_within(bs, r, 1n+i, ks, gone, hn, Pa.drop_next(bs, i, Bk.Def{k, T, v, o}, r, e), fr, b))

# what a sure run leaves is a piece of the book
def left_piece(+f: Defs(), +ks: R.Names(), +why: Whys(), h: Ru.Heard.Ok(D.Defs.keep(f, ks), V.Heard{why, True{}})) -> Sp.Piece<Left(f, ks, why), D.Defs.keep(f, Left(f, ks, why))>:
  match h:
    case Ru.Heard.Of{_, ec}:
      +bs = D.Defs.keep(f, ks)
      +gone = Out(f, ks, why)
      +fs = Cr.founds(bs, bs, 0n, why, Left(f, ks, why), Pa.drop_zero(bs), none_left(why, ks, gone, all_out(why, bs, V.Whys.marks(why), marks_all(why))), ec)
      Sp.Piece{bs, fs, Equal.sym(Defs(), D.Defs.keep(bs, Left(f, ks, why)), D.Defs.keep(f, Left(f, ks, why)), Le.keep_less(f, ks, gone)),
        left_within(bs, bs, 0n, ks, gone, Pi.keep_names(f, ks), Pa.drop_zero(bs), fs, Lf.out_settled(bs, V.Whys.marks(why)))}

# The parts
# ---------

def put_part(js: R.Names(), +i: S.Instance, +w: List<&2, Bk.Term>, -rest: List<&2, V.Part>, g: Sp.Piece<js, D.Defs.keep(D.Instance.fill(i, w), js)>, r: Sp.Every(V.Part, rest, p => Sp.Part.Ok(i, w, p))) -> Sp.Every(V.Part, E.Parts.put(js, rest), p => Sp.Part.Ok(i, w, p)):
  match js:
    case Nil{}:
      r
    case Con{+k, +more}:
      Sp.And{Sp.And{{==},
        (%Equal.sym(Defs(), V.Defs.part(D.Instance.fill(i, w), V.Marks.of(Con{k, more})), D.Defs.keep(D.Instance.fill(i, w), Con{k, more}), Ck.part_keep(D.Instance.fill(i, w), Con{k, more})) : Sp.Piece<Con{k, more}, _>
          g)}, r}

# each run that failed has a marked part
def Marked(f: V.Failed) -> Data:
  Sp.Part.Marked(Cr.Failed.p(f))

def fails_step(sure: Bool, +asked: R.Names(), +ks: R.Names(), +s: Nm.Trie<Bool>, +step: Nat, +ch: List<&2, Sl.Choice>, +fit: Bool, +why: Whys(), +rest: List<&2, V.Failed>, +parts: List<&2, V.Part>, +i: S.Instance, +w: List<&2, Bk.Term>, +m: {s == V.Marks.of(ks) : Nm.Trie<Bool>},
  h: {V.Job.heard(V.Job{asked, V.Part{ks, s}, step, ch, fit}, D.Instance.fill(i, w)) == V.Heard{why, sure} : V.Heard}, r: Sp.Every(V.Part, E.Fails.parts(rest, D.Instance.fill(i, w), parts), p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Fails.parts(Con{V.Failed{V.Job{asked, V.Part{ks, s}, step, ch, fit}, why, sure}, rest}, D.Instance.fill(i, w), parts), p => Sp.Part.Ok(i, w, p)):
  match sure:
    case True{}:
      +f = D.Instance.fill(i, w)
      %Equal.sym(Nm.Trie<Bool>, s, V.Marks.of(ks), m) : Sp.Every(V.Part, E.Parts.put(E.Names.out(ks, Lf.Out(V.Defs.part(f, _), V.Whys.marks(why))), E.Fails.parts(rest, f, parts)), p => Sp.Part.Ok(i, w, p))
      %Equal.sym(Defs(), V.Defs.part(f, V.Marks.of(ks)), D.Defs.keep(f, ks), Ck.part_keep(f, ks)) : Sp.Every(V.Part, E.Parts.put(E.Names.out(ks, Lf.Out(_, V.Whys.marks(why))), E.Fails.parts(rest, f, parts)), p => Sp.Part.Ok(i, w, p))
      put_part(Left(f, ks, why), i, w, E.Fails.parts(rest, f, parts), left_piece(f, ks, why, Cr.job_heard(asked, V.Part{ks, s}, step, ch, fit, f, V.Heard{why, True{}}, m, h)), r)
    case False{}:
      r

def fails_parts(fs: List<&2, V.Failed>, +parts: List<&2, V.Part>, +i: S.Instance, +w: List<&2, Bk.Term>, ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f)), ms: Sp.Every(V.Failed, fs, Marked), ps: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, w, p))) ->
  Sp.Every(V.Part, E.Fails.parts(fs, D.Instance.fill(i, w), parts), p => Sp.Part.Ok(i, w, p)):
  match fs ok ms:
    case Nil{} _ _:
      ps
    case Con{V.Failed{V.Job{+asked, V.Part{+ks, +s}, +step, +ch, +fit}, +why, +sure}, +rest} Sp.And{Sp.And{_, h}, b} Sp.And{m, c}:
      fails_step(sure, asked, ks, s, step, ch, fit, why, rest, parts, i, w, m, h, fails_parts(rest, parts, i, w, b, c, ps))
