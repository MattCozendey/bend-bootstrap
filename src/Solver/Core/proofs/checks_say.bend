import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ../../spec.bend as D
import ../laws.bend as La
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_last.bend as Ls
import ./checks_run.bend as Ru
import ./checks_tell.bend as Tl
import ./solver_check.bend as Ck
import ./solver_checks.bend as Cs
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_parts.bend as Pa
import ./solver_rest.bend as R
import ./solver_told.bend as To
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/swaps.bend as Sw
import ./refs.bend as Rf
import ../../../Shared/proofs/bools.bend as Bo
import ./names_once.bend as Snames_
import ../../../Shared/proofs/double.bend as Dou
import ./terms.bend as Te

# A question that rests on no hole is answered with all that one run of the core says
# ==================================================================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Terms() -> Data:
  List<&2, Bk.Term>

# What is known of the question
# -----------------------------

def Least(book: Defs(), open: Names(), q: D.Question, r: Names()) -> Type:
  @js: Names() -> Sl.Holds(D.Instance{book, open}, q, js) -> K.Yes(Th.Names.within(r, js))

def outs_in(ks: Names(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +h: K.Yes(Rf.Test.all(Rf.Test.list{js}, ks)), +r: O.In(rest, js)) -> O.In(O.Outs(ks, names, rest), js):
  match ks:
    case Nil{}:
      r
    case Con{+k, +more}:
      +ih = outs_in(more, names, rest, js, K.and.r(Th.Names.has(js, k), Rf.Test.all(Rf.Test.list{js}, more), h), r)
      By.bool(Y.Marks.has(k, names), b => O.In(O.Out.if(b, k, O.Outs(more, names, rest)), js), ih, K.and.i(Th.Names.has(js, k), Th.Names.within(O.Outs(more, names, rest), js), K.and.l(Th.Names.has(js, k), Rf.Test.all(Rf.Test.list{js}, more), h), ih))

def term_out(+t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +h: K.Yes(Sl.Term.within(t, js)), +r: O.In(rest, js)) -> O.In(O.Term.out(t, names, rest), js):
  outs_in(Sw.Term.refs(t, Nil{}), names, rest, js, Rf.both(t, Rf.Test.list{js}, Nil{}, h, {==}), r)

def defs_out(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +h: K.Yes(Sl.Defs.within(ds, js)), r: O.In(rest, js)) -> O.In(O.Defs.out(ds, names, rest), js):
  match ds:
    case Nil{}:
      r
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      +a = Sl.Term.within(T, js)
      +b = Sl.Term.within(v, js)
      +ab = K.and.l(Bool.and(a, b), Sl.Defs.within(more, js), h)
      term_out(T, names, O.Term.out(v, names, O.Defs.out(more, names, rest)), js, K.and.l(a, b, ab), term_out(v, names, O.Defs.out(more, names, rest), js, K.and.r(a, b, ab), defs_out(more, names, rest, js, K.and.r(Bool.and(a, b), Sl.Defs.within(more, js), h), r)))

# the defs of fewer names are within too
def keep_less(ds: Defs(), +c: Names(), +js: Names(), +hc: O.In(c, js), +h: K.Yes(Te.within.keep(ds, js))) -> K.Yes(Sl.Defs.within(D.Defs.keep(ds, c), js)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      -t1 = Te.within.keep(rest, js)
      {\{True: \{True: ab2 => +h2 => (+x = Te.and.within(T, js, v); K.and.i(x, Sl.Defs.within(D.Defs.keep(rest, c), js), K.and.l(x, t1, h2), keep_less(rest, c, js, hc, K.and.r(x, t1, h2)))); \{False: ab2 => h2 => K.ff(K.Yes(Sl.Defs.within(Con{Bk.Def{k, T, v, o}, D.Defs.keep(rest, c)}, js)), ab2({==})); \{}}}; \{False: \{True: ab2 => h2 => keep_less(rest, c, js, hc, K.and.r(Te.and.within(T, js, v), t1, h2)); \{False: ab2 => h2 => keep_less(rest, c, js, hc, h2); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @ab2: (K.Yes(a2) -> K.Yes(b2)) -> @+h2: K.Yes(Sl.Defs.within(Te.if.Def(b2, k, T, v, o, rest, js), js)) -> K.Yes(Sl.Defs.within(Te.if.Def(a2, k, T, v, o, rest, c), js))}(Th.Names.has(c, k), Th.Names.has(js, k), y => O.has_in(c, js, k, hc, y), h)

def fill_none(ds: Defs()) -> {D.Defs.fill(ds, Nil{}, Nil{}) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Defs(), D.Defs.fill(rest, Nil{}, Nil{}), rest, fill_none(rest)) : {Con{Bk.Def{k, T, v, o}, _} == ds : Defs()}
      {==}

def apart_none(ks: Names()) -> K.Yes(Sl.Names.apart(ks, Nil{})):
  match ks:
    case Nil{}:
      {==}
    case Con{_, rest}:
      apart_none(rest)

# a def of the least part is in the part of the question
def own_has(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hs: O.In(r, Cs.Js(D.Instance{book, open}, w, x, ks)), +k: Name(), +hk: K.Yes(Th.Names.has(r, k)),
  +hb: K.Yes(Te.has.names(book, k))) -> K.Yes(Y.Marks.has(k, V.Part.s(V.Names.part(ks, x)))):
  +c = Pt.C(x, ks)
  %Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(c), Pt.part_is(x, D.Defs.fill(book, open, w), sf, ks)) : K.Yes(Y.Marks.has(k, V.Part.s(_)))
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : K.Yes(_)
  %O.defs_same(H.Kept(D.Instance{book, open}, w, c), H.Known(book), c, k, H.is_known(book, k, hb)) : K.Yes(_)
  O.has_in(r, Cs.Js(D.Instance{book, open}, w, x, ks), k, hs, hk)

def ran_known(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +asked: Names(), +k: Name(), hk: K.Yes(Th.Names.has(Sl.Defs.names(Ru.Ran(book, open, w, x, asked)), k))) -> K.Yes(Te.has.names(book, k)):
  O.has_in(Sl.Defs.names(Ru.Ran(book, open, w, x, asked)), Sl.Defs.names(book), k, Fd.kept_names(D.Instance{book, open}, w, x, sf, asked), hk)

def told_name(+ds: Defs(), +j: Nat, +k: Name(), at: Sp.Def.At<ds, j, k>) -> K.Yes(Te.has.names(ds, k)):
  match at:
    case Sp.Def.At{+d, get, name}:
      %name : K.Yes(Th.Names.has(Sl.Defs.names(ds), _))
      Snames_.has_at(ds, j, d, get)

def calm_all(why: List<&2, V.Why>, +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hs: O.In(r, Cs.Js(D.Instance{book, open}, w, x, ks)), +asked: Names(),
  wk: H.Whys(Ru.Ran(book, open, w, x, asked), why), +h: K.No(V.Whys.gave_up(why, V.Part.s(V.Names.part(ks, x))))) -> Sp.Every(V.Why, why, w => Cs.Calm(r, w)):
  match why wk:
    case Nil{} _:
      Unit{}
    case Con{V.Why{+j, +k, +b}, +rest} Sp.And{Sp.And{+at, _}, wk}:
      +t1 = Sl.Letter.gives_up(Sd.Byte.to_u32(b))
      +s = V.Part.s(V.Names.part(ks, x))
      -t2 = V.Whys.gave_up(rest, s)
      +a = Bool.and(Y.Marks.has(k, s), t1)
      Sp.And{
        By.bool.of(Th.Names.has(r, k), a4 => K.Yes(Bool.or(Bool.not(a4), Bool.not(t1))), e => Equal.cong(Bool, Bool, z => Bool.not(z), t1, False{}, (%own_has(book, open, w, x, sf, ks, r, hs, k, e, ran_known(book, open, w, x, sf, asked, k, told_name(Ru.Ran(book, open, w, x, asked), j, k, at))) : K.No(Bool.and(_, t1)); By.bool(a, a2 => @h2: K.No(Bool.or(a2, t2)) -> K.No(a2), h2 => h2, h2 => {==})(h))), e => {==}),
        calm_all(rest, book, open, w, x, sf, ks, r, hs, asked, wk, By.bool(a, a3 => @h3: K.No(Bool.or(a3, t2)) -> K.No(t2), h3 => K.ft(K.No(t2), h3), h3 => h3)(h))}

# no letter speaks of a def of the question
def no_meet(why: List<&2, V.Why>, +r: Names(), +c: Names(), +hc: O.In(c, r), a: Sp.Every(V.Why, why, w => Cs.Quiet(r, w))) -> K.No(V.Whys.meet(why, V.Marks.of(c))):
  match why a:
    case Nil{} _:
      {==}
    case Con{V.Why{_, +k, _}, +rest} Sp.And{x, a}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : K.No(Bool.or(_, V.Whys.meet(rest, V.Marks.of(c))))
      %Equal.sym(Bool, Th.Names.has(c, k), False{}, By.bool.of(Th.Names.has(c, k), b => K.No(b), e => (%O.has_in(c, r, k, hc, e) : {_ == False{} : Bool}; x), e => {==})) : K.No(Bool.or(_, V.Whys.meet(rest, V.Marks.of(c))))
      no_meet(rest, r, c, hc, a)

def clears_if(f: V.Failed, +ks: Names(), +c: V.Part, hs: K.Yes(Ls.Failed.sure(f)), hi: K.Yes(Y.Names.in(ks, V.Part.s(V.Job.p(V.Failed.j(f))))), hm: K.No(V.Whys.meet(Ls.Failed.why(f), V.Part.s(c)))) -> K.Yes(V.Failed.clears(f, ks, c)):
  match f:
    case V.Failed{V.Job{_, +p, _, _, _, _}, +why, +sure}:
      -t1 = Bool.not(V.Whys.meet(why, V.Part.s(c)))
      K.and.i(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), t1), hs,
        K.and.i(Y.Names.in(ks, V.Part.s(p)), t1, hi, (%hm : {t1 == Bool.not(_) : Bool}; {==})))

# What the answer to the question holds
# -------------------------------------

def Clears(t: V.Tried, +ks: Names()) -> Data:
  K.Yes(Bool.or(Te.all.parts(ks, t), Te.clear.fails(t, ks)))

def Row(+t: V.Tried, +open: Names(), +ks: Names(), +k: Name(), b: Word(8n)) -> Type:
  +c = Te.part.x(ks, t)
  Sigma<K.Yes(V.Fails.told(V.Tried.fails(t), ks, c, open)), _ => Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, c, open), Tl.R(k, b))>

def Found(t: V.Tried, +ks: Names(), +r: Names(), +n: Sl.Sizes, +ds: Defs()) -> Type:
  Sl.Letters(True{}, n, ds, r, List.length(&2, Bk.Def, ds)) -> Clears(t, ks)

def Refused(+t: V.Tried, +open: Names(), +ks: Names(), +r: Names(), +n: Sl.Sizes, +ds: Defs()) -> Type:
  @j: Nat -> @+k: Name() -> @+b: Word(8n) -> K.Yes(Th.Names.has(r, k)) -> Sl.Def.at(ds, j, k) -> {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>} -> K.Yes(Te.refuses.to_u32(b)) ->
    Either<Clears(t, ks), Row(t, open, ks, k, b)>

def Tells(+book: Defs(), +open: Names(), +t: V.Tried, +ks: Names(), +r: Names()) -> Type:
  Sigma<Names(), js => Sigma<Sl.Holds.more(D.Instance{book, open}, r, js), _ => Sigma<Sl.Sizes, n => Sigma<
    Sl.Sizes.Fit(n, D.Defs.keep(book, js), r), _ => Sigma<Found(t, ks, r, n, D.Defs.keep(book, js)), _ => Refused(t, open, ks, r, n, D.Defs.keep(book, js))>>>>>

# with a clear answer, any run will do
def clear_tells(+book: Defs(), +open: Names(), +t: V.Tried, +ks: Names(), +r: Names(), +hc: K.Yes(Te.within.keep(book, r)), +h: Clears(t, ks)) -> Tells(book, open, t, ks, r):
  Tuple{r, Tuple{Tuple{O.in_self(r), hc}, Tuple{Sl.Sizes{24, 24, 24, 24}, Tuple{Inr{{==}}, Tuple{_ => h, j => k => b => _ => _ => _ => _ => Inl{h}}}}}}

def said_bares(fs: Go.Fs(), +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: K.Yes(Sl.Names.apart(r, open)), +hk: Go.Part.held(ks, x),
  ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(D.Instance{book, open}, w, x, f))) -> Tl.Bares(V.Fails.said(fs, ks, V.Names.part(ks, x), open)):
  match fs ok:
    case Nil{} _:
      Unit{}
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure}, +rest} Sp.And{Sp.And{Sp.And{ej, _}, _}, ok}:
      +c = V.Names.part(ks, x)
      +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
      Tl.app_bare(V.Failed.hints(V.Failed{j, why, sure}, ks, c, open), V.Fails.said(rest, ks, c, open),
        By.bool(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(j, ks, c, open)), ok2 => @no: (K.Yes(ok2) -> {choices == Nil{} : List<&2, Sl.Choice>}) -> Tl.Bares(V.Failed.hints.if(ok2, choices, why, c)), no => (%Equal.sym(List<&2, Sl.Choice>, choices, Nil{}, no({==})) : Tl.Bares(V.Failed.hints.if(True{}, _, why, c)); Tl.whys_bare(why, V.Part.s(c), Nil{}, Unit{})), no => Unit{})(h => (+i = {D.Instance{book, open} : D.Instance}; +j2 = {V.Job{asked, p, old, step, choices, fit} : V.Job}; +e = Equal.trans(V.Job, j2, Sp.Job.over(asked, old, step, i, x), Fd.Made(i, w, x, asked, old, step), ej, Fd.job_is(i, w, x, sf, asked, old, step)); (%Ru.clean_none(book, open, w, x, ks, asked, Ru.made_clean(V.Names.same(asked, ks), book, open, w, x, sf, ks, r, hr, ap, hk, asked, Fd.Fit(i, Ru.Ran(book, open, w, x, asked)), {==}, (%e : K.Yes(V.Job.serves(_, ks, V.Names.part(ks, x), open)); K.and.r(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(j, ks, c, open), h)))) : {choices == _ : List<&2, Sl.Choice>}; %e : {Ru.Job.choices(j2) == Ru.Job.choices(_) : List<&2, Sl.Choice>}; {==}))),
        said_bares(rest, book, open, w, x, sf, ks, r, hr, ap, hk, ok))

# What the state says at the end
# ------------------------------

def pick(fs: Go.Fs(), -f: V.Failed, +i: D.Instance, +w: Terms(), +x: Sh.Shelf, ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), m: Ls.Among<f, fs>) -> Sp.Failed.Ok(i, w, x, f):
  match fs ok m:
    case Nil{} _ Ls.Among.here{more, e}:
      Tl.no_fail(Sp.Failed.Ok(i, w, x, f), f, more, e)
    case Nil{} _ Ls.Among.next{y, more, e, _}:
      Tl.no_fail(Sp.Failed.Ok(i, w, x, f), y, more, e)
    case Con{+g, +rest} Sp.And{a, _} Ls.Among.here{more, e}:
      %Tl.fail_head(g, rest, f, more, e) : Sp.Failed.Ok(i, w, x, _)
      a
    case Con{+g, +rest} Sp.And{_, ok} Ls.Among.next{y, more, e, m}:
      pick(rest, f, i, w, x, ok, (%Equal.sym(Go.Fs(), rest, more, Tl.fail_tail(g, rest, y, more, e)) : Ls.Among<f, _>; m))

def last_tells(+book: Defs(), +open: Names(), +w: Terms(), +t: V.Tried, +sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(V.Tried.x(t), ks), r), +ap: K.Yes(Sl.Names.apart(r, open)), +hk: Go.Part.held(ks, V.Tried.x(t)),
  +hs: O.In(r, Cs.Js(D.Instance{book, open}, w, V.Tried.x(t), ks)), +ok: Sp.Every(V.Failed, V.Tried.fails(t), f => Sp.Failed.Ok(D.Instance{book, open}, w, V.Tried.x(t), f)), +f: V.Failed, +m: Ls.Among<f, V.Tried.fails(t)>,
  +sv: K.Yes(V.Job.serves(V.Failed.j(f), ks, Te.part.x(ks, t), open)), z: Ru.Facts<book, open, w, V.Tried.x(t), ks, r, f>, +q: D.Question) -> Tells(book, open, t, ks, r):
  match z:
    case Ru.Facts{+asked, +step, cl, +room, +eh, +wk, size, +inn, +ec}:
      +t5 = Te.part.x(ks, t)
      +t3: D.Instance = D.Instance{book, open}
      +x = V.Tried.x(t)
      +i = {t3 : D.Instance}
      +ds = Ru.Ran(book, open, w, x, asked)
      +t4 = V.Sizes.of(step, ds)
      +t2 = Nu.fits(32n, Ru.Len(ds))
      +n = t4
      +js = Cs.Js(i, w, x, asked)
      +c = Pt.C(x, ks)
      +why = Ls.Failed.why(f)
      {\{Cs.More: more => closed => +same => (+js3 = Cs.Js(t3, w, V.Tried.x(t), asked); Tuple{js3, Tuple{Tuple{more, closed}, Tuple{n, Tuple{(%same : Sl.Sizes.Fit(n, _, r); {\{Ru.Size.large: le => Inr{{\{Zero: le2 => K.ff({V.Sizes.of(0n, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}, le2); \{Succ: \{Zero: le2 => K.ff({V.Sizes.of(1n, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}, le2); \{Succ: _ => le2 => {==}; \{}}}; \{}}} : @step2: Nat -> @le2: Ru.Le(2n, step2) -> {V.Sizes.of(step2, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}}(step, le)}; \{Ru.Size.whole: hf => en2 => Inl{Cs.letters_calm(t4, ds, r, hf, (%Equal.sym(List<&2, V.Why>, Pa.Heard.why(V.Core.heard(t4, ds)), why, (%eh : {Pa.Heard.why(V.Core.heard(n, ds)) == Pa.Heard.why(_) : List<&2, V.Why>}; {==})) : Sp.Every(V.Why, _, w2 => Cs.Calm(r, w2)); calm_all(why, book, open, w, x, sf, ks, r, hs, asked, wk, en2)))}; \{}}} : @z2: Ru.Size<step, ds, why, V.Names.part(ks, x)> -> Sl.Sizes.Fit(t4, ds, r)}(size)), Tuple{(%same : Found(t, ks, r, n, _); (+l => (+hf3 = {\{True: e2 => _ => e2; \{False: e2 => \{Ru.Room.fits: hf2 => hf2; \{Ru.Room.own: hn => Ru.huge_at(K.Yes(t2), Ru.Len(ds), n, ds, r, {==}, e2, hn, l); \{}}}; \{}}} : @b2: Bool -> @e2: {t2 == b2 : Bool} -> @z22: Ru.Room<ds, r> -> K.Yes(t2)}(t2, {==}, room); +hs2 = {(%eh : K.Yes(Le.Sure(_)); To.sure_core(n, ds, hf3)) : K.Yes(Ls.Failed.sure(f))}; +fs = V.Tried.fails(t); Bo.or.r(Te.all.parts(ks, t), V.Fails.clear(fs, ks, t5), Tl.clear_mem(fs, f, ks, t5, m, clears_if(f, ks, t5, hs2, inn, (%Equal.sym(V.Part, t5, V.Part.of(c), Pt.part_is(x, D.Defs.fill(book, open, w), sf, ks)) : K.No(V.Whys.meet(Ls.Failed.why(f), V.Part.s(_))); no_meet(Ls.Failed.why(f), r, c, hr, (%eh : Sp.Every(V.Why, Pa.Heard.why(_), w3 => Cs.Quiet(r, w3)); Cs.quiet_go(ds, V.Core.letters(n, ds), 0n, Nil{}, True{}, n, ds, r, l, {==}, {==}, Unit{})))))))))), (%same : Refused(t, open, ks, r, n, _); (+j => +k => +b => hk2 => at => hl => +hb => Inr{{\{Tuple: +d => \{Tuple: +hd => +en => (+x2 = V.Tried.x(t); +ds3 = Ru.Ran(book, open, w, x2, asked); {\{Tuple: d2 => \{Tuple: hd2 => en22 => (+fs2 = V.Tried.fails(t); +c3 = t5; Tuple{Tl.told_mem(fs2, f, ks, c3, open, m, sv), Tl.once_mem(V.Fails.said(fs2, ks, c3, open), Nm.Trie.empty{}, k, b, said_bares(V.Tried.fails(t), book, open, w, x2, sf, ks, r, hr, ap, hk, ok), Tl.said_mem(fs2, f, ks, c3, open, Tl.R(k, b), m, Tl.failed_mem(f, ks, c3, open, j, k, b, sv, ec, (%eh : Tl.Mem<V.Why{j, k, b}, Pa.Heard.why(_)>; (+bs = V.Core.letters(n, ds3); +all = Pa.Heard.why(V.Core.heard(n, ds3)); +hr2 = Cs.letter_read(n, ds3, j, b, hl); %en22 : Tl.Mem<V.Why{j, _, b}, all>; Pa.heard_at(ds3, bs, j, w22 => Tl.Mem<w22, all>, 0n, Nil{}, True{}, d2, b, hd2, hr2, By.bool.of(V.Byte.is_one(b), one => K.No(one), e => K.ff(K.No(True{}), (%Q.eq.of(Sd.Byte.to_u32(b), 49, Le.is_49(b, e)) : K.Yes(Sl.Letter.refuses(_)); hb)), e => {==}), (+m = U32.to_nat(V.Defs.count(ds3)); Nu.fits.le(32n, j, m, K.le.trans(j, 1n+j, m, K.le.succ(j, j, K.le.refl(j)), (%To.letters_len(n, ds3) : Ru.Le(1n+j, _); Ru.at_lt(V.Core.letters(n, ds3), j, b, hr2))), Dou.fits.u32(V.Defs.count(ds3)))), Tl.every_mem(all)))), own_has(book, open, w, x2, sf, ks, r, hs, k, hk2, ran_known(book, open, w, x2, sf, asked, k, (%en : K.Yes(Th.Names.has(Sl.Defs.names(ds3), _)); Snames_.has_at(ds3, j, d, hd)))), hb)), Ck.marks_empty(Tl.Key(k, b)))}); \{}}; \{}} : @at2: Sl.Def.at(ds3, j, k) -> Row(t, open, ks, k, b)}((d, (hd, en)))); \{}}; \{}} : @at3: Sl.Def.at(Ru.Ran(book, open, w, V.Tried.x(t), asked), j, k) -> Row(t, open, ks, k, b)}(at)}))}}}}}); \{}} : @m2: Cs.More<t3, w, V.Tried.x(t), q, r, asked> -> Tells(book, open, t, ks, r)}({\{Ru.Clean: +_ => +sh => inn2 => (+i2 = {t3 : D.Instance}; +ds2 = D.Defs.fill(book, open, w); +c2 = Pt.C(x, asked); +t1 = H.outer_within(i2, w, c2, Cs.rest_closed(book, open, w, x, sf, asked)); +js2 = Cs.Js(i2, w, x, asked); +kn = H.Known(book); Cs.More{R.in_trans(r, Cs.Js(i2, w, x, ks), js2, hs, (+hc = R.in_trans(Pt.C(x, ks), R.Of(ds2, ks), js2, Pt.less(x, ds2, sf, ks), R.names_least(ds2, ks, js2, R.in_trans(ks, c2, js2, inn2, O.defs_tail(H.Kept(i2, w, c2), kn, c2, js2, O.in_self(js2))), (%fill_none(ds2) : K.Yes(R.Closed(_, js2, js2)); Cs.fill_closed(ds2, Nil{}, Nil{}, js2, apart_none(js2), (%H.outer_keep(i2, w, c2) : K.Yes(Sl.Defs.within(_, js2)); t1))))); defs_out(D.Defs.keep(ds2, Pt.C(x, ks)), kn, Pt.C(x, ks), js2, keep_less(ds2, Pt.C(x, ks), js2, hc, (%H.outer_keep(i2, w, c2) : K.Yes(Sl.Defs.within(_, js2)); t1)), hc))), Cs.js_within(book, open, w, x, sf, asked, sh), Cs.js_same(book, open, w, x, sf, asked, sh)}); \{}} : @cl2: Ru.Clean<book, open, w, x, ks, asked> -> Cs.More<t3, w, x, q, r, asked>}(cl))
