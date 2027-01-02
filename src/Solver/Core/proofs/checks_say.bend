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
import ./solver_every.bend as E
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./solver_letters.bend as Le
import ./solver_out.bend as O
import ./solver_over.bend as Ov
import ./solver_part.bend as Pt
import ./solver_parts.bend as Pa
import ./solver_rest.bend as R
import ./solver_told.bend as To
import ../../../Shared/proofs/split.bend as By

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
  @js: Names() -> Sl.Holds(D.Instance{book, open}, q, js) -> {Th.Names.within(r, js) == True{} : Bool}

def term_out(t: Bk.Term, +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +h: {Sl.Term.within(t, js) == True{} : Bool}, +r: O.In(rest, js)) -> O.In(O.Term.out(t, names, rest), js):
  match t:
    case Bk.Term.Ref{+k}:
      By.bool(Y.Marks.has(k, names), known => O.In(O.Out.if(known, k, rest), js), r, K.and.i(Th.Names.has(js, k), Th.Names.within(rest, js), h, r))
    case Bk.Term.Ann{+x0, +T0}:
      term_out(x0, names, O.Term.out(T0, names, rest), js, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(T0, js), h), term_out(T0, names, rest, js, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(T0, js), h), r))
    case Bk.Term.Let{_, +x0, +f0}:
      term_out(x0, names, O.Term.out(f0, names, rest), js, K.and.l(Sl.Term.within(x0, js), Sl.Term.within(f0, js), h), term_out(f0, names, rest, js, K.and.r(Sl.Term.within(x0, js), Sl.Term.within(f0, js), h), r))
    case Bk.Term.Typ{+q0}:
      term_out(q0, names, rest, js, h, r)
    case Bk.Term.Min{+a0, +b0}:
      term_out(a0, names, O.Term.out(b0, names, rest), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), h), term_out(b0, names, rest, js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), h), r))
    case Bk.Term.All{_, +A0, +B0}:
      term_out(A0, names, O.Term.out(B0, names, rest), js, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), h), term_out(B0, names, rest, js, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), h), r))
    case Bk.Term.Lam{_, +f0}:
      term_out(f0, names, rest, js, h, r)
    case Bk.Term.App{_, +f0, +x0}:
      term_out(f0, names, O.Term.out(x0, names, rest), js, K.and.l(Sl.Term.within(f0, js), Sl.Term.within(x0, js), h), term_out(x0, names, rest, js, K.and.r(Sl.Term.within(f0, js), Sl.Term.within(x0, js), h), r))
    case Bk.Term.Sig{_, +A0, +B0}:
      term_out(A0, names, O.Term.out(B0, names, rest), js, K.and.l(Sl.Term.within(A0, js), Sl.Term.within(B0, js), h), term_out(B0, names, rest, js, K.and.r(Sl.Term.within(A0, js), Sl.Term.within(B0, js), h), r))
    case Bk.Term.Tup{_, +a0, +b0}:
      term_out(a0, names, O.Term.out(b0, names, rest), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), h), term_out(b0, names, rest, js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), h), r))
    case Bk.Term.Prj{+h0}:
      term_out(h0, names, rest, js, h, r)
    case Bk.Term.Mat{_, +h0, +m0}:
      term_out(h0, names, O.Term.out(m0, names, rest), js, K.and.l(Sl.Term.within(h0, js), Sl.Term.within(m0, js), h), term_out(m0, names, rest, js, K.and.r(Sl.Term.within(h0, js), Sl.Term.within(m0, js), h), r))
    case Bk.Term.Eql{+a0, +b0, +T0}:
      term_out(a0, names, O.Term.out(b0, names, O.Term.out(T0, names, rest)), js, K.and.l(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), h)),
        term_out(b0, names, O.Term.out(T0, names, rest), js, K.and.r(Sl.Term.within(a0, js), Sl.Term.within(b0, js), K.and.l(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), h)), term_out(T0, names, rest, js, K.and.r(Bool.and(Sl.Term.within(a0, js), Sl.Term.within(b0, js)), Sl.Term.within(T0, js), h), r)))
    case Bk.Term.Rwt{+e0, +P0, +f0}:
      term_out(e0, names, O.Term.out(P0, names, O.Term.out(f0, names, rest)), js, K.and.l(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), h)),
        term_out(P0, names, O.Term.out(f0, names, rest), js, K.and.r(Sl.Term.within(e0, js), Sl.Term.within(P0, js), K.and.l(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), h)), term_out(f0, names, rest, js, K.and.r(Bool.and(Sl.Term.within(e0, js), Sl.Term.within(P0, js)), Sl.Term.within(f0, js), h), r)))
    case Bk.Term.Var{_}:
      r
    case Bk.Term.Enu{_}:
      r
    case Bk.Term.Lab{_}:
      r
    case Bk.Term.Efq{}:
      r
    case Bk.Term.Rfl{}:
      r

def defs_out(ds: Defs(), +names: Nm.Trie<Bool>, +rest: Names(), +js: Names(), +h: {Sl.Defs.within(ds, js) == True{} : Bool}, r: O.In(rest, js)) -> O.In(O.Defs.out(ds, names, rest), js):
  match ds:
    case Nil{}:
      r
    case Con{Bk.Def{_, +T, +v, _}, +more}:
      +a = Sl.Term.within(T, js)
      +b = Sl.Term.within(v, js)
      +ab = K.and.l(Bool.and(a, b), Sl.Defs.within(more, js), h)
      term_out(T, names, O.Term.out(v, names, O.Defs.out(more, names, rest)), js, K.and.l(a, b, ab), term_out(v, names, O.Defs.out(more, names, rest), js, K.and.r(a, b, ab), defs_out(more, names, rest, js, K.and.r(Bool.and(a, b), Sl.Defs.within(more, js), h), r)))

# the defs of fewer names are within too
def keep_less(ds: Defs(), +c: Names(), +js: Names(), +hc: O.In(c, js), +h: {Sl.Defs.within(D.Defs.keep(ds, js), js) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(ds, c), js) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      {\{True: \{True: ab2 => +h2 => (+x = Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)); K.and.i(x, Sl.Defs.within(D.Defs.keep(rest, c), js), K.and.l(x, Sl.Defs.within(D.Defs.keep(rest, js), js), h2), keep_less(rest, c, js, hc, K.and.r(x, Sl.Defs.within(D.Defs.keep(rest, js), js), h2)))); \{False: ab2 => +h2 => K.ff({Sl.Defs.within(Con{Bk.Def{k, T, v, o}, D.Defs.keep(rest, c)}, js) == True{} : Bool}, ab2({==})); \{}}}; \{False: \{True: ab2 => +h2 => keep_less(rest, c, js, hc, K.and.r(Bool.and(Sl.Term.within(T, js), Sl.Term.within(v, js)), Sl.Defs.within(D.Defs.keep(rest, js), js), h2)); \{False: ab2 => +h2 => keep_less(rest, c, js, hc, h2); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @ab2: ({a2 == True{} : Bool} -> {b2 == True{} : Bool}) -> @+h2: {Sl.Defs.within(D.Defs.keep.if(b2, Bk.Def{k, T, v, o}, D.Defs.keep(rest, js)), js) == True{} : Bool} -> {Sl.Defs.within(D.Defs.keep.if(a2, Bk.Def{k, T, v, o}, D.Defs.keep(rest, c)), js) == True{} : Bool}}(Th.Names.has(c, k), Th.Names.has(js, k), y => O.has_in(c, js, k, hc, y), h)

def fill_none(ds: Defs()) -> {D.Defs.fill(ds, Nil{}, Nil{}) == ds : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %Equal.sym(Defs(), D.Defs.fill(rest, Nil{}, Nil{}), rest, fill_none(rest)) : {Con{Bk.Def{k, T, v, o}, _} == ds : Defs()}
      {==}

def apart_none(ks: Names()) -> {Sl.Names.apart(ks, Nil{}) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{_, rest}:
      apart_none(rest)

# a def of the least part is in the part of the question
def own_has(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hs: O.In(r, Cs.Js(D.Instance{book, open}, w, x, ks)), +k: Name(), +hk: {Th.Names.has(r, k) == True{} : Bool},
  +hb: {Th.Names.has(Sl.Defs.names(book), k) == True{} : Bool}) -> {Y.Marks.has(k, V.Part.s(V.Names.part(ks, x))) == True{} : Bool}:
  +c = Pt.C(x, ks)
  %Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(c), Pt.part_is(x, D.Defs.fill(book, open, w), sf, ks)) : {Y.Marks.has(k, V.Part.s(_)) == True{} : Bool}
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {_ == True{} : Bool}
  %O.defs_same(H.Kept(D.Instance{book, open}, w, c), H.Known(book), c, k, H.is_known(book, k, hb)) : {_ == True{} : Bool}
  O.has_in(r, Cs.Js(D.Instance{book, open}, w, x, ks), k, hs, hk)

def ran_known(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +asked: Names(), +k: Name(), hk: {Th.Names.has(Sl.Defs.names(Ru.Ran(book, open, w, x, asked)), k) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(book), k) == True{} : Bool}:
  O.has_in(Sl.Defs.names(Ru.Ran(book, open, w, x, asked)), Sl.Defs.names(book), k, Fd.kept_names(D.Instance{book, open}, w, x, sf, asked), hk)

def at_name(ds: Defs(), j: Nat, +d: Bk.Def, h: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(ds), La.Def.name(d)) == True{} : Bool}:
  match ds j:
    case Nil{} _:
      K.none.some(Bk.Def, {False{} == True{} : Bool}, d, h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} 0n:
      %K.some.inj(Bk.Def, Bk.Def{k, T, v, o}, d, h) : {Th.Names.has(Sl.Defs.names(ds), La.Def.name(_)) == True{} : Bool}
      Ls.or_left(Sd.Name.is_eq(k, k), Th.Names.has(Sl.Defs.names(rest), k), Np.name.refl(k))
    case Con{Bk.Def{+k, _, _, _}, +rest} 1n+p:
      Ls.or_right(Sd.Name.is_eq(k, La.Def.name(d)), Th.Names.has(Sl.Defs.names(rest), La.Def.name(d)), at_name(rest, p, d, h))

def told_name(+ds: Defs(), +j: Nat, +k: Name(), at: Sp.Def.At<ds, j, k>) -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}:
  match at:
    case Sp.Def.At{+d, get, name}:
      %name : {Th.Names.has(Sl.Defs.names(ds), _) == True{} : Bool}
      at_name(ds, j, d, get)

def calm_all(why: List<&2, V.Why>, +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hs: O.In(r, Cs.Js(D.Instance{book, open}, w, x, ks)), +asked: Names(),
  wk: H.Whys(Ru.Ran(book, open, w, x, asked), why), +h: {V.Whys.gave_up(why, V.Part.s(V.Names.part(ks, x))) == False{} : Bool}) -> Sp.Every(V.Why, why, w => Cs.Calm(r, w)):
  match why wk:
    case Nil{} _:
      Unit{}
    case Con{V.Why{+j, +k, +b}, +rest} Sp.And{Sp.And{+at, _}, wk}:
      +s = V.Part.s(V.Names.part(ks, x))
      +a = Bool.and(Y.Marks.has(k, s), Sl.Letter.gives_up(Sd.Byte.to_u32(b)))
      Sp.And{
        By.bool.of(Th.Names.has(r, k), a4 => {Bool.or(Bool.not(a4), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))) == True{} : Bool}, e => Equal.cong(Bool, Bool, z => Bool.not(z), Sl.Letter.gives_up(Sd.Byte.to_u32(b)), False{}, (%own_has(book, open, w, x, sf, ks, r, hs, k, e, ran_known(book, open, w, x, sf, asked, k, told_name(Ru.Ran(book, open, w, x, asked), j, k, at))) : {Bool.and(_, Sl.Letter.gives_up(Sd.Byte.to_u32(b))) == False{} : Bool}; By.bool(a, a2 => @h2: {Bool.or(a2, V.Whys.gave_up(rest, s)) == False{} : Bool} -> {a2 == False{} : Bool}, h2 => h2, h2 => {==})(h))), e => {==}),
        calm_all(rest, book, open, w, x, sf, ks, r, hs, asked, wk, By.bool(a, a3 => @h3: {Bool.or(a3, V.Whys.gave_up(rest, s)) == False{} : Bool} -> {V.Whys.gave_up(rest, s) == False{} : Bool}, h3 => K.ft({V.Whys.gave_up(rest, s) == False{} : Bool}, h3), h3 => h3)(h))}

# no letter speaks of a def of the question
def no_meet(why: List<&2, V.Why>, +r: Names(), +c: Names(), +hc: O.In(c, r), a: Sp.Every(V.Why, why, w => Cs.Quiet(r, w))) -> {V.Whys.meet(why, V.Marks.of(c)) == False{} : Bool}:
  match why a:
    case Nil{} _:
      {==}
    case Con{V.Why{_, +k, _}, +rest} Sp.And{x, a}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {Bool.or(_, V.Whys.meet(rest, V.Marks.of(c))) == False{} : Bool}
      %Equal.sym(Bool, Th.Names.has(c, k), False{}, By.bool.of(Th.Names.has(c, k), b => {b == False{} : Bool}, e => Equal.trans(Bool, True{}, Th.Names.has(r, k), False{}, Equal.sym(Bool, Th.Names.has(r, k), True{}, O.has_in(c, r, k, hc, e)), x), e => {==})) : {Bool.or(_, V.Whys.meet(rest, V.Marks.of(c))) == False{} : Bool}
      no_meet(rest, r, c, hc, a)

def clears_if(f: V.Failed, +ks: Names(), +c: V.Part, hs: {Ls.Failed.sure(f) == True{} : Bool}, hi: {Y.Names.in(ks, V.Part.s(V.Job.p(V.Failed.j(f)))) == True{} : Bool}, hm: {V.Whys.meet(Ls.Failed.why(f), V.Part.s(c)) == False{} : Bool}) -> {V.Failed.clears(f, ks, c) == True{} : Bool}:
  match f:
    case V.Failed{V.Job{_, +p, _, _, _, _}, +why, +sure}:
      K.and.i(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Part.s(c)))), hs,
        K.and.i(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Part.s(c))), hi, Equal.cong(Bool, Bool, z => Bool.not(z), V.Whys.meet(why, V.Part.s(c)), False{}, hm)))

# What the answer to the question holds
# -------------------------------------

def Clears(t: V.Tried, +ks: Names()) -> Data:
  {Bool.or(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}

def Row(+t: V.Tried, +open: Names(), +ks: Names(), +k: Name(), b: Word(8n)) -> Type:
  +c = V.Names.part(ks, V.Tried.x(t))
  Sigma<{V.Fails.told(V.Tried.fails(t), ks, c, open) == True{} : Bool}, _ => Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, c, open), Tl.R(k, b))>

def Found(t: V.Tried, +ks: Names(), +r: Names(), +n: Sl.Sizes, +ds: Defs()) -> Type:
  Sl.Letters(True{}, n, ds, r, List.length(&2, Bk.Def, ds)) -> Clears(t, ks)

def Refused(+t: V.Tried, +open: Names(), +ks: Names(), +r: Names(), +n: Sl.Sizes, +ds: Defs()) -> Type:
  @j: Nat -> @+k: Name() -> @+b: Word(8n) -> {Th.Names.has(r, k) == True{} : Bool} -> Sl.Def.at(ds, j, k) -> {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>} -> {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool} ->
    Either<Clears(t, ks), Row(t, open, ks, k, b)>

def Tells(+book: Defs(), +open: Names(), +t: V.Tried, +ks: Names(), +r: Names()) -> Type:
  Sigma<Names(), js => Sigma<Sl.Holds.more(D.Instance{book, open}, r, js), _ => Sigma<Sl.Sizes, n => Sigma<
    Sl.Sizes.Fit(n, D.Defs.keep(book, js), r), _ => Sigma<Found(t, ks, r, n, D.Defs.keep(book, js)), _ => Refused(t, open, ks, r, n, D.Defs.keep(book, js))>>>>>

# with a clear answer, any run will do
def clear_tells(+book: Defs(), +open: Names(), +t: V.Tried, +ks: Names(), +r: Names(), +hc: {Sl.Defs.within(D.Defs.keep(book, r), r) == True{} : Bool}, +h: Clears(t, ks)) -> Tells(book, open, t, ks, r):
  Tuple{r, Tuple{Tuple{O.in_self(r), hc}, Tuple{Sl.Sizes{24, 24, 24, 24}, Tuple{Inr{{==}}, Tuple{_ => h, j => k => b => _ => _ => _ => _ => Inl{h}}}}}}

def said_bares(fs: Go.Fs(), +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, x),
  ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(D.Instance{book, open}, w, x, f))) -> Tl.Bares(V.Fails.said(fs, ks, V.Names.part(ks, x), open)):
  match fs ok:
    case Nil{} _:
      Unit{}
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure}, +rest} Sp.And{Sp.And{Sp.And{ej, _}, _}, ok}:
      +c = V.Names.part(ks, x)
      +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
      Tl.app_bare(V.Failed.hints(V.Failed{j, why, sure}, ks, c, open), V.Fails.said(rest, ks, c, open),
        By.bool(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(j, ks, c, open)), ok2 => @no: ({ok2 == True{} : Bool} -> {choices == Nil{} : List<&2, Sl.Choice>}) -> Tl.Bares(V.Failed.hints.if(ok2, choices, why, c)), no => (%Equal.sym(List<&2, Sl.Choice>, choices, Nil{}, no({==})) : Tl.Bares(V.Failed.hints.if(True{}, _, why, c)); Tl.whys_bare(why, V.Part.s(c), Nil{}, Unit{})), no => Unit{})(h => (+i = {D.Instance{book, open} : D.Instance}; +j2 = {V.Job{asked, p, old, step, choices, fit} : V.Job}; +e = Equal.trans(V.Job, j2, Sp.Job.over(asked, old, step, i, x), Fd.Made(i, w, x, asked, old, step), ej, Fd.job_is(i, w, x, sf, asked, old, step)); Equal.trans(List<&2, Sl.Choice>, choices, H.Chosen(i, w, Pt.C(x, asked)), Nil{}, Equal.cong(V.Job, List<&2, Sl.Choice>, z => Ru.Job.choices(z), j2, Fd.Made(i, w, x, asked, old, step), e), Ru.clean_none(book, open, w, x, ks, asked, Ru.made_clean(V.Names.same(asked, ks), book, open, w, x, sf, ks, r, hr, ap, hk, asked, Fd.Fit(i, Ru.Ran(book, open, w, x, asked)), {==}, (%e : {V.Job.serves(_, ks, V.Names.part(ks, x), open) == True{} : Bool}; K.and.r(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(j, ks, c, open), h))))))),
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

def last_tells(+book: Defs(), +open: Names(), +w: Terms(), +t: V.Tried, +sf: Sp.Shelf.For<V.Tried.x(t), D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(V.Tried.x(t), ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, V.Tried.x(t)),
  +hs: O.In(r, Cs.Js(D.Instance{book, open}, w, V.Tried.x(t), ks)), +ok: Sp.Every(V.Failed, V.Tried.fails(t), f => Sp.Failed.Ok(D.Instance{book, open}, w, V.Tried.x(t), f)), +f: V.Failed, +m: Ls.Among<f, V.Tried.fails(t)>,
  +sv: {V.Job.serves(V.Failed.j(f), ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, z: Ru.Facts<book, open, w, V.Tried.x(t), ks, r, f>, +q: D.Question) -> Tells(book, open, t, ks, r):
  match z:
    case Ru.Facts{+asked, +step, cl, +room, +eh, +wk, size, +inn, +ec}:
      +x = V.Tried.x(t)
      +i = {D.Instance{book, open} : D.Instance}
      +ds = Ru.Ran(book, open, w, x, asked)
      +n = V.Sizes.of(step, ds)
      +js = Cs.Js(i, w, x, asked)
      +c = Pt.C(x, ks)
      +why = Ls.Failed.why(f)
      {\{Cs.More: more => closed => +same => (+js3 = Cs.Js(D.Instance{book, open}, w, V.Tried.x(t), asked); Tuple{js3, Tuple{Tuple{more, closed}, Tuple{n, Tuple{(%same : Sl.Sizes.Fit(n, _, r); {\{Ru.Size.large: le => Inr{{\{Zero: le2 => K.ff({V.Sizes.of(0n, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}, le2); \{Succ: \{Zero: le2 => K.ff({V.Sizes.of(1n, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}, le2); \{Succ: _ => le2 => {==}; \{}}}; \{}}} : @step2: Nat -> @le2: Ru.Le(2n, step2) -> {V.Sizes.of(step2, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}}(step, le)}; \{Ru.Size.whole: hf => en2 => Inl{Cs.letters_calm(V.Sizes.of(step, ds), ds, r, hf, (%Equal.sym(List<&2, V.Why>, Pa.Heard.why(V.Core.heard(V.Sizes.of(step, ds), ds)), why, Equal.cong(V.Heard, List<&2, V.Why>, z => Pa.Heard.why(z), V.Core.heard(n, ds), V.Heard{why, Ls.Failed.sure(f)}, eh)) : Sp.Every(V.Why, _, w2 => Cs.Calm(r, w2)); calm_all(why, book, open, w, x, sf, ks, r, hs, asked, wk, en2)))}; \{}}} : @z2: Ru.Size<step, ds, why, V.Names.part(ks, x)> -> Sl.Sizes.Fit(V.Sizes.of(step, ds), ds, r)}(size)), Tuple{(%same : Found(t, ks, r, n, _); (+l => (+hf3 = {\{True: e2 => _ => e2; \{False: e2 => \{Ru.Room.fits: hf2 => hf2; \{Ru.Room.own: hn => Ru.huge_at({Nu.fits(32n, Ru.Len(ds)) == True{} : Bool}, Ru.Len(ds), n, ds, r, {==}, e2, hn, l); \{}}}; \{}}} : @b2: Bool -> @e2: {Nu.fits(32n, Ru.Len(ds)) == b2 : Bool} -> @z22: Ru.Room<ds, r> -> {Nu.fits(32n, Ru.Len(ds)) == True{} : Bool}}(Nu.fits(32n, Ru.Len(ds)), {==}, room); +hs2 = {(%eh : {Le.Sure(_) == True{} : Bool}; To.sure_core(n, ds, hf3)) : {Ls.Failed.sure(f) == True{} : Bool}}; +fs = V.Tried.fails(t); Ls.or_right(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Fails.clear(fs, ks, V.Names.part(ks, V.Tried.x(t))), Tl.clear_mem(fs, f, ks, V.Names.part(ks, V.Tried.x(t)), m, clears_if(f, ks, V.Names.part(ks, V.Tried.x(t)), hs2, inn, (%Equal.sym(V.Part, V.Names.part(ks, V.Tried.x(t)), V.Part.of(c), Pt.part_is(x, D.Defs.fill(book, open, w), sf, ks)) : {V.Whys.meet(Ls.Failed.why(f), V.Part.s(_)) == False{} : Bool}; no_meet(Ls.Failed.why(f), r, c, hr, (%Equal.cong(V.Heard, List<&2, V.Why>, z3 => Pa.Heard.why(z3), V.Core.heard(n, ds), V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)}, eh) : Sp.Every(V.Why, _, w3 => Cs.Quiet(r, w3)); Cs.letters_quiet(n, ds, r, l)))))))))), (%same : Refused(t, open, ks, r, n, _); (+j => +k => +b => hk2 => at => hl => +hb => Inr{{\{Tuple: +d => \{Tuple: +hd => +en => (+x2 = V.Tried.x(t); +ds3 = Ru.Ran(book, open, w, x2, asked); {\{Tuple: +d2 => \{Tuple: +hd2 => +en22 => (+fs2 = V.Tried.fails(t); +c3 = V.Names.part(ks, V.Tried.x(t)); Tuple{Tl.told_mem(fs2, f, ks, c3, open, m, sv), Tl.once_mem(V.Fails.said(fs2, ks, c3, open), Nm.Trie.empty{}, k, b, said_bares(V.Tried.fails(t), book, open, w, x2, sf, ks, r, hr, ap, hk, ok), Tl.said_mem(fs2, f, ks, c3, open, Tl.R(k, b), m, Tl.failed_mem(f, ks, c3, open, j, k, b, sv, ec, (%Equal.cong(V.Heard, List<&2, V.Why>, z4 => Pa.Heard.why(z4), V.Core.heard(n, ds3), V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)}, eh) : Tl.Mem<V.Why{j, k, b}, _>; (+bs = V.Core.letters(n, ds3); +all = Pa.Heard.why(V.Core.heard(n, ds3)); +hr2 = Cs.letter_read(n, ds3, j, b, hl); %en22 : Tl.Mem<V.Why{j, _, b}, all>; Pa.heard_at(ds3, bs, j, w22 => Tl.Mem<w22, all>, 0n, Nil{}, True{}, d2, b, hd2, hr2, By.bool.of(V.Byte.is_one(b), one => {one == False{} : Bool}, e => K.ff({True{} == False{} : Bool}, (%Q.eq.of(Sd.Byte.to_u32(b), 49, Le.is_49(b, e)) : {Sl.Letter.refuses(_) == True{} : Bool}; hb)), e => {==}), Ru.letter_fits(n, ds3, j, b, hr2), Tl.every_mem(all)))), own_has(book, open, w, x2, sf, ks, r, hs, k, hk2, ran_known(book, open, w, x2, sf, asked, k, (%en : {Th.Names.has(Sl.Defs.names(ds3), _) == True{} : Bool}; at_name(ds3, j, d, hd)))), hb)), Ck.marks_empty(Tl.Key(k, b)))}); \{}}; \{}} : @at2: Sl.Def.at(ds3, j, k) -> Row(t, open, ks, k, b)}((d, (hd, en)))); \{}}; \{}} : @at3: Sl.Def.at(Ru.Ran(book, open, w, V.Tried.x(t), asked), j, k) -> Row(t, open, ks, k, b)}(at)}))}}}}}); \{}} : @m2: Cs.More<D.Instance{book, open}, w, V.Tried.x(t), q, r, asked> -> Tells(book, open, t, ks, r)}({\{Ru.Clean: +_ => +sh => +inn2 => (+i2 = {D.Instance{book, open} : D.Instance}; +ds2 = D.Defs.fill(book, open, w); +c2 = Pt.C(x, asked); +js2 = Cs.Js(i2, w, x, asked); +kn = H.Known(book); Cs.More{R.in_trans(r, Cs.Js(i2, w, x, ks), js2, hs, (+hc = R.in_trans(Pt.C(x, ks), R.Of(ds2, ks), js2, Pt.less(x, ds2, sf, ks), R.names_least(ds2, ks, js2, R.in_trans(ks, c2, js2, inn2, O.defs_tail(H.Kept(i2, w, c2), kn, c2, js2, O.in_self(js2))), (%fill_none(ds2) : {R.Closed(_, js2, js2) == True{} : Bool}; Cs.fill_closed(ds2, Nil{}, Nil{}, js2, apart_none(js2), (%H.outer_keep(i2, w, c2) : {Sl.Defs.within(_, js2) == True{} : Bool}; H.outer_within(i2, w, c2, Cs.rest_closed(book, open, w, x, sf, asked))))))); defs_out(D.Defs.keep(ds2, Pt.C(x, ks)), kn, Pt.C(x, ks), js2, keep_less(ds2, Pt.C(x, ks), js2, hc, (%H.outer_keep(i2, w, c2) : {Sl.Defs.within(_, js2) == True{} : Bool}; H.outer_within(i2, w, c2, Cs.rest_closed(book, open, w, x, sf, asked)))), hc))), Cs.js_within(book, open, w, x, sf, asked, sh), Cs.js_same(book, open, w, x, sf, asked, sh)}); \{}} : @cl2: Ru.Clean<book, open, w, x, ks, asked> -> Cs.More<D.Instance{book, open}, w, x, q, r, asked>}(cl))
