import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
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

# ks: the names that the question asks for. r: the least part of the law
type Ask<-book: Defs(), -open: Names(), -x: Sh.Shelf, -q: S.Question, -r: Names()> is Data:
  Ask{
    hr: O.In(Pt.C(x, Cs.Question.names(q)), r), ap: {Sl.Names.apart(r, open) == True{} : Bool}, hk: Go.Part.held(Cs.Question.names(q), x),
    kn: {Cs.Asked.known(q, Sl.Defs.names(book)) == True{} : Bool}, hq: {Sl.Question.within(q, r) == True{} : Bool}, hc: {Sl.Defs.within(D.Defs.keep(book, r), r) == True{} : Bool}}

def Least(book: Defs(), open: Names(), q: S.Question, r: Names()) -> Type:
  @js: Names() -> Sl.Holds(S.Instance{book, open}, q, js) -> {Th.Names.within(r, js) == True{} : Bool}

# the closed set of a run that has the names of the question, and no hole
def run_more(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +q: S.Question, +r: Names(), +kn: {Cs.Asked.known(q, Sl.Defs.names(book)) == True{} : Bool}, +hq: {Sl.Question.within(q, r) == True{} : Bool},
  least: Least(book, open, q, r), +asked: Names(), cl: Ru.Clean<book, open, w, x, Cs.Question.names(q), asked>) -> Cs.More<S.Instance{book, open}, w, x, q, r, asked>:
  match cl:
    case Ru.Clean{_, sh, inn}:
      +js = Cs.Js(S.Instance{book, open}, w, x, asked)
      Cs.more_in(book, open, w, x, sf, q, r, asked, kn, hq, least,
        Ru.in_cover(Cs.Question.names(q), js, Sl.Defs.names(book), R.in_trans(Cs.Question.names(q), Pt.C(x, asked), js, inn,
          O.defs_tail(H.Kept(S.Instance{book, open}, w, Pt.C(x, asked)), H.Known(book), Pt.C(x, asked), js, O.in_self(js)))), sh)

# a def of the least part is in the part of the question
def own_has(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hs: O.In(r, Cs.Js(S.Instance{book, open}, w, x, ks)), +k: Name(), +hk: {Th.Names.has(r, k) == True{} : Bool},
  +hb: {Th.Names.has(Sl.Defs.names(book), k) == True{} : Bool}) -> {Y.Marks.has(k, V.Part.s(V.Names.part(ks, x))) == True{} : Bool}:
  +c = Pt.C(x, ks)
  %Equal.sym(V.Part, V.Names.part(ks, x), V.Part.of(c), Pt.part_is(x, D.Defs.fill(book, open, w), sf, ks)) : {Y.Marks.has(k, V.Part.s(_)) == True{} : Bool}
  %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {_ == True{} : Bool}
  %O.defs_same(H.Kept(S.Instance{book, open}, w, c), H.Known(book), c, k, H.is_known(book, k, hb)) : {_ == True{} : Bool}
  O.has_in(r, Cs.Js(S.Instance{book, open}, w, x, ks), k, hs, hk)

def ran_known(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +asked: Names(), +k: Name(), hk: {Th.Names.has(Sl.Defs.names(Ru.Ran(book, open, w, x, asked)), k) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(book), k) == True{} : Bool}:
  O.has_in(Sl.Defs.names(Ru.Ran(book, open, w, x, asked)), Sl.Defs.names(book), k, Fd.kept_names(S.Instance{book, open}, w, x, sf, asked), hk)

def at_name(ds: Defs(), j: Nat, +d: Bk.Def, h: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) -> {Th.Names.has(Sl.Defs.names(ds), La.Def.name(d)) == True{} : Bool}:
  match ds j:
    case Nil{} _:
      K.none.some(Bk.Def, {False{} == True{} : Bool}, d, h)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} 0n:
      %K.some.inj(Bk.Def, Bk.Def{k, T, v, o}, d, h) : {Th.Names.has(Sl.Defs.names(Con{Bk.Def{k, T, v, o}, rest}), La.Def.name(_)) == True{} : Bool}
      Ls.or_left(Sd.Name.is_eq(k, k), Th.Names.has(Sl.Defs.names(rest), k), Np.name.refl(k))
    case Con{Bk.Def{+k, _, _, _}, +rest} 1n+p:
      Ls.or_right(Sd.Name.is_eq(k, La.Def.name(d)), Th.Names.has(Sl.Defs.names(rest), La.Def.name(d)), at_name(rest, p, d, h))

def told_name(+ds: Defs(), +j: Nat, +k: Name(), at: Sp.Def.At<ds, j, k>) -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}:
  match at:
    case Sp.Def.At{+d, get, name}:
      %name : {Th.Names.has(Sl.Defs.names(ds), _) == True{} : Bool}
      at_name(ds, j, d, get)

# The sizes fit
# -------------

def or_no_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_no_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def calm_if(a: Bool, +k: Name(), -j: Nat, +b: Word(8n), +r: Names(), +s: Nm.Trie<Bool>, e: {Th.Names.has(r, k) == a : Bool}, hk: {Th.Names.has(r, k) == True{} : Bool} -> {Y.Marks.has(k, s) == True{} : Bool},
  h: {Bool.and(Y.Marks.has(k, s), Sl.Letter.gives_up(Sd.Byte.to_u32(b))) == False{} : Bool}) -> {Bool.or(Bool.not(a), Bool.not(Sl.Letter.gives_up(Sd.Byte.to_u32(b)))) == True{} : Bool}:
  match a:
    case True{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), Sl.Letter.gives_up(Sd.Byte.to_u32(b)), False{}, (%hk(e) : {Bool.and(_, Sl.Letter.gives_up(Sd.Byte.to_u32(b))) == False{} : Bool}; h))
    case False{}:
      {==}

def calm_all(why: List<&2, V.Why>, +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hs: O.In(r, Cs.Js(S.Instance{book, open}, w, x, ks)), +asked: Names(),
  wk: H.Whys(Ru.Ran(book, open, w, x, asked), why), +h: {V.Whys.gave_up(why, V.Part.s(V.Names.part(ks, x))) == False{} : Bool}) -> Sp.Every(V.Why, why, w => Cs.Calm(r, w)):
  match why wk:
    case Nil{} _:
      Unit{}
    case Con{V.Why{+j, +k, +b}, +rest} Sp.And{Sp.And{+at, _}, wk}:
      +s = V.Part.s(V.Names.part(ks, x))
      +a = Bool.and(Y.Marks.has(k, s), Sl.Letter.gives_up(Sd.Byte.to_u32(b)))
      Sp.And{
        calm_if(Th.Names.has(r, k), k, j, b, r, s, {==}, y => own_has(book, open, w, x, sf, ks, r, hs, k, y, ran_known(book, open, w, x, sf, asked, k, told_name(Ru.Ran(book, open, w, x, asked), j, k, at))), or_no_l(a, V.Whys.gave_up(rest, s), h)),
        calm_all(rest, book, open, w, x, sf, ks, r, hs, asked, wk, or_no_r(a, V.Whys.gave_up(rest, s), h))}

def large(step: Nat, -ds: Defs(), le: Ru.Le(2n, step)) -> {V.Sizes.of(step, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}:
  match step:
    case 0n:
      K.ff({V.Sizes.of(0n, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}, le)
    case 1n+0n:
      K.ff({V.Sizes.of(1n, ds) == Sl.Sizes{24, 24, 24, 24} : Sl.Sizes}, le)
    case 1n+(1n+_):
      {==}

def size_fit(-why: List<&2, V.Why>, +step: Nat, +ds: Defs(), +r: Names(), -c: V.Part, +ec: {Pa.Heard.why(V.Core.heard(V.Sizes.of(step, ds), ds)) == why : List<&2, V.Why>}, z: Ru.Size<step, ds, why, c>,
  wk: H.Whys(ds, why), go: {V.Whys.gave_up(why, V.Part.s(c)) == False{} : Bool} -> H.Whys(ds, why) -> Sp.Every(V.Why, why, w => Cs.Calm(r, w))) -> Sl.Sizes.Fit(V.Sizes.of(step, ds), ds, r):
  match z:
    case Ru.Size.large{le}:
      Inr{large(step, ds, le)}
    case Ru.Size.whole{hf, en}:
      Inl{Cs.letters_calm(V.Sizes.of(step, ds), ds, r, hf, (%Equal.sym(List<&2, V.Why>, Pa.Heard.why(V.Core.heard(V.Sizes.of(step, ds), ds)), why, ec) : Sp.Every(V.Why, _, w => Cs.Calm(r, w)); go(en, wk)))}

# What the run says of right defs
# -------------------------------

def fit_or(b: Bool, +n: Sl.Sizes, +ds: Defs(), +r: Names(), e: {Nu.fits(32n, Ru.Len(ds)) == b : Bool}, z: Ru.Room<ds, r>, l: Sl.Letters(True{}, n, ds, r, Ru.Len(ds))) -> {Nu.fits(32n, Ru.Len(ds)) == True{} : Bool}:
  match b z:
    case True{} _:
      e
    case False{} Ru.Room.fits{hf}:
      hf
    case False{} Ru.Room.own{hn}:
      Ru.huge_at({Nu.fits(32n, Ru.Len(ds)) == True{} : Bool}, Ru.Len(ds), n, ds, r, {==}, e, hn, l)

def not_in(b: Bool, +c: Names(), +r: Names(), +k: Name(), +hc: O.In(c, r), x: {Th.Names.has(r, k) == False{} : Bool}, e: {Th.Names.has(c, k) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Th.Names.has(r, k), False{}, Equal.sym(Bool, Th.Names.has(r, k), True{}, O.has_in(c, r, k, hc, e)), x)
    case False{}:
      {==}

# no letter speaks of a def of the question
def no_meet(why: List<&2, V.Why>, +r: Names(), +c: Names(), +hc: O.In(c, r), a: Sp.Every(V.Why, why, w => Cs.Quiet(r, w))) -> {V.Whys.meet(why, V.Marks.of(c)) == False{} : Bool}:
  match why a:
    case Nil{} _:
      {==}
    case Con{V.Why{_, +k, _}, +rest} Sp.And{x, a}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(c)), Th.Names.has(c, k), Ck.marks(c, k)) : {Bool.or(_, V.Whys.meet(rest, V.Marks.of(c))) == False{} : Bool}
      %Equal.sym(Bool, Th.Names.has(c, k), False{}, not_in(Th.Names.has(c, k), c, r, k, hc, x, {==})) : {Bool.or(_, V.Whys.meet(rest, V.Marks.of(c))) == False{} : Bool}
      no_meet(rest, r, c, hc, a)

def clears_if(f: V.Failed, +ks: Names(), +c: V.Part, hs: {Ls.Failed.sure(f) == True{} : Bool}, hi: {Y.Names.in(ks, V.Part.s(V.Job.p(V.Failed.j(f)))) == True{} : Bool}, hm: {V.Whys.meet(Ls.Failed.why(f), V.Part.s(c)) == False{} : Bool}) -> {V.Failed.clears(f, ks, c) == True{} : Bool}:
  match f:
    case V.Failed{V.Job{_, +p, _, _, _, _}, +why, +sure}:
      K.and.i(sure, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Part.s(c)))), hs,
        K.and.i(Y.Names.in(ks, V.Part.s(p)), Bool.not(V.Whys.meet(why, V.Part.s(c))), hi, Equal.cong(Bool, Bool, z => Bool.not(z), V.Whys.meet(why, V.Part.s(c)), False{}, hm)))

# What the answer to the question holds
# -------------------------------------

def Clears(t: V.Tried, +ks: Names()) -> Data:
  {Bool.or(V.Parts.all(ks, V.Tried.parts(t)), V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}

def Row(+t: V.Tried, +open: Names(), +ks: Names(), +k: Name(), b: Word(8n)) -> Type:
  +c = V.Names.part(ks, V.Tried.x(t))
  Sigma<{V.Fails.told(V.Tried.fails(t), ks, c, open) == True{} : Bool}, _ => Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, c, open), Tl.R(k, b))>

def Found(t: V.Tried, +ks: Names(), +r: Names(), +n: Sl.Sizes, +ds: Defs()) -> Type:
  Sl.Letters(True{}, n, ds, r, List.length(&2, Bk.Def, ds)) -> Clears(t, ks)

def Refused(+t: V.Tried, +open: Names(), +ks: Names(), +r: Names(), +n: Sl.Sizes, +ds: Defs()) -> Type:
  @j: Nat -> @+k: Name() -> @+b: Word(8n) -> {Th.Names.has(r, k) == True{} : Bool} -> Sl.Def.at(ds, j, k) -> {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>} -> {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool} ->
    Either<Clears(t, ks), Row(t, open, ks, k, b)>

def Tells(+book: Defs(), +open: Names(), +t: V.Tried, +ks: Names(), +r: Names()) -> Type:
  Sigma<Names(), js => Sigma<Sl.Holds.more(S.Instance{book, open}, r, js), _ => Sigma<Sl.Sizes, n => Sigma<
    Sl.Sizes.Fit(n, D.Defs.keep(book, js), r), _ => Sigma<Found(t, ks, r, n, D.Defs.keep(book, js)), _ => Refused(t, open, ks, r, n, D.Defs.keep(book, js))>>>>>

# with a clear answer, any run will do
def clear_tells(+book: Defs(), +open: Names(), +t: V.Tried, +ks: Names(), +r: Names(), +hc: {Sl.Defs.within(D.Defs.keep(book, r), r) == True{} : Bool}, +h: Clears(t, ks)) -> Tells(book, open, t, ks, r):
  Tuple{r, Tuple{Tuple{O.in_self(r), hc}, Tuple{Sl.Sizes{24, 24, 24, 24}, Tuple{Inr{{==}}, Tuple{_ => h, j => k => b => _ => _ => _ => _ => Inl{h}}}}}}

# What the last run says of right defs
def last_found(+t: V.Tried, +ks: Names(), +r: Names(), +c: Names(), +hc: O.In(c, r), +ep: {V.Names.part(ks, V.Tried.x(t)) == V.Part.of(c) : V.Part}, +f: V.Failed, +m: Ls.Among<f, V.Tried.fails(t)>, +n: Sl.Sizes, +ds: Defs(), +eh: {V.Core.heard(n, ds) == V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)} : V.Heard},
  +room: Ru.Room<ds, r>, +hi: {Y.Names.in(ks, V.Part.s(V.Job.p(V.Failed.j(f)))) == True{} : Bool}, +l: Sl.Letters(True{}, n, ds, r, List.length(&2, Bk.Def, ds))) -> Clears(t, ks):
  +hf = fit_or(Nu.fits(32n, Ru.Len(ds)), n, ds, r, {==}, room, l)
  +hs = {(%eh : {Le.Sure(_) == True{} : Bool}; To.sure_core(n, ds, hf)) : {Ls.Failed.sure(f) == True{} : Bool}}
  +fs = V.Tried.fails(t)
  Ls.or_right(V.Parts.all(ks, V.Tried.parts(t)), V.Fails.clear(fs, ks, V.Names.part(ks, V.Tried.x(t))), Tl.clear_mem(fs, f, ks, V.Names.part(ks, V.Tried.x(t)), m, clears_if(f, ks, V.Names.part(ks, V.Tried.x(t)), hs, hi,
    (%Equal.sym(V.Part, V.Names.part(ks, V.Tried.x(t)), V.Part.of(c), ep) : {V.Whys.meet(Ls.Failed.why(f), V.Part.s(_)) == False{} : Bool};
     no_meet(Ls.Failed.why(f), r, c, hc, (%Equal.cong(V.Heard, List<&2, V.Why>, z => Pa.Heard.why(z), V.Core.heard(n, ds), V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)}, eh) : Sp.Every(V.Why, _, w => Cs.Quiet(r, w)); Cs.letters_quiet(n, ds, r, l)))))))

# What the last run says of a def that is wrong
# ---------------------------------------------

def refuse_not(one: Bool, +b: Word(8n), e: {V.Byte.is_one(b) == one : Bool}, h: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}) -> {one == False{} : Bool}:
  match one:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Q.eq.of(Sd.Byte.to_u32(b), 49, Le.is_49(b, e)) : {Sl.Letter.refuses(_) == True{} : Bool}; h))
    case False{}:
      {==}

def why_mem(+n: Sl.Sizes, +ds: Defs(), +j: Nat, +k: Name(), +b: Word(8n), +d: Bk.Def, +hd: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, +en: {La.Def.name(d) == k : Name()}, +hl: {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>},
  +hb: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}) -> Tl.Mem<V.Why{j, k, b}, Pa.Heard.why(V.Core.heard(n, ds))>:
  +bs = V.Core.letters(n, ds)
  +all = Pa.Heard.why(V.Core.heard(n, ds))
  +hr = Cs.letter_read(n, ds, j, b, hl)
  %en : Tl.Mem<V.Why{j, _, b}, all>
  Pa.heard_at(ds, bs, j, w => Tl.Mem<w, all>, 0n, Nil{}, True{}, d, b, hd, hr, refuse_not(V.Byte.is_one(b), b, {==}, hb), Ru.letter_fits(n, ds, j, b, hr), Tl.every_mem(all))

def last_refused(+t: V.Tried, +open: Names(), +ks: Names(), +f: V.Failed, +m: Ls.Among<f, V.Tried.fails(t)>, +hs: {V.Job.serves(V.Failed.j(f), ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, +ec: {Ru.Job.choices(V.Failed.j(f)) == Nil{} : List<&2, Sl.Choice>},
  +n: Sl.Sizes, +ds: Defs(), +eh: {V.Core.heard(n, ds) == V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)} : V.Heard}, +bare: Tl.Bares(V.Fails.said(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open)), +j: Nat, +k: Name(), +b: Word(8n), at: Sl.Def.at(ds, j, k),
  +hl: {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}, +hb: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool}, +hk: {Y.Marks.has(k, V.Part.s(V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}) -> Row(t, open, ks, k, b):
  match at:
    case Tuple{+d, Tuple{+hd, +en}}:
      +fs = V.Tried.fails(t)
      +c = V.Names.part(ks, V.Tried.x(t))
      Tuple{Tl.told_mem(fs, f, ks, c, open, m, hs), Tl.once_mem(V.Fails.said(fs, ks, c, open), Nm.Trie.empty{}, k, b, bare,
        Tl.said_mem(fs, f, ks, c, open, Tl.R(k, b), m, Tl.failed_mem(f, ks, c, open, j, k, b, hs, ec,
          (%Equal.cong(V.Heard, List<&2, V.Why>, z => Pa.Heard.why(z), V.Core.heard(n, ds), V.Heard{Ls.Failed.why(f), Ls.Failed.sure(f)}, eh) : Tl.Mem<V.Why{j, k, b}, _>; why_mem(n, ds, j, k, b, d, hd, en, hl, hb)), hk, hb)), Ck.marks_empty(Tl.Key(k, b)))}

# No hint of the question has a choice
# ------------------------------------

def bare_if(ok: Bool, +choices: List<&2, Sl.Choice>, +why: List<&2, V.Why>, +c: V.Part, no: {ok == True{} : Bool} -> {choices == Nil{} : List<&2, Sl.Choice>}) -> Tl.Bares(V.Failed.hints.if(ok, choices, why, c)):
  match ok:
    case True{}:
      %Equal.sym(List<&2, Sl.Choice>, choices, Nil{}, no({==})) : Tl.Bares(V.Failed.hints.if(True{}, _, why, c))
      Tl.whys_bare(why, V.Part.s(c), Nil{}, Unit{})
    case False{}:
      Unit{}

def serves_none(+book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, x),
  +asked: Names(), +p: V.Part, +old: V.Part, +step: Nat, +choices: List<&2, Sl.Choice>, +fit: Bool, ej: {V.Job{asked, p, old, step, choices, fit} == Sp.Job.over(asked, old, step, S.Instance{book, open}, x) : V.Job},
  hs: {V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, V.Names.part(ks, x), open) == True{} : Bool}) -> {choices == Nil{} : List<&2, Sl.Choice>}:
  +i = {S.Instance{book, open} : S.Instance}
  +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
  +e = Equal.trans(V.Job, j, Sp.Job.over(asked, old, step, i, x), Fd.Made(i, w, x, asked, old, step), ej, Fd.job_is(i, w, x, sf, asked, old, step))
  Equal.trans(List<&2, Sl.Choice>, choices, H.Chosen(i, w, Pt.C(x, asked)), Nil{}, Equal.cong(V.Job, List<&2, Sl.Choice>, z => Ru.Job.choices(z), j, Fd.Made(i, w, x, asked, old, step), e),
    Ru.clean_none(book, open, w, x, ks, asked, Ru.made_clean(V.Names.same(asked, ks), book, open, w, x, sf, ks, r, hr, ap, hk, asked, Fd.Fit(i, Ru.Ran(book, open, w, x, asked)), {==},
      (%e : {V.Job.serves(_, ks, V.Names.part(ks, x), open) == True{} : Bool}; hs))))

def said_bares(fs: Go.Fs(), +book: Defs(), +open: Names(), +w: Terms(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +hk: Go.Part.held(ks, x),
  ok: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(S.Instance{book, open}, w, x, f))) -> Tl.Bares(V.Fails.said(fs, ks, V.Names.part(ks, x), open)):
  match fs ok:
    case Nil{} _:
      Unit{}
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure}, +rest} Sp.And{Sp.And{Sp.And{ej, _}, _}, ok}:
      +c = V.Names.part(ks, x)
      +j = {V.Job{asked, p, old, step, choices, fit} : V.Job}
      Tl.app_bare(V.Failed.hints(V.Failed{j, why, sure}, ks, c, open), V.Fails.said(rest, ks, c, open),
        bare_if(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(j, ks, c, open)), choices, why, c,
          h => serves_none(book, open, w, x, sf, ks, r, hr, ap, hk, asked, p, old, step, choices, fit, ej, K.and.r(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(j, ks, c, open), h))),
        said_bares(rest, book, open, w, x, sf, ks, r, hr, ap, hk, ok))
