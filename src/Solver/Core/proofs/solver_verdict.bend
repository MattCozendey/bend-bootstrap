import Base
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
import ../shelf.bend as Sh
import ../turns.bend as T
import ../ones.bend as On
import ./edit_refs.bend as R
import ./run_clear.bend as Cr
import ./solver_failed.bend as Fd
import ./solver_fill.bend as Fi
import ./solver_flat.bend as Fl
import ./solver_goals.bend as Go
import ./solver_heads.bend as Hh
import ./solver_hints.bend as H
import ./solver_jobs.bend as Jb
import ./solver_judged.bend as Jd
import ./solver_part.bend as Pt
import ./solver_plain.bend as Pl
import ./solver_run.bend as Rn
import ./solver_trial.bend as Tr
import ./solver_whole.bend as Wh
import ./solver_typed.bend as Ty
import ./solver_work.bend as W

# What a try comes to
# ===================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Parts() -> Data:
  List<&2, V.Part>

def Open(+i: S.Instance) -> Fi.Names():
  Sl.Instance.open(i)

def G(+i: S.Instance) -> Fi.World():
  V.World.given(Sl.Instance.open(i), Old.Instance.book(i))

type Given<-i: S.Instance, -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News(), -ps: Parts()> is Data:
  Given{b: Tr.Base<i, G(i), x0, all, new>, fg: Is(T.Goals.fit(Sp.News.defs(new), Sp.Names.marked(i))), hp: Pl.Parts.In(Tr.Filled(i, G(i)), ps)}

# the state, the part and what was accepted, as the try has them
def T1(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ps: Parts()) -> V.Tried:
  V.Tried{V.World.with(Open(i), G(i), all), Tr.X1(x0, all, new), Tr.Plain(i, ps), Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}

def P1(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> V.Part:
  Pt.P(Tr.X1(x0, all, new), Tr.Asked(ks, new))

def Old1(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), step: Nat) -> V.Part:
  V.Part.known(step, Tr.Plain(i, ps), Nm.Trie.empty{}, P1(x0, all, new, ks))

def Heads(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> Fi.Names():
  T.Names.in(Tr.Left(i, all, new), P1(x0, all, new, ks))

def Ds(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> Fi.Defs():
  V.Part.book(P1(x0, all, new, ks), Tr.X1(x0, all, new))

def Raw(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +heads: Fi.Names(), +plain: Bool) -> Fi.Defs():
  Sl.Defs.headed(Ds(x0, all, new, ks), heads, plain)

def base(-i: S.Instance, -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News(), -ps: Parts(), s: Given<i, x0, all, new, ps>) -> Tr.Base<i, G(i), x0, all, new>:
  match s:
    case Given{b, fg, hp}:
      b

def part_of(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), b: Tr.Base<i, G(i), x0, all, new>) -> {P1(x0, all, new, ks) == V.Part.of(Tr.Cs(x0, all, new, ks)) : V.Part}:
  Pt.part_is(Tr.X1(x0, all, new), Tr.Dw(i, G(i), all, new), Tr.Shelf.now(i, G(i), x0, all, new, b), Tr.Asked(ks, new))

def raw_is(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +heads: Fi.Names(), +plain: Bool, +b: Tr.Base<i, G(i), x0, all, new>, eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) -> {Raw(x0, all, new, ks, heads, plain) == Tr.Tb(i, G(i), x0, all, new, ks, plain) : Fi.Defs()}:
  +c = Tr.Cs(x0, all, new, ks)
  %eh : {Raw(x0, all, new, ks, _, plain) == Tr.Tb(i, G(i), x0, all, new, ks, plain) : Fi.Defs()}
  %part_of(i, x0, all, new, ks, b) : {Raw(x0, all, new, ks, Heads(i, x0, all, new, ks), plain) == Pl.Book(Tr.Dw(i, G(i), all, new), c, T.Names.in(Tr.Left(i, all, new), _), plain) : Fi.Defs()}
  Equal.cong(Fi.Defs(), Fi.Defs(), x => Sl.Defs.headed(x, Heads(i, x0, all, new, ks), plain), Ds(x0, all, new, ks), D.Defs.keep(Tr.Dw(i, G(i), all, new), c),
    Pt.book_is(Tr.X1(x0, all, new), Tr.Dw(i, G(i), all, new), Tr.Shelf.now(i, G(i), x0, all, new, b), Tr.Asked(ks, new)))

# what the core says of the book is right
def heard_ok(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +heads: Fi.Names(), +plain: Bool, +step: Nat, +b: Tr.Base<i, G(i), x0, all, new>, +eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) ->
  Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, T.Core.sized(step, Raw(x0, all, new, ks, heads, plain), Old1(i, x0, all, new, ks, ps, step))):
  +c = Tr.Cs(x0, all, new, ks)
  +tb = Tr.Tb(i, G(i), x0, all, new, ks, plain)
  +old = Tr.Known(i, ps, c, step)
  %Equal.sym(Fi.Defs(), Raw(x0, all, new, ks, heads, plain), tb, raw_is(i, x0, all, new, ks, heads, plain, b, eh)) : Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, T.Core.sized(step, _, Old1(i, x0, all, new, ks, ps, step)))
  %Equal.sym(V.Part, P1(x0, all, new, ks), V.Part.of(c), part_of(i, x0, all, new, ks, b)) : Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, T.Core.sized(step, tb, V.Part.known(step, Tr.Plain(i, ps), Nm.Trie.empty{}, _)))
  %Tr.known_marked(step, i, ps, c) : Rn.Heard.Ok(tb, _, T.Core.sized(step, tb, old))
  Rn.part_heard(V.Sizes.of(step, tb), tb, old, Wh.whole_read(V.Sizes.of(step, tb), tb))

# A best result
# -------------

def partial_lasts(i: S.Instance, all: Fi.Choices(), new: Fi.News()) -> Is(V.Hint.lasts(T.Partial.of(i, all, new))):
  match all new:
    case Nil{} Nil{}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Con{_, _}:
      {==}

# each goal has a type, by what the core said of it behind the defs of the try
def Typed(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool) -> Data:
  Sp.Goals.Typed(Raw(x0, all, new, ks, Heads(i, x0, all, new, ks), plain), T.Goals.free(i, new), new)

def best_at(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool, b: Tr.Base<i, G(i), x0, all, new>, fg: Is(T.Goals.fit(Sp.News.defs(new), Sp.Names.marked(i))), w: Tr.Whole.In(i, G(i), x0, all, new, ks, plain), ty: Typed(i, x0, all, new, ks, plain)) -> Sp.Partial.Of<i, ks, T.Partial.of(i, all, new)>:
  match b:
    case Tr.Base{en, sf, ha, hw, hp, hn}:
      Sp.Partial.Of{x0, sf, all, new, plain, ha, hp, hw, fg, {==}, w, ty}

def best_ok(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +s: Given<i, x0, all, new, ps>,
  h: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, V.Heard{why, True{}}), hn: Is(T.Whys.none(T.Whys.out(why, Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks))))), ty: Typed(i, x0, all, new, ks, plain)) -> Sp.Partial.Of<i, ks, T.Partial.of(i, all, new)>:
  match s:
    case Given{+b, fg, +hp}:
      best_at(i, x0, all, new, ks, plain, b, fg, Tr.whole(i, G(i), x0, all, new, ks, ps, plain, step, why, b, hp, h, hn), ty)

# With goals
# ----------

def heads_is(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +heads: Fi.Names(), b: Tr.Base<i, G(i), x0, all, new>, eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) -> {heads == Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)) : Fi.Names()}:
  Equal.trans(Fi.Names(), heads, Heads(i, x0, all, new, ks), Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)), Equal.sym(Fi.Names(), Heads(i, x0, all, new, ks), heads, eh),
    Equal.cong(V.Part, Fi.Names(), p => T.Names.in(Tr.Left(i, all, new), p), P1(x0, all, new, ks), V.Part.of(Tr.Cs(x0, all, new, ks)), part_of(i, x0, all, new, ks, b)))

# what was said when the answer is not a better result
def none_ok(more: Bool, hs: List<&2, Sl.Hint>, +i: S.Instance, -ks: Fi.Names(), -stay: V.Best, -split: V.Best, h: H.Listed(i, hs)) -> Jd.Good(i, ks, stay, split, T.Judged.none(more, hs)):
  match more:
    case True{}:
      Unit{}
    case False{}:
      h

def split_if(b: Bool, +i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +n: U32, +heads: Fi.Names(), +stay: V.Best, +split: V.Best, s: Given<i, x0, all, new, ps>,
  h: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, V.Heard{why, True{}}), eh: {heads == Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)) : Fi.Names()}, en: Is(T.Whys.none(T.Whys.out(why, heads))), ty: Is(b) -> Typed(i, x0, all, new, ks, plain)) ->
  Jd.Good(i, ks, stay, split, T.Judged.split.if(b, T.Best.of(True{}, n, i, all, new))):
  match b:
    case True{}:
      Sp.And{best_ok(i, x0, all, new, ks, ps, plain, step, why, s, h, (%eh : Is(T.Whys.none(T.Whys.out(why, _))); en), ty({==})), partial_lasts(i, all, new)}
    case False{}:
      Unit{}

def goals_if(ok: Bool, sure: Bool, none: Bool, le: Bool, +i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +n: U32, +more: Bool, +heads: Fi.Names(), -typed: Unit -> Bool, +tb: Bool, +et: {tb == typed(Unit{}) : Bool}, +stay: V.Best, +split: V.Best, s: Given<i, x0, all, new, ps>,
  h: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, V.Heard{why, sure}), eh: {heads == Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)) : Fi.Names()}, ty: Is(tb) -> Typed(i, x0, all, new, ks, plain), en: {T.Whys.none(T.Whys.out(why, heads)) == none : Bool}, e: {Bool.and(sure, Bool.and(none, le)) == ok : Bool}) ->
  Jd.Good(i, ks, stay, split, T.Judged.if(ok, u => T.Judged.split.if(typed(u), T.Best.of(True{}, n, i, all, new)), more, Nil{})):
  match ok sure none:
    case False{} _ _:
      none_ok(more, Nil{}, i, ks, stay, split, Unit{})
    case True{} False{} _:
      K.ff(Jd.Good(i, ks, stay, split, T.Judged.split.if(typed(Unit{}), T.Best.of(True{}, n, i, all, new))), e)
    case True{} True{} False{}:
      K.ff(Jd.Good(i, ks, stay, split, T.Judged.split.if(typed(Unit{}), T.Best.of(True{}, n, i, all, new))), e)
    case True{} True{} True{}:
      %et : Jd.Good(i, ks, stay, split, T.Judged.split.if(_, T.Best.of(True{}, n, i, all, new)))
      split_if(tb, i, x0, all, new, ks, ps, plain, step, why, n, heads, stay, split, s, h, eh, en, ty)

def goals_ok(x: V.Heard, +i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +heads: Fi.Names(), -typed: Unit -> Bool, +tb: Bool, +et: {tb == typed(Unit{}) : Bool}, +stay: V.Best, +split: V.Best, s: Given<i, x0, all, new, ps>,
  h: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, x), eh: {heads == Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)) : Fi.Names()}, ty: Is(tb) -> Typed(i, x0, all, new, ks, plain)) ->
  Jd.Good(i, ks, stay, split, T.Judged.goals(x, heads, all, new, typed, step, i, split)):
  match x:
    case V.Heard{+why, +sure}:
      +out = T.Whys.out(why, heads)
      +n = T.Whys.count(out, heads)
      goals_if(Bool.and(sure, Bool.and(T.Whys.none(out), U32.is_le(n, T.Best.n(split)))), sure, T.Whys.none(out), U32.is_le(n, T.Best.n(split)), i, x0, all, new, ks, ps, plain, step, why, n, T.Step.more(step, out, V.Marks.of(Sh.Choices.names(all))), heads, typed, tb, et, stay, split, s, h, eh, ty, {==}, {==})

# With holes that have no body
# ----------------------------

def wins(+whole: Bool, told: Bool, +n: U32, +i: S.Instance, +all: Fi.Choices(), was: V.Best, et: {T.Best.is_told(was) == told : Bool}, h: Is(Bool.or(whole, Bool.not(told)))) -> Jd.Wins(was, T.Best.of(whole, n, i, all, Nil{})):
  match whole told:
    case True{} _:
      partial_lasts(i, all, Nil{})
    case False{} False{}:
      et
    case False{} True{}:
      K.ff(Jd.Wins(was, V.Best{n, None{}}), h)

def stay_ok(sure: Bool, none: Bool, +i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +n: U32, s: Given<i, x0, all, Nil{}, ps>,
  h: Tr.Tried(i, G(i), x0, all, Nil{}, ks, ps, plain, step, V.Heard{why, sure}), en: {T.Whys.none(T.Whys.out(why, Tr.Heads(i, all, Nil{}, Tr.Cs(x0, all, Nil{}, ks)))) == none : Bool}) -> Sp.Best.Ok(i, ks, T.Best.of(Bool.and(sure, none), n, i, all, Nil{})):
  match sure none:
    case True{} True{}:
      best_ok(i, x0, all, Nil{}, ks, ps, plain, step, why, s, h, en, Unit{})
    case True{} False{}:
      Unit{}
    case False{} _:
      Unit{}

def names_ha(-i: S.Instance, -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News(), -ps: Parts(), s: Given<i, x0, all, new, ps>) -> Pl.In(Sh.Choices.names(all), Open(i)):
  match s:
    case Given{Tr.Base{_, _, ha, _, _, _}, _, _}:
      ha

def heads_if(ok: Bool, +a: Bool, +b: Bool, +sure: Bool, +i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +n: U32, +more: Bool, +heads: Fi.Names(), +hints: List<&2, Sl.Hint>, +stay: V.Best, +split: V.Best, +s: Given<i, x0, all, Nil{}, ps>,
  h: Tr.Tried(i, G(i), x0, all, Nil{}, ks, ps, plain, step, V.Heard{why, sure}), eh: {heads == Tr.Heads(i, all, Nil{}, Tr.Cs(x0, all, Nil{}, ks)) : Fi.Names()}, hl: H.Listed(i, hints),
  +e: {Bool.and(a, Bool.and(b, Bool.or(Bool.and(sure, T.Whys.none(T.Whys.out(why, heads))), Bool.not(T.Best.is_told(stay))))) == ok : Bool}) ->
  Jd.Good(i, ks, stay, split, T.Judged.if(ok, u => T.Judged.stays{all, T.Best.of(Bool.and(sure, T.Whys.none(T.Whys.out(why, heads))), n, i, all, Nil{}), hints}, more, hints)):
  match ok:
    case False{}:
      none_ok(more, hints, i, ks, stay, split, hl)
    case True{}:
      +whole = Bool.and(sure, T.Whys.none(T.Whys.out(why, heads)))
      +c = Bool.or(whole, Bool.not(T.Best.is_told(stay)))
      Sp.And{names_ha(i, x0, all, Nil{}, ps, s), Sp.And{
        (%Equal.sym(Fi.Names(), heads, Tr.Heads(i, all, Nil{}, Tr.Cs(x0, all, Nil{}, ks)), eh) : Sp.Best.Ok(i, ks, T.Best.of(Bool.and(sure, T.Whys.none(T.Whys.out(why, _))), n, i, all, Nil{}))
          stay_ok(sure, T.Whys.none(T.Whys.out(why, Tr.Heads(i, all, Nil{}, Tr.Cs(x0, all, Nil{}, ks)))), i, x0, all, ks, ps, plain, step, why, n, s, h, {==})),
        Sp.And{wins(whole, T.Best.is_told(stay), n, i, all, stay, {==}, K.and.r(b, c, K.and.r(a, Bool.and(b, c), e))), hl}}}

# the hints of what the core said
def heads_hints(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +plain: Bool, +why: List<&2, V.Why>, +heads: Fi.Names(), s: Tr.Base<i, G(i), x0, all, Nil{}>, x: Hh.Whys(Sl.Defs.headed(Ds(x0, all, Nil{}, ks), heads, plain), why), eh: {Heads(i, x0, all, Nil{}, ks) == heads : Fi.Names()}) ->
  H.Listed(i, T.Whys.hints(T.Whys.out(why, heads), heads, plain, Ds(x0, all, Nil{}, ks), Open(i))):
  match s:
    case Tr.Base{+en, +sf, +ha, +hw, +hp, +hn}:
      +w = V.World.with(Open(i), G(i), all)
      +x1 = Tr.X1(x0, all, Nil{})
      +sf1 : Sp.Shelf.For<x1, Tr.Filled(i, w)> = (%Equal.sym(Fi.Defs(), Tr.Filled(i, w), Tr.Dw(i, G(i), all, Nil{}), Fi.fill_with(i, G(i), all, en, ha)) : Sp.Shelf.For<x1, _>; Tr.Shelf.now(i, G(i), x0, all, Nil{}, Tr.Base{en, sf, ha, hw, hp, hn}))
      +c = Pt.C(x1, Tr.Asked(ks, Nil{}))
      +eb : {Ds(x0, all, Nil{}, ks) == H.Kept(i, w, c) : Fi.Defs()} = Pt.book_is(x1, Tr.Filled(i, w), sf1, Tr.Asked(ks, Nil{}))
      +ho : Pl.In(heads, Open(i)) = (%eh : Pl.In(_, Open(i)); Tr.in_within(Tr.Left(i, all, Nil{}), P1(x0, all, Nil{}, ks), Open(i), Tr.join_in(V.Names.left(Open(i), Sh.Choices.names(all)), Nil{}, Open(i), Tr.left_in(Open(i), Sh.Choices.names(all)), {==})))
      %Equal.sym(Fi.Defs(), Ds(x0, all, Nil{}, ks), H.Kept(i, w, c), eb) : H.Listed(i, T.Whys.hints(T.Whys.out(why, heads), heads, plain, _, Open(i)))
      Hh.hints_ok(why, i, w, c, heads, plain, Fd.closed_at(i, w, x1, sf1, Tr.Asked(ks, Nil{})), ho, Pl.in_two(heads, Open(i), Tr.Own(i), ho, hw), Fd.kept_names(i, w, x1, sf1, Tr.Asked(ks, Nil{})),
        (%eb : Hh.Whys(Sl.Defs.headed(_, heads, plain), why); x))

def heads_ok(x: V.Heard, +i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +heads: Fi.Names(), +stay: V.Best, +split: V.Best, +s: Given<i, x0, all, Nil{}, ps>,
  +h: Tr.Tried(i, G(i), x0, all, Nil{}, ks, ps, plain, step, x), xs: Hh.Whys(Sl.Defs.headed(Ds(x0, all, Nil{}, ks), heads, plain), Fd.Heard.why(x)), +eh: {Heads(i, x0, all, Nil{}, ks) == heads : Fi.Names()}) ->
  Jd.Good(i, ks, stay, split, T.Judged.heads(x, heads, all, plain, Ds(x0, all, Nil{}, ks), step, i, stay)):
  match x:
    case V.Heard{+why, +sure}:
      +out = T.Whys.out(why, heads)
      +n = T.Whys.count(out, heads)
      +bodies = V.Marks.of(Sh.Choices.names(all))
      +a = Bool.and(sure, Bool.not(V.Whys.meet(out, bodies)))
      +b = U32.is_lt(n, T.Best.n(stay))
      +hints = T.Whys.hints(out, heads, plain, Ds(x0, all, Nil{}, ks), Open(i))
      heads_if(Bool.and(a, Bool.and(b, Bool.or(Bool.and(sure, T.Whys.none(out)), Bool.not(T.Best.is_told(stay))))), a, b, sure, i, x0, all, ks, ps, plain, step, why, n, T.Step.more(step, out, bodies), heads, hints, stay, split, s, h,
        heads_is(i, x0, all, Nil{}, ks, heads, base(i, x0, all, Nil{}, ps, s), eh), heads_hints(i, x0, all, ks, plain, why, heads, base(i, x0, all, Nil{}, ps, s), xs, eh), {==})

# With a body for each hole
# -------------------------

def W1(+i: S.Instance, +all: Fi.Choices()) -> Fi.World():
  V.World.with(Open(i), G(i), all)

def tried_one(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ps: Parts(), s: Given<i, x0, all, Nil{}, ps>) -> Sp.Tried.Ok(i, T1(i, x0, all, Nil{}, ps)):
  match s:
    case Given{Tr.Base{+en, +sf, +ha, +hw, +hp, +hn}, _, +hs}:
      +ed = Equal.sym(Fi.Defs(), Tr.Filled(i, W1(i, all)), Tr.Dw(i, G(i), all, Nil{}), Fi.fill_with(i, G(i), all, en, ha))
      +b = {Tr.Base{en, sf, ha, hw, hp, hn} : Tr.Base<i, G(i), x0, all, Nil{}>}
      Sp.Tried.Of{Fi.with_length(Open(i), G(i), all, en), (%ed : Sp.Shelf.For<Tr.X1(x0, all, Nil{}), _>; Tr.Shelf.now(i, G(i), x0, all, Nil{}, b)),
        (%ed : Pl.Parts.In(_, Tr.Plain(i, ps)); Tr.parts_now(i, G(i), x0, all, Nil{}, ps, b, hs)), Unit{}, Unit{}, Unit{}, Unit{}}

def known_one(-i: S.Instance, -w: Fi.World(), -x: Sh.Shelf, -ps: Parts(), -os: Nm.Trie<On.One>, h: Sp.Tried.Ok(i, V.Tried{w, x, ps, os, Nil{}, Nil{}, Nm.Trie.empty{}})) -> Jb.Known<i, w, ps, os>:
  match h:
    case Sp.Tried.Of{_, _, a, b, _, _, _}:
      Jb.Known{a, b}

def fails_ok(t: V.Tried, +i: S.Instance, +ks: Fi.Names(), +p: V.Part, h: Sp.Tried.Ok(i, t)) -> H.Listed(i, V.Fails.hints(V.Tried.fails(t), ks, p, Open(i))):
  match t h:
    case V.Tried{+w, +x, +ps, +os, +fs, _, _} Sp.Tried.Of{_, sf, _, _, hs, _, _}:
      H.once_all(V.Fails.said(fs, ks, p, Open(i)), i, Nm.Trie.empty{}, Fd.said_true(fs, i, w, x, sf, ks, p, Open(i), hs))

def world_if(b: Bool, +t: V.Tried, +i: S.Instance, +ks: Fi.Names(), +p: V.Part, +stay: V.Best, +split: V.Best, +h: Sp.Tried.Ok(i, t), e: {V.Tried.has(t, ks) == b : Bool}) -> Jd.Good(i, ks, stay, split, T.Judged.world.if(b, t, ks, p, Open(i))):
  match b:
    case True{}:
      Sp.And{h, e}
    case False{}:
      +fs = V.Tried.fails(t)
      none_ok(Bool.not(V.Fails.are_last(fs, ks, p, Open(i))), V.Fails.hints(fs, ks, p, Open(i)), i, ks, stay, split, fails_ok(t, i, ks, p, h))

def world_ok(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +ps: Parts(), +step: Nat, +p: V.Part, +stay: V.Best, +split: V.Best, s: Given<i, x0, all, Nil{}, ps>) ->
  Jd.Good(i, ks, stay, split, T.Judged.world(V.Tried.run(V.Job.of(ks, step, i, Tr.X1(x0, all, Nil{}), Tr.Plain(i, ps), Nm.Trie.empty{}), T1(i, x0, all, Nil{}, ps)), ks, p, Open(i))):
  +x1 = Tr.X1(x0, all, Nil{})
  +pl = Tr.Plain(i, ps)
  +t = T1(i, x0, all, Nil{}, ps)
  +j = V.Job.of(ks, step, i, x1, pl, Nm.Trie.empty{})
  +h : Sp.Tried.Ok(i, t) = tried_one(i, x0, all, ps, s)
  +t2 = V.Tried.run(j, t)
  world_if(V.Tried.has(t2, ks), t2, i, ks, p, stay, split, W.run_ok(j, i, t, Jb.job_of(ks, step, i, W1(i, all), x1, pl, Nm.Trie.empty{}, known_one(i, W1(i, all), x1, pl, Nm.Trie.empty{}, h)), h), {==})

# Any try
# -------

def whys_now(+n: Sl.Sizes, +ds: Fi.Defs(), +old: V.Part) -> Hh.Whys(ds, Fd.Heard.why(V.Part.heard(n, ds, old))):
  Fd.heard_whys(ds, Rn.Part.s(old), V.Part.heard(n, ds, old), V.Part.heard(n, ds, old), {==}, Rn.part_heard(n, ds, old, Wh.whole_read(n, ds)))

def judge_ok(new: Fi.News(), heads: Fi.Names(), +i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +ps: Parts(), +step: Nat, +stay: V.Best, +split: V.Best, +s: Given<i, x0, all, new, ps>, +eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) ->
  Jd.Good(i, ks, stay, split, T.Trial.judge(T.Trial{all, new, T1(i, x0, all, new, ps), P1(x0, all, new, ks), Old1(i, x0, all, new, ks, ps, step), heads, step}, ks, i, stay, split)):
  match new heads:
    case Nil{} Nil{}:
      world_ok(i, x0, all, ks, ps, step, P1(x0, all, Nil{}, ks), stay, split, s)
    case Nil{} Con{+h, +hs}:
      +ds = Ds(x0, all, Nil{}, ks)
      +plain = T.Choices.opaque(all, ds)
      +hd = Sl.Defs.headed(ds, Con{h, hs}, plain)
      +old = Old1(i, x0, all, Nil{}, ks, ps, step)
      heads_ok(T.Core.sized(step, hd, old), i, x0, all, ks, ps, plain, step, Con{h, hs}, stay, split, s,
        heard_ok(i, x0, all, Nil{}, ks, ps, Con{h, hs}, plain, step, base(i, x0, all, Nil{}, ps, s), eh),
        whys_now(V.Sizes.of(step, hd), hd, old), eh)
    case Con{+g, +gs} heads:
      +heads = heads
      +new = {Con{g, gs} : Fi.News()}
      +plain = T.Choices.opaque(all, Ds(x0, all, new, ks))
      +hd = Raw(x0, all, new, ks, heads, plain)
      +n = V.Sizes.of(step, hd)
      goals_ok(T.Core.sized(step, hd, Old1(i, x0, all, new, ks, ps, step)), i, x0, all, new, ks, ps, plain, step, heads, u => T.Goals.typed(new, n, hd, T.Goals.free(i, new)), T.Goals.typed(new, n, hd, T.Goals.free(i, new)), {==}, stay, split, s,
        heard_ok(i, x0, all, new, ks, ps, heads, plain, step, base(i, x0, all, new, ps, s), eh), heads_is(i, x0, all, new, ks, heads, base(i, x0, all, new, ps, s), eh),
        ht => (%Equal.sym(Fi.Names(), Heads(i, x0, all, new, ks), heads, eh) : Sp.Goals.Typed(Raw(x0, all, new, ks, _, plain), T.Goals.free(i, new), new); Ty.typed_ok(new, n, hd, T.Goals.free(i, new), ht)))
