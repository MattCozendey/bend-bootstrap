import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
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
import ../../../Shared/proofs/split.bend as By

# What a try comes to
# ===================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Parts() -> Data:
  List<&2, V.Part>

def Open(+i: D.Instance) -> Fi.Names():
  Sl.Instance.open(i)

def G(+i: D.Instance) -> Fi.World():
  V.World.given(Sl.Instance.open(i), Sl.Instance.book(i))

type Given<-i: D.Instance, -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News(), -ps: Parts()> is Data:
  Given{b: Tr.Base<i, G(i), x0, all, new>, fg: Is(T.Goals.fit(Sp.News.defs(new), Sp.Names.marked(i))), hp: Pl.Parts.In(Tr.Filled(i, G(i)), ps)}

# the state, the part and what was accepted, as the try has them
def T1(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ps: Parts()) -> V.Tried:
  V.Tried{V.World.with(Open(i), G(i), all), Tr.X1(x0, all, new), Tr.Plain(i, ps), Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}

def P1(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> V.Part:
  Pt.P(Tr.X1(x0, all, new), Tr.Asked(ks, new))

def Old1(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), step: Nat) -> V.Part:
  V.Part.known(step, Tr.Plain(i, ps), Nm.Trie.empty{}, P1(x0, all, new, ks))

def Heads(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> Fi.Names():
  T.Names.in(Tr.Left(i, all, new), P1(x0, all, new, ks))

def Ds(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names()) -> Fi.Defs():
  V.Part.book(P1(x0, all, new, ks), Tr.X1(x0, all, new))

def Raw(+x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +heads: Fi.Names(), +plain: Bool) -> Fi.Defs():
  Sl.Defs.headed(Ds(x0, all, new, ks), heads, plain)

def base(-i: D.Instance, -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News(), -ps: Parts(), s: Given<i, x0, all, new, ps>) -> Tr.Base<i, G(i), x0, all, new>:
  match s:
    case Given{b, _, _}:
      b

def part_of(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), b: Tr.Base<i, G(i), x0, all, new>) -> {P1(x0, all, new, ks) == V.Part.of(Tr.Cs(x0, all, new, ks)) : V.Part}:
  Pt.part_is(Tr.X1(x0, all, new), Tr.Dw(i, G(i), all, new), Tr.Shelf.now(i, G(i), x0, all, new, b), Tr.Asked(ks, new))

def raw_is(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +heads: Fi.Names(), +plain: Bool, +b: Tr.Base<i, G(i), x0, all, new>, eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) -> {Raw(x0, all, new, ks, heads, plain) == Tr.Tb(i, G(i), x0, all, new, ks, plain) : Fi.Defs()}:
  +c = Tr.Cs(x0, all, new, ks)
  %eh : {Raw(x0, all, new, ks, _, plain) == Tr.Tb(i, G(i), x0, all, new, ks, plain) : Fi.Defs()}
  %part_of(i, x0, all, new, ks, b) : {Raw(x0, all, new, ks, Heads(i, x0, all, new, ks), plain) == Pl.Book(Tr.Dw(i, G(i), all, new), c, T.Names.in(Tr.Left(i, all, new), _), plain) : Fi.Defs()}
  Equal.cong(Fi.Defs(), Fi.Defs(), x => Sl.Defs.headed(x, Heads(i, x0, all, new, ks), plain), Ds(x0, all, new, ks), D.Defs.keep(Tr.Dw(i, G(i), all, new), c),
    Pt.book_is(Tr.X1(x0, all, new), Tr.Dw(i, G(i), all, new), Tr.Shelf.now(i, G(i), x0, all, new, b), Tr.Asked(ks, new)))

# what the core says of the book is right
def heard_ok(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +heads: Fi.Names(), +plain: Bool, +step: Nat, +b: Tr.Base<i, G(i), x0, all, new>, +eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) ->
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

def partial_lasts(i: D.Instance, all: Fi.Choices(), new: Fi.News()) -> Is(V.Hint.lasts(T.Partial.of(i, all, new))):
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
def Typed(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +plain: Bool) -> Data:
  Sp.Goals.Typed(Raw(x0, all, new, ks, Heads(i, x0, all, new, ks), plain), T.Goals.free(i, new), new)

def best_ok(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +s: Given<i, x0, all, new, ps>,
  h: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, V.Heard{why, True{}}), hn: Is(T.Whys.none(T.Whys.out(why, Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks))))), ty: Typed(i, x0, all, new, ks, plain)) -> Sp.Partial.Of<i, ks, T.Partial.of(i, all, new)>:
  match s:
    case Given{+b, fg, +hp}:
      {\{Tr.Base: _ => sf => ha => hw => hp2 => _ => Sp.Partial.Of{x0, sf, all, new, plain, ha, hp2, hw, fg, {==}, Tr.whole(i, G(i), x0, all, new, ks, ps, plain, step, why, b, hp, h, hn), ty}; \{}} : @b2: Tr.Base<i, G(i), x0, all, new> -> Sp.Partial.Of<i, ks, T.Partial.of(i, all, new)>}(b)

# With goals
# ----------

def heads_is(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +heads: Fi.Names(), b: Tr.Base<i, G(i), x0, all, new>, eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) -> {heads == Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)) : Fi.Names()}:
  Equal.trans(Fi.Names(), heads, Heads(i, x0, all, new, ks), Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)), Equal.sym(Fi.Names(), Heads(i, x0, all, new, ks), heads, eh),
    Equal.cong(V.Part, Fi.Names(), p => T.Names.in(Tr.Left(i, all, new), p), P1(x0, all, new, ks), V.Part.of(Tr.Cs(x0, all, new, ks)), part_of(i, x0, all, new, ks, b)))

# what was said when the answer is not a better result
def none_ok(more: Bool, hs: List<&2, Sl.Hint>, +i: D.Instance, -ks: Fi.Names(), -stay: V.Best, -split: V.Best, h: H.Listed(i, hs)) -> Jd.Good(i, ks, stay, split, T.Judged.none(more, hs)):
  match more:
    case True{}:
      Unit{}
    case False{}:
      h

def goals_ok(x: V.Heard, +i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +heads: Fi.Names(), -typed: Unit -> Bool, +tb: Bool, +et: {tb == typed(Unit{}) : Bool}, +stay: V.Best, +split: V.Best, s: Given<i, x0, all, new, ps>,
  h: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, x), eh: {heads == Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)) : Fi.Names()}, ty: Is(tb) -> Typed(i, x0, all, new, ks, plain)) ->
  Jd.Good(i, ks, stay, split, T.Judged.goals(x, heads, all, new, typed, step, i, split)):
  match x:
    case V.Heard{+why, +sure}:
      +out = T.Whys.out(why, heads)
      +n = T.Whys.count(out, heads)
      {\{False: _ => _ => h2 => en2 => e2 => none_ok(T.Step.more(step, out, V.Marks.of(Sh.Choices.names(all))), Nil{}, i, ks, stay, split, Unit{}); \{True: \{False: _ => h2 => en2 => e2 => K.ff(Jd.Good(i, ks, stay, split, T.Judged.split.if(typed(Unit{}), T.Best.of(True{}, n, i, all, new))), e2); \{True: \{False: h2 => en2 => e2 => K.ff(Jd.Good(i, ks, stay, split, T.Judged.split.if(typed(Unit{}), T.Best.of(True{}, n, i, all, new))), e2); \{True: h2 => en2 => e2 => (%et : Jd.Good(i, ks, stay, split, T.Judged.split.if(_, T.Best.of(True{}, n, i, all, new))); By.bool(tb, b => @ty2: (Is(b) -> Typed(i, x0, all, new, ks, plain)) -> Jd.Good(i, ks, stay, split, T.Judged.split.if(b, T.Best.of(True{}, n, i, all, new))), ty2 => Sp.And{best_ok(i, x0, all, new, ks, ps, plain, step, why, s, h2, (%eh : Is(T.Whys.none(T.Whys.out(why, _))); en2), ty2({==})), partial_lasts(i, all, new)}, ty2 => Unit{})(ty)); \{}}}; \{}}}; \{}}} : @ok2: Bool -> @sure2: Bool -> @none2: Bool -> @h2: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, V.Heard{why, sure2}) -> @en2: {T.Whys.none(T.Whys.out(why, heads)) == none2 : Bool} -> @e2: {Bool.and(sure2, Bool.and(none2, U32.is_le(n, T.Best.n(split)))) == ok2 : Bool} -> Jd.Good(i, ks, stay, split, T.Judged.if(ok2, u => T.Judged.split.if(typed(u), T.Best.of(True{}, n, i, all, new)), T.Step.more(step, out, V.Marks.of(Sh.Choices.names(all))), Nil{}))}(Bool.and(sure, Bool.and(T.Whys.none(out), U32.is_le(n, T.Best.n(split)))), sure, T.Whys.none(out), h, {==}, {==})

# the hints of what the core said
def heads_hints(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +plain: Bool, +why: List<&2, V.Why>, +heads: Fi.Names(), s: Tr.Base<i, G(i), x0, all, Nil{}>, x: Hh.Whys(Sl.Defs.headed(Ds(x0, all, Nil{}, ks), heads, plain), why), eh: {Heads(i, x0, all, Nil{}, ks) == heads : Fi.Names()}) ->
  H.Listed(i, T.Whys.hints(T.Whys.out(why, heads), heads, plain, Ds(x0, all, Nil{}, ks), Open(i))):
  match s:
    case Tr.Base{+en, +sf, +ha, +hw, +hp, +hn}:
      +w = V.World.with(Open(i), G(i), all)
      +x1 = Tr.X1(x0, all, Nil{})
      +sf1 : Sp.Shelf.For<x1, Tr.Filled(i, w)> = (%Equal.sym(Fi.Defs(), Tr.Filled(i, w), Tr.Dw(i, G(i), all, Nil{}), Fi.fill_with(i, G(i), all, en, ha)) : Sp.Shelf.For<x1, _>; Tr.Shelf.now(i, G(i), x0, all, Nil{}, s))
      +c = Pt.C(x1, Tr.Asked(ks, Nil{}))
      +eb : {Ds(x0, all, Nil{}, ks) == H.Kept(i, w, c) : Fi.Defs()} = Pt.book_is(x1, Tr.Filled(i, w), sf1, Tr.Asked(ks, Nil{}))
      +ho : Pl.In(heads, Open(i)) = (%eh : Pl.In(_, Open(i)); Tr.in_within(Tr.Left(i, all, Nil{}), P1(x0, all, Nil{}, ks), Open(i), Tr.join_in(V.Names.left(Open(i), Sh.Choices.names(all)), Nil{}, Open(i), Tr.left_in(Open(i), Sh.Choices.names(all)), {==})))
      %Equal.sym(Fi.Defs(), Ds(x0, all, Nil{}, ks), H.Kept(i, w, c), eb) : H.Listed(i, T.Whys.hints(T.Whys.out(why, heads), heads, plain, _, Open(i)))
      Hh.hints_ok(why, i, w, c, heads, plain, Fd.closed_at(i, w, x1, sf1, Tr.Asked(ks, Nil{})), ho, Pl.in_two(heads, Open(i), Tr.Own(i), ho, hw), Fd.kept_names(i, w, x1, sf1, Tr.Asked(ks, Nil{})),
        (%eb : Hh.Whys(Sl.Defs.headed(_, heads, plain), why); x))

# With a body for each hole
# -------------------------

def W1(+i: D.Instance, +all: Fi.Choices()) -> Fi.World():
  V.World.with(Open(i), G(i), all)

def known_one(-i: D.Instance, -w: Fi.World(), -x: Sh.Shelf, -ps: Parts(), -os: Nm.Trie<On.One>, h: Sp.Tried.Ok(i, V.Tried{w, x, ps, os, Nil{}, Nil{}, Nm.Trie.empty{}})) -> Jb.Known<i, w, ps, os>:
  match h:
    case Sp.Tried.Of{_, _, a, b, _, _, _}:
      Jb.Known{a, b}

def world_ok(+i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +ps: Parts(), +step: Nat, +p: V.Part, +stay: V.Best, +split: V.Best, s: Given<i, x0, all, Nil{}, ps>) ->
  Jd.Good(i, ks, stay, split, T.Judged.world(V.Tried.run(V.Job.of(ks, step, i, Tr.X1(x0, all, Nil{}), Tr.Plain(i, ps), Nm.Trie.empty{}), T1(i, x0, all, Nil{}, ps)), ks, p, Open(i))):
  +x1 = Tr.X1(x0, all, Nil{})
  +pl = Tr.Plain(i, ps)
  +t = T1(i, x0, all, Nil{}, ps)
  +j = V.Job.of(ks, step, i, x1, pl, Nm.Trie.empty{})
  +h : Sp.Tried.Ok(i, t) = {\{Given: \{Tr.Base: +en => +sf => +ha => +hw => +hp => +hn => _ => +hs => (+ed = Equal.sym(Fi.Defs(), Tr.Filled(i, W1(i, all)), Tr.Dw(i, G(i), all, Nil{}), Fi.fill_with(i, G(i), all, en, ha)); +b2 = {Tr.Base{en, sf, ha, hw, hp, hn} : Tr.Base<i, G(i), x0, all, Nil{}>}; Sp.Tried.Of{Fi.with_length(Open(i), G(i), all, en), (%ed : Sp.Shelf.For<Tr.X1(x0, all, Nil{}), _>; Tr.Shelf.now(i, G(i), x0, all, Nil{}, b2)), (%ed : Pl.Parts.In(_, Tr.Plain(i, ps)); Tr.parts_now(i, G(i), x0, all, Nil{}, ps, b2, hs)), Unit{}, Unit{}, Unit{}, Unit{}}); \{}}; \{}} : @s2: Given<i, x0, all, Nil{}, ps> -> Sp.Tried.Ok(i, T1(i, x0, all, Nil{}, ps))}(s)
  +t2 = V.Tried.run(j, t)
  By.bool.of(V.Tried.has(t2, ks), b => Jd.Good(i, ks, stay, split, T.Judged.world.if(b, t2, ks, p, Open(i))), e => Sp.And{W.run_ok(j, i, t, Jb.job_of(ks, step, i, W1(i, all), x1, pl, Nm.Trie.empty{}, known_one(i, W1(i, all), x1, pl, Nm.Trie.empty{}, h)), h), e}, e => (+fs = V.Tried.fails(t2); none_ok(Bool.not(V.Fails.are_last(fs, ks, p, Open(i))), V.Fails.hints(fs, ks, p, Open(i)), i, ks, stay, split, {\{V.Tried: +w => +x => _ => _ => +fs2 => _ => _ => \{Sp.Tried.Of: _ => sf2 => _ => _ => hs2 => _ => _ => H.once_all(V.Fails.said(fs2, ks, p, Open(i)), i, Nm.Trie.empty{}, Fd.said_true(fs2, i, w, x, sf2, ks, p, Open(i), hs2)); \{}}; \{}} : @t3: V.Tried -> @h2: Sp.Tried.Ok(i, t3) -> H.Listed(i, V.Fails.hints(V.Tried.fails(t3), ks, p, Open(i)))}(t2, W.run_ok(j, i, t, Jb.job_of(ks, step, i, W1(i, all), x1, pl, Nm.Trie.empty{}, known_one(i, W1(i, all), x1, pl, Nm.Trie.empty{}, h)), h)))))

def judge_ok(new: Fi.News(), heads: Fi.Names(), +i: D.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +ks: Fi.Names(), +ps: Parts(), +step: Nat, +stay: V.Best, +split: V.Best, +s: Given<i, x0, all, new, ps>, +eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) ->
  Jd.Good(i, ks, stay, split, T.Trial.judge(T.Trial{all, new, T1(i, x0, all, new, ps), P1(x0, all, new, ks), Old1(i, x0, all, new, ks, ps, step), heads, step}, ks, i, stay, split)):
  match new heads:
    case Nil{} Nil{}:
      world_ok(i, x0, all, ks, ps, step, P1(x0, all, Nil{}, ks), stay, split, s)
    case Nil{} Con{+h, +hs}:
      +ds = Ds(x0, all, Nil{}, ks)
      +plain = T.Choices.opaque(all, ds)
      +hd = Sl.Defs.headed(ds, Con{h, hs}, plain)
      +old = Old1(i, x0, all, Nil{}, ks, ps, step)
      {\{V.Heard: +why => +sure => +h4 => +xs2 => (+out = T.Whys.out(why, Con{h, hs}); +n2 = T.Whys.count(out, Con{h, hs}); +bodies = V.Marks.of(Sh.Choices.names(all)); +a = Bool.and(sure, Bool.not(V.Whys.meet(out, bodies))); +b = U32.is_lt(n2, T.Best.n(stay)); +hints = T.Whys.hints(out, Con{h, hs}, plain, Ds(x0, all, Nil{}, ks), Open(i)); By.bool(Bool.and(a, Bool.and(b, Bool.or(Bool.and(sure, T.Whys.none(out)), Bool.not(T.Best.is_told(stay))))), ok => @+e: {Bool.and(a, Bool.and(b, Bool.or(Bool.and(sure, T.Whys.none(T.Whys.out(why, Con{h, hs}))), Bool.not(T.Best.is_told(stay))))) == ok : Bool} -> Jd.Good(i, ks, stay, split, T.Judged.if(ok, u2 => T.Judged.stays{all, T.Best.of(Bool.and(sure, T.Whys.none(T.Whys.out(why, Con{h, hs}))), n2, i, all, Nil{}), hints}, T.Step.more(step, out, bodies), hints)), +e => (+whole = Bool.and(sure, T.Whys.none(T.Whys.out(why, Con{h, hs}))); +c = Bool.or(whole, Bool.not(T.Best.is_told(stay))); Sp.And{{\{Given: \{Tr.Base: _ => _ => ha => _ => _ => _ => _ => _ => ha; \{}}; \{}} : @s2: Given<i, x0, all, Nil{}, ps> -> Pl.In(Sh.Choices.names(all), Open(i))}(s), Sp.And{ (%Equal.sym(Fi.Names(), Con{h, hs}, Tr.Heads(i, all, Nil{}, Tr.Cs(x0, all, Nil{}, ks)), heads_is(i, x0, all, Nil{}, ks, Con{h, hs}, base(i, x0, all, Nil{}, ps, s), eh)) : Sp.Best.Ok(i, ks, T.Best.of(Bool.and(sure, T.Whys.none(T.Whys.out(why, _))), n2, i, all, Nil{})) {\{True: \{True: h3 => en2 => best_ok(i, x0, all, Nil{}, ks, ps, plain, step, why, s, h3, en2, Unit{}); \{False: h3 => en2 => Unit{}; \{}}}; \{False: _ => h3 => en2 => Unit{}; \{}}} : @sure2: Bool -> @none2: Bool -> @h3: Tr.Tried(i, G(i), x0, all, Nil{}, ks, ps, plain, step, V.Heard{why, sure2}) -> @en2: {T.Whys.none(T.Whys.out(why, Tr.Heads(i, all, Nil{}, Tr.Cs(x0, all, Nil{}, ks)))) == none2 : Bool} -> Sp.Best.Ok(i, ks, T.Best.of(Bool.and(sure2, none2), n2, i, all, Nil{}))}(sure, T.Whys.none(T.Whys.out(why, Tr.Heads(i, all, Nil{}, Tr.Cs(x0, all, Nil{}, ks)))), h4, {==})), Sp.And{{\{True: _ => et2 => h2 => partial_lasts(i, all, Nil{}); \{False: \{False: et2 => h2 => et2; \{True: et2 => h2 => K.ff(Jd.Wins(stay, V.Best{n2, None{}}), h2); \{}}}; \{}}} : @+whole2: Bool -> @told2: Bool -> @et2: {T.Best.is_told(stay) == told2 : Bool} -> @h2: Is(Bool.or(whole2, Bool.not(told2))) -> Jd.Wins(stay, T.Best.of(whole2, n2, i, all, Nil{}))}(whole, T.Best.is_told(stay), {==}, K.and.r(b, c, K.and.r(a, Bool.and(b, c), e))), heads_hints(i, x0, all, ks, plain, why, Con{h, hs}, base(i, x0, all, Nil{}, ps, s), xs2, eh)}}}), +e => none_ok(T.Step.more(step, out, bodies), hints, i, ks, stay, split, heads_hints(i, x0, all, ks, plain, why, Con{h, hs}, base(i, x0, all, Nil{}, ps, s), xs2, eh)))({==})); \{}} : @x2: V.Heard -> @+h4: Tr.Tried(i, G(i), x0, all, Nil{}, ks, ps, plain, step, x2) -> @+xs2: Hh.Whys(Sl.Defs.headed(Ds(x0, all, Nil{}, ks), Con{h, hs}, plain), Fd.Heard.why(x2)) -> Jd.Good(i, ks, stay, split, T.Judged.heads(x2, Con{h, hs}, all, plain, Ds(x0, all, Nil{}, ks), step, i, stay))}(T.Core.sized(step, hd, old), heard_ok(i, x0, all, Nil{}, ks, ps, Con{h, hs}, plain, step, base(i, x0, all, Nil{}, ps, s), eh), Fd.heard_whys(hd, Rn.Part.s(old), V.Part.heard(V.Sizes.of(step, hd), hd, old), V.Part.heard(V.Sizes.of(step, hd), hd, old), {==}, Rn.part_heard(V.Sizes.of(step, hd), hd, old, Wh.whole_read(V.Sizes.of(step, hd), hd))))
    case Con{+g, +gs} heads:
      +heads = heads
      +new = {Con{g, gs} : Fi.News()}
      +plain = T.Choices.opaque(all, Ds(x0, all, new, ks))
      +hd = Raw(x0, all, new, ks, heads, plain)
      +n = V.Sizes.of(step, hd)
      goals_ok(T.Core.sized(step, hd, Old1(i, x0, all, new, ks, ps, step)), i, x0, all, new, ks, ps, plain, step, heads, u => T.Goals.typed(new, n, hd, T.Goals.free(i, new)), T.Goals.typed(new, n, hd, T.Goals.free(i, new)), {==}, stay, split, s,
        heard_ok(i, x0, all, new, ks, ps, heads, plain, step, base(i, x0, all, new, ps, s), eh), heads_is(i, x0, all, new, ks, heads, base(i, x0, all, new, ps, s), eh),
        ht => (%Equal.sym(Fi.Names(), Heads(i, x0, all, new, ks), heads, eh) : Sp.Goals.Typed(Raw(x0, all, new, ks, _, plain), T.Goals.free(i, new), new); Ty.typed_ok(new, n, hd, T.Goals.free(i, new), ht)))
