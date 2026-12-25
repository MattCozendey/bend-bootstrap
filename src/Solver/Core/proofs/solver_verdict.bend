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
  List.append(&2, Bk.Def, Sl.Defs.headed(Ds(x0, all, new, ks), heads, plain), T.Goals.types(new, 1n+T.Names.longest(Sp.Part.ks(P1(x0, all, new, ks)))))

def base(-i: S.Instance, -x0: Sh.Shelf, -all: Fi.Choices(), -new: Fi.News(), -ps: Parts(), s: Given<i, x0, all, new, ps>) -> Tr.Base<i, G(i), x0, all, new>:
  match s:
    case Given{b, fg, hp}:
      b

def part_of(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), b: Tr.Base<i, G(i), x0, all, new>) -> {P1(x0, all, new, ks) == V.Part.of(Tr.Cs(x0, all, new, ks)) : V.Part}:
  Pt.part_is(Tr.X1(x0, all, new), Tr.Dw(i, G(i), all, new), Tr.Shelf.now(i, G(i), x0, all, new, b), Tr.Asked(ks, new))

def raw_is(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +heads: Fi.Names(), +plain: Bool, +b: Tr.Base<i, G(i), x0, all, new>, eh: {Heads(i, x0, all, new, ks) == heads : Fi.Names()}) -> {Raw(x0, all, new, ks, heads, plain) == Tr.Tb(i, G(i), x0, all, new, ks, plain) : Fi.Defs()}:
  +c = Tr.Cs(x0, all, new, ks)
  %eh : {Raw(x0, all, new, ks, _, plain) == Tr.Tb(i, G(i), x0, all, new, ks, plain) : Fi.Defs()}
  %part_of(i, x0, all, new, ks, b) : {Raw(x0, all, new, ks, Heads(i, x0, all, new, ks), plain) == Pl.Book(Tr.Dw(i, G(i), all, new), c, T.Names.in(Tr.Left(i, all, new), _), plain, new, Tr.N(c)) : Fi.Defs()}
  Equal.cong(Fi.Defs(), Fi.Defs(), x => List.append(&2, Bk.Def, Sl.Defs.headed(x, Heads(i, x0, all, new, ks), plain), T.Goals.types(new, Tr.N(c))), Ds(x0, all, new, ks), D.Defs.keep(Tr.Dw(i, G(i), all, new), c),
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

def best_at(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), b: Tr.Base<i, G(i), x0, all, new>, fg: Is(T.Goals.fit(Sp.News.defs(new), Sp.Names.marked(i))), w: Tr.Whole.In(i, G(i), x0, all, new, ks)) -> Sp.Partial.Of<i, ks, T.Partial.of(i, all, new)>:
  match b:
    case Tr.Base{en, sf, ha, hw, hp, hn}:
      Sp.Partial.Of{x0, sf, all, new, ha, fg, {==}, w}

def best_ok(+i: S.Instance, +x0: Sh.Shelf, +all: Fi.Choices(), +new: Fi.News(), +ks: Fi.Names(), +ps: Parts(), +plain: Bool, +step: Nat, +why: List<&2, V.Why>, +s: Given<i, x0, all, new, ps>,
  h: Tr.Tried(i, G(i), x0, all, new, ks, ps, plain, step, V.Heard{why, True{}}), hn: Is(T.Whys.none(T.Whys.out(why, Tr.Heads(i, all, new, Tr.Cs(x0, all, new, ks)))))) -> Sp.Partial.Of<i, ks, T.Partial.of(i, all, new)>:
  match s:
    case Given{+b, fg, +hp}:
      best_at(i, x0, all, new, ks, b, fg, Tr.whole(i, G(i), x0, all, new, ks, ps, plain, step, why, b, hp, h, hn))
