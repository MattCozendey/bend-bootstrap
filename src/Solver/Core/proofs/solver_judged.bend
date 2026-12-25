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
import ./solver_fill.bend as Fi
import ./solver_hints.bend as H
import ./solver_last.bend as Lt
import ./solver_last.bend as O
import ./solver_turns.bend as Tu

# What a try says to its turn
# ===========================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Hints() -> Data:
  List<&2, Sl.Hint>

# The new best result is told, or the old one was not
def Wins(+was: V.Best, b: V.Best) -> Data:
  match b:
    case V.Best{_, Some{h}}:
      Is(V.Hint.lasts(h))
    case V.Best{_, None{}}:
      {T.Best.is_told(was) == False{} : Bool}

def Good(+i: S.Instance, +ks: Fi.Names(), +stay: V.Best, +split: V.Best, j: T.Judged) -> Data:
  match j:
    case T.Judged.found{+t}:
      Sp.And<Sp.Tried.Ok(i, t), Is(V.Tried.has(t, ks))>
    case T.Judged.stays{all, +b, new}:
      Sp.And<{Th.Names.within(Sh.Choices.names(all), Sl.Instance.open(i)) == True{} : Bool}, Sp.And<Sp.Best.Ok(i, ks, b), Sp.And<Wins(stay, b), H.Listed(i, new)>>>
    case T.Judged.split{+b}:
      Sp.And<Sp.Best.Ok(i, ks, b), Wins(split, b)>
    case T.Judged.more{}:
      Unit
    case T.Judged.refused{new}:
      H.Listed(i, new)

# What lasts stays
# ----------------

def or_go(a: Bool, -b: Bool, +c: Bool, h: Is(Bool.or(a, b)), go: Is(b) -> Is(c)) -> Is(Bool.or(a, c)):
  match a:
    case True{}:
      {==}
    case False{}:
      go(h)

def put_wins(was: V.Best, b: V.Best, -xs: Hints(), +ys: Hints(), w: Wins(was, b), go: Is(Lt.Last(xs)) -> Is(Lt.Last(ys)), h: Is(Lt.Last(V.Best.put(was, xs)))) -> Is(Lt.Last(V.Best.put(b, ys))):
  match was b:
    case _ V.Best{_, Some{+h1}}:
      O.or_left(V.Hint.lasts(h1), Lt.Last(ys), w)
    case V.Best{_, None{}} V.Best{_, None{}}:
      go(h)
    case V.Best{_, Some{_}} V.Best{_, None{}}:
      K.ft(Is(Lt.Last(ys)), w)

def put_go(b: V.Best, -xs: Hints(), +ys: Hints(), go: Is(Lt.Last(xs)) -> Is(Lt.Last(ys)), h: Is(Lt.Last(V.Best.put(b, xs)))) -> Is(Lt.Last(V.Best.put(b, ys))):
  match b:
    case V.Best{_, None{}}:
      go(h)
    case V.Best{_, Some{+h1}}:
      or_go(V.Hint.lasts(h1), Lt.Last(xs), Lt.Last(ys), h, go)

def last_app(xs: Hints(), +rest: Hints(), h: Is(Lt.Last(rest))) -> Is(Lt.Last(List.append(&2, Sl.Hint, xs, rest))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +more}:
      O.or_right(V.Hint.lasts(x), Lt.Last(List.append(&2, Sl.Hint, more, rest)), last_app(more, rest, h))

# more hints in the middle
def last_mid(xs: Hints(), +new: Hints(), +rest: Hints(), h: Is(Lt.Last(List.append(&2, Sl.Hint, xs, rest)))) -> Is(Lt.Last(List.append(&2, Sl.Hint, List.append(&2, Sl.Hint, xs, new), rest))):
  match xs:
    case Nil{}:
      last_app(new, rest, h)
    case Con{+x, +more}:
      or_go(V.Hint.lasts(x), Lt.Last(List.append(&2, Sl.Hint, more, rest)), Lt.Last(List.append(&2, Sl.Hint, List.append(&2, Sl.Hint, more, new), rest)), h, y => last_mid(more, new, rest, y))

def kept_last(cs: List<&2, Sl.Choice>, +hints: Hints(), +new: Hints(), +rest: Hints(), h: Is(Lt.Last(List.append(&2, Sl.Hint, hints, rest)))) -> Is(Lt.Last(List.append(&2, Sl.Hint, T.Hints.kept(cs, hints, new), rest))):
  match cs:
    case Nil{}:
      last_mid(hints, new, rest, h)
    case Con{_, _}:
      h

def turn_grown(j: T.Judged, t: V.Turn, +i: S.Instance, +ks: Fi.Names(), +left: List<&2, V.Try>, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, g: Good(i, ks, T.Turn.stay(t), T.Turn.split(t), j)) -> Tu.Grown<t, T.Judged.turn(j, T.Turn.rest(t, left), cs, goals, step)>:
  match j t g:
    case T.Judged.found{_} V.Turn{+js, +filled, +n, +m, +old, +hints, +paid, +stay, +split} _:
      Tu.Grown{{==}, +rest => h => h}
    case T.Judged.stays{+all, +b, +new} V.Turn{+js, +filled, +n, +m, +old, +hints, +paid, +stay, +split} Sp.And{_, Sp.And{_, Sp.And{+w, _}}}:
      Tu.Grown{{==}, +rest => h => put_wins(stay, b, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), V.Best.put(split, List.append(&2, Sl.Hint, T.Hints.kept(cs, hints, new), rest)), w,
        y => put_go(split, List.append(&2, Sl.Hint, hints, rest), List.append(&2, Sl.Hint, T.Hints.kept(cs, hints, new), rest), z => kept_last(cs, hints, new, rest, z), y), h)}
    case T.Judged.split{+b} V.Turn{+js, +filled, +n, +m, +old, +hints, +paid, +stay, +split} Sp.And{_, +w}:
      Tu.Grown{{==}, +rest => h => put_go(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), V.Best.put(b, List.append(&2, Sl.Hint, hints, rest)),
        y => put_wins(split, b, List.append(&2, Sl.Hint, hints, rest), List.append(&2, Sl.Hint, hints, rest), w, z => z, y), h)}
    case T.Judged.more{} V.Turn{+js, +filled, +n, +m, +old, +hints, +paid, +stay, +split} _:
      Tu.Grown{{==}, +rest => h => h}
    case T.Judged.refused{+new} V.Turn{+js, +filled, +n, +m, +old, +hints, +paid, +stay, +split} _:
      Tu.Grown{{==}, +rest => h => put_go(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), V.Best.put(split, List.append(&2, Sl.Hint, List.append(&2, Sl.Hint, hints, new), rest)),
        y => put_go(split, List.append(&2, Sl.Hint, hints, rest), List.append(&2, Sl.Hint, List.append(&2, Sl.Hint, hints, new), rest), z => last_mid(hints, new, rest, z), y), h)}

def kept_ok(cs: List<&2, Sl.Choice>, +hints: Hints(), +new: Hints(), +i: S.Instance, h: H.Listed(i, hints), g: H.Listed(i, new)) -> H.Listed(i, T.Hints.kept(cs, hints, new)):
  match cs:
    case Nil{}:
      H.append_all(hints, i, new, h, g)
    case Con{_, _}:
      h

def turn_good(j: T.Judged, t: V.Turn, +i: S.Instance, +left: List<&2, V.Try>, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, g: Good(i, T.Turn.ks(t), T.Turn.stay(t), T.Turn.split(t), j), h: Sp.Turn.Ok(i, t)) -> Sp.Turn.Ok(i, T.Judged.turn(j, T.Turn.rest(t, left), cs, goals, step)):
  match j t g h:
    case T.Judged.found{_} V.Turn{_, _, _, _, _, _, _, _, _} _ h:
      h
    case T.Judged.stays{all, b, +new} V.Turn{_, _, _, _, _, +hints, _, _, _} Sp.And{a, Sp.And{ob, Sp.And{_, l}}} Sp.And{_, Sp.And{_, Sp.And{sp, hs}}}:
      Sp.And{a, Sp.And{ob, Sp.And{sp, kept_ok(cs, hints, new, i, hs, l)}}}
    case T.Judged.split{b} V.Turn{_, _, _, _, _, _, _, _, _} Sp.And{ob, _} Sp.And{f, Sp.And{st, Sp.And{_, hs}}}:
      Sp.And{f, Sp.And{st, Sp.And{ob, hs}}}
    case T.Judged.more{} V.Turn{_, _, _, _, _, _, _, _, _} _ h:
      h
    case T.Judged.refused{+new} V.Turn{_, _, _, _, _, +hints, _, _, _} l Sp.And{f, Sp.And{st, Sp.And{sp, hs}}}:
      Sp.And{f, Sp.And{st, Sp.And{sp, H.append_all(hints, i, new, hs, l)}}}
