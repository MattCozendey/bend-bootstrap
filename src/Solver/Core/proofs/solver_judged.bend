import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../turns.bend as T
import ./solver_fill.bend as Fi
import ./solver_hints.bend as H
import ./solver_last.bend as Lt
import ./solver_turns.bend as Tu
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# What a try says to its turn
# ===========================

def Hints() -> Data:
  List<&2, Sl.Hint>

# The new best result is told, or the old one was not
def Wins(+was: V.Best, b: V.Best) -> Data:
  match b:
    case V.Best{_, Some{h}}:
      K.Yes(V.Hint.lasts(h))
    case V.Best{_, None{}}:
      K.No(T.Best.is_told(was))

def Good(+i: D.Instance, +ks: Fi.Names(), +stay: V.Best, +split: V.Best, j: T.Judged) -> Data:
  match j:
    case T.Judged.found{+t}:
      Sp.And<Sp.Tried.Ok(i, t), K.Yes(V.Tried.has(t, ks))>
    case T.Judged.stays{all, +b, new}:
      Sp.And<K.Yes(Th.Names.within(Sh.Choices.names(all), Sl.Instance.open(i))), Sp.And<Sp.Best.Ok(i, ks, b), Sp.And<Wins(stay, b), H.Listed(i, new)>>>
    case T.Judged.split{+b}:
      Sp.And<Sp.Best.Ok(i, ks, b), Wins(split, b)>
    case T.Judged.more{}:
      Unit
    case T.Judged.refused{new}:
      H.Listed(i, new)

# What lasts stays
# ----------------

def put_wins(was: V.Best, b: V.Best, -xs: Hints(), +ys: Hints(), w: Wins(was, b), go: K.Yes(Lt.Last(xs)) -> K.Yes(Lt.Last(ys)), h: K.Yes(Lt.Last(V.Best.put(was, xs)))) -> K.Yes(Lt.Last(V.Best.put(b, ys))):
  match was b:
    case _ V.Best{_, Some{+h1}}:
      Bo.or.l(V.Hint.lasts(h1), Lt.Last(ys), w)
    case V.Best{_, None{}} V.Best{_, None{}}:
      go(h)
    case V.Best{_, Some{_}} V.Best{_, None{}}:
      K.ft(K.Yes(Lt.Last(ys)), w)

def put_go(b: V.Best, -xs: Hints(), +ys: Hints(), go: K.Yes(Lt.Last(xs)) -> K.Yes(Lt.Last(ys)), h: K.Yes(Lt.Last(V.Best.put(b, xs)))) -> K.Yes(Lt.Last(V.Best.put(b, ys))):
  match b:
    case V.Best{_, None{}}:
      go(h)
    case V.Best{_, Some{+h1}}:
      K.or_map(V.Hint.lasts(h1), Lt.Last(xs), Lt.Last(ys), h, go)

def last_app(xs: Hints(), +rest: Hints(), h: K.Yes(Lt.Last(rest))) -> K.Yes(Lt.Last(Te.append.of2(xs, rest))):
  match xs:
    case Nil{}:
      h
    case Con{+x, +more}:
      Bo.or.r(V.Hint.lasts(x), Lt.Last(Te.append.of2(more, rest)), last_app(more, rest, h))

# more hints in the middle
def last_mid(xs: Hints(), +new: Hints(), +rest: Hints(), h: K.Yes(Lt.Last(Te.append.of2(xs, rest)))) -> K.Yes(Lt.Last(List.append(&2, Sl.Hint, Te.append.of2(xs, new), rest))):
  match xs:
    case Nil{}:
      last_app(new, rest, h)
    case Con{+x, +more}:
      K.or_map(V.Hint.lasts(x), Lt.Last(Te.append.of2(more, rest)), Lt.Last(List.append(&2, Sl.Hint, Te.append.of2(more, new), rest)), h, y => last_mid(more, new, rest, y))

def turn_grown(j: T.Judged, t: V.Turn, +i: D.Instance, +ks: Fi.Names(), +left: List<&2, V.Try>, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, g: Good(i, ks, T.Turn.stay(t), T.Turn.split(t), j)) -> Tu.Grown<t, T.Judged.turn(j, T.Turn.rest(t, left), cs, goals, step)>:
  match j t g:
    case T.Judged.found{_} V.Turn{_, _, _, _, _, _, _, _, _} _:
      Tu.Grown{{==}, rest => h => h}
    case T.Judged.stays{_, +b, +new} V.Turn{_, _, _, _, _, +hints, _, +stay, +split} Sp.And{_, Sp.And{_, Sp.And{+w, _}}}:
      Tu.Grown{{==}, +rest => h => put_wins(stay, b, V.Best.put(split, Te.append.of2(hints, rest)), V.Best.put(split, List.append(&2, Sl.Hint, T.Hints.kept(cs, hints, new), rest)), w,
        y => put_go(split, Te.append.of2(hints, rest), List.append(&2, Sl.Hint, T.Hints.kept(cs, hints, new), rest), z => {\{Nil: last_mid(hints, new, rest, z); \{Con: _ => _ => z; \{}}} : @cs2: List<&2, Sl.Choice> -> K.Yes(Lt.Last(List.append(&2, Sl.Hint, T.Hints.kept(cs2, hints, new), rest)))}(cs), y), h)}
    case T.Judged.split{+b} V.Turn{_, _, _, _, _, +hints, _, +stay, +split} Sp.And{_, +w}:
      Tu.Grown{{==}, +rest => h => (+t1 = Te.append.of2(hints, rest); put_go(stay, V.Best.put(split, t1), V.Best.put(b, t1),
        y => put_wins(split, b, t1, t1, w, z => z, y), h))}
    case T.Judged.more{} V.Turn{_, _, _, _, _, _, _, _, _} _:
      Tu.Grown{{==}, rest => h => h}
    case T.Judged.refused{+new} V.Turn{_, _, _, _, _, +hints, _, +stay, +split} _:
      Tu.Grown{{==}, +rest => h => put_go(stay, V.Best.put(split, Te.append.of2(hints, rest)), V.Best.put(split, List.append(&2, Sl.Hint, Te.append.of2(hints, new), rest)),
        y => put_go(split, Te.append.of2(hints, rest), List.append(&2, Sl.Hint, Te.append.of2(hints, new), rest), z => last_mid(hints, new, rest, z), y), h)}

def turn_good(j: T.Judged, t: V.Turn, +i: D.Instance, +left: List<&2, V.Try>, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, g: Good(i, T.Turn.ks(t), T.Turn.stay(t), T.Turn.split(t), j), h: Sp.Turn.Ok(i, t)) -> Sp.Turn.Ok(i, T.Judged.turn(j, T.Turn.rest(t, left), cs, goals, step)):
  match j t g h:
    case T.Judged.found{_} V.Turn{_, _, _, _, _, _, _, _, _} _ h:
      h
    case T.Judged.stays{_, _, +new} V.Turn{_, _, _, _, _, +hints, _, _, _} Sp.And{a, Sp.And{ob, Sp.And{_, l}}} Sp.And{_, Sp.And{_, Sp.And{sp, hs}}}:
      Sp.And{a, Sp.And{ob, Sp.And{sp, {\{Nil: H.append_all(hints, i, new, hs, l); \{Con: _ => _ => hs; \{}}} : @cs2: List<&2, Sl.Choice> -> H.Listed(i, T.Hints.kept(cs2, hints, new))}(cs)}}}
    case T.Judged.split{_} V.Turn{_, _, _, _, _, _, _, _, _} Sp.And{ob, _} Sp.And{f, Sp.And{st, Sp.And{_, hs}}}:
      Sp.And{f, Sp.And{st, Sp.And{ob, hs}}}
    case T.Judged.more{} V.Turn{_, _, _, _, _, _, _, _, _} _ h:
      h
    case T.Judged.refused{+new} V.Turn{_, _, _, _, _, +hints, _, _, _} l Sp.And{f, Sp.And{st, Sp.And{sp, hs}}}:
      Sp.And{f, Sp.And{st, Sp.And{sp, H.append_all(hints, i, new, hs, l)}}}
