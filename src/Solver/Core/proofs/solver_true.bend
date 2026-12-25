import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../solver_contract/spec.bend as Contract
import ../../impl.bend as S
import ../../laws.bend as Old
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_every.bend as E
import ./solver_bodies.bend as B
import ./solver_check.bend as Ck
import ./solver_found.bend as F
import ./solver_hints.bend as H

# What the failures tell
# ======================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def World() -> Data:
  List<&2, Bk.Term>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Fails.Ok(+i: S.Instance, +w: World(), fs: List<&2, V.Failed>) -> Data:
  Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, f))

# Each hint of them is true
# -------------------------

def append_ok(as: Hints(), -bs: Hints(), +i: S.Instance, a: H.Listed(i, as), b: H.Listed(i, bs)) -> H.Listed(i, List.append(&2, Sl.Hint, as, bs)):
  match as a:
    case Nil{} _:
      b
    case Con{_, rest} Sp.And{x, a}:
      Sp.And{x, append_ok(rest, bs, i, a, b)}

def own_if(is_it: Bool, +all: Hints(), -rest: Hints(), +i: S.Instance, a: H.Listed(i, all), b: H.Listed(i, rest)) -> H.Listed(i, V.Failed.if(is_it, all, rest)):
  match is_it:
    case True{}:
      append_ok(all, rest, i, a, b)
    case False{}:
      b

def own_ok(fs: List<&2, V.Failed>, +i: S.Instance, +w: World(), +ks: Names(), h: Fails.Ok(i, w, fs)) -> H.Listed(i, V.Fails.own(fs, ks)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{V.Failed{+asked, +last, +all, +hints}, +rest} Sp.And{f, h}:
      own_if(V.Names.same(asked, ks), all, V.Fails.own(rest, ks), i,
        E.And.l(H.Listed(i, all), H.All(i, hints), H.failed_true(i, w, asked, V.Failed{asked, last, all, hints}, f)), own_ok(rest, i, w, ks, h))

def or_ok(m: Maybe<&2, Sl.Hint>, -rest: Maybe<&2, Sl.Hint>, -i: S.Instance, a: H.Good(i, m), b: H.Good(i, rest)) -> H.Good(i, V.Hint.or(m, rest)):
  match m:
    case Some{_}:
      a
    case None{}:
      b

def hint_ok(fs: List<&2, V.Failed>, +i: S.Instance, +w: World(), +k: Name(), h: Fails.Ok(i, w, fs)) -> H.Good(i, V.Fails.hint(fs, k)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{V.Failed{+asked, +last, +all, +hints}, +rest} Sp.And{f, h}:
      or_ok(Nm.Trie.get(Sl.Hint, k, hints), V.Fails.hint(rest, k), i,
        E.get(Sl.Hint, k, hints, x => Sp.Hint.Ok(i, x), E.And.r(H.Listed(i, all), H.All(i, hints), H.failed_true(i, w, asked, V.Failed{asked, last, all, hints}, f))), hint_ok(rest, i, w, k, h))

def of_ok(ks: Names(), +fs: List<&2, V.Failed>, +i: S.Instance, +w: World(), +h: Fails.Ok(i, w, fs)) -> H.Listed(i, V.Hints.of(ks, fs)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      H.cons_all(V.Fails.hint(fs, k), i, V.Hints.of(rest, fs), hint_ok(fs, i, w, k, h), of_ok(rest, fs, i, w, h))

def put_ok(seen: Bool, -h: Sl.Hint, -rest: Hints(), -i: S.Instance, a: Sp.Hint.Ok(i, h), b: H.Listed(i, rest)) -> H.Listed(i, V.Hint.put(seen, h, rest)):
  match seen:
    case True{}:
      b
    case False{}:
      Sp.And{a, b}

def once_ok(hs: Hints(), +seen: Nm.Trie<Bool>, +i: S.Instance, a: H.Listed(i, hs)) -> H.Listed(i, V.Hints.once(hs, seen)):
  match hs a:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Sp.And{x, a}:
      put_ok(Y.Marks.has(V.Hint.key(h), seen), h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), i, x, once_ok(rest, Y.Marks.put(V.Hint.key(h), seen), i, a))

def fails_ok(+fs: List<&2, V.Failed>, +ks: Names(), +i: S.Instance, +w: World(), +h: Fails.Ok(i, w, fs)) -> H.Listed(i, V.Fails.hints(fs, ks)):
  once_ok(List.append(&2, Sl.Hint, V.Fails.own(fs, ks), V.Hints.of(ks, fs)), Nm.Trie.empty{}, i, append_ok(V.Fails.own(fs, ks), V.Hints.of(ks, fs), i, own_ok(fs, i, w, ks, h), of_ok(ks, fs, i, w, h)))

def listed_ok(hs: Hints(), +i: S.Instance, -h: Sl.Hint, a: H.Listed(i, hs), l: Sl.Lists(Sl.Hint, hs, h)) -> Sp.Hint.Ok(i, h):
  match hs a l:
    case Nil{} _ l:
      Empty.absurd(Sp.Hint.Ok(i, h), l)
    case Con{x, rest} Sp.And{ax, _} Inl{e}:
      %e : Sp.Hint.Ok(i, _)
      ax
    case Con{x, rest} Sp.And{_, a} Inr{l}:
      listed_ok(rest, i, h, a, l)

# and none says that the fuel ended
def ok_ends(-i: S.Instance, h: Sl.Hint, x: Sp.Hint.Ok(i, h)) -> Sl.Hint.Ends(h):
  match h:
    case Sl.Hint.fuel{_, _}:
      K.ff(Empty, x)
    case Sl.Hint.partial{_, _}:
      Unit{}
    case Sl.Hint.fix{_, _}:
      Unit{}
    case Sl.Hint.cut{_}:
      Unit{}
    case Sl.Hint.refused{_, _, _}:
      Unit{}
    case Sl.Hint.missing{_, _}:
      Unit{}
    case Sl.Hint.twice{_, _}:
      Unit{}
    case Sl.Hint.gave_up{_, _, _}:
      Unit{}
    case Sl.Hint.open{_, _}:
      Unit{}

# The defs that a question asks for are in the book
# -------------------------------------------------

def put_within(b: Bool, +k: Name(), -more: Names(), +js: Names(), hk: Is(Th.Names.has(js, k)), h: Is(Th.Names.within(more, js))) -> Is(Th.Names.within(F.Names.put(b, k, more), js)):
  match b:
    case True{}:
      B.both(Th.Names.has(js, k), Th.Names.within(more, js), hk, h)
    case False{}:
      h

def goal_within(p: S.Position, +t: Contract.Tag, -rest: V.Ask, -ks: Names(), +js: Names(), g: F.Goal<p, t, rest, ks>, hk: Is(Th.Names.has(js, F.Position.k(p))), ih: @more: Names() -> {rest == V.Ask.goals{more} : V.Ask} -> Is(Th.Names.within(more, js))) -> Is(Th.Names.within(ks, js)):
  match p g:
    case S.Position{+k, +c} F.Goal{+more, er, es}:
      %Equal.sym(Names(), ks, F.Names.put(F.Tag.is_goal(S.Position{k, c}, t), k, more), es) : Is(Th.Names.within(_, js))
      put_within(F.Tag.is_goal(S.Position{k, c}, t), k, more, js, hk, ih(more, er))

def strip_within(+p: S.Position, +t: Contract.Tag, +rest: List<&2, S.Asked>, +q: S.Question, +ks: Names(), +js: Names(), s: F.Strip<V.Tag.is_hard(p, t), p, q, V.Ask.goal(p, t, V.Asked.ask(rest, q)), ks>, hk: Is(Th.Names.has(js, F.Position.k(p))),
  ih: @more: Names() -> {V.Asked.ask(rest, q) == V.Ask.goals{more} : V.Ask} -> Is(Th.Names.within(more, js))) -> Is(Th.Names.within(ks, js)):
  match s:
    case F.Strip{e, _}:
      goal_within(p, t, V.Asked.ask(rest, q), ks, js, F.goal(p, t, V.Asked.ask(rest, q), ks, e), hk, ih)

def asked_within(asked: List<&2, S.Asked>, +q: S.Question, +ks: Names(), +js: Names(), e: {V.Asked.ask(asked, q) == V.Ask.goals{ks} : V.Ask}, h: Is(Sl.Asked.Known(asked, js))) -> Is(Th.Names.within(ks, js)):
  match asked:
    case Nil{}:
      %Equal.cong(V.Ask, Names(), a => F.Ask.ks(a), V.Ask.goals{Nil{}}, V.Ask.goals{ks}, e) : Is(Th.Names.within(_, js))
      {==}
    case Con{S.Asked{S.Position{+k, +c}, +t}, +rest}:
      +hh = h
      strip_within(S.Position{k, c}, t, rest, q, ks, js, F.strip(V.Tag.is_hard(S.Position{k, c}, t), S.Position{k, c}, q, V.Ask.goal(S.Position{k, c}, t, V.Asked.ask(rest, q)), ks, e), K.and.l(Th.Names.has(js, k), Sl.Asked.Known(rest, js), hh),
        +more => er => asked_within(rest, q, more, js, er, K.and.r(Th.Names.has(js, k), Sl.Asked.Known(rest, js), hh)))

def rest_within(+asked: List<&2, S.Asked>, r: Contract.Tag, +ks: Names(), +js: Names(), m: Maybe<&2, V.Misnamed>, e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}, h: Is(Sl.Asked.Known(asked, js))) -> Is(Th.Names.within(ks, js)):
  match r m:
    case Contract.Ignore{} None{}:
      asked_within(asked, S.Question{asked, Contract.Ignore{}}, ks, js, e, h)
    case Contract.Obey{} None{}:
      F.not_goals(Is(Th.Names.within(ks, js)), V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e, {==})
    case Contract.Break{} None{}:
      F.not_goals(Is(Th.Names.within(ks, js)), V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e, {==})
    case Contract.Ignore{} Some{+m}:
      F.not_goals(Is(Th.Names.within(ks, js)), V.Ask.bad{m}, ks, e, {==})
    case Contract.Obey{} Some{+m}:
      F.not_goals(Is(Th.Names.within(ks, js)), V.Ask.bad{m}, ks, e, {==})
    case Contract.Break{} Some{+m}:
      F.not_goals(Is(Th.Names.within(ks, js)), V.Ask.bad{m}, ks, e, {==})

# the names of a book, as the solver marks them
def Known(+js: Names()) -> Nm.Trie<Bool>:
  V.Names.of(js)

def question_within(q: S.Question, +ks: Names(), +js: Names(), e: {V.Question.ask(q, Known(js)) == V.Ask.goals{ks} : V.Ask}) -> Is(Th.Names.within(ks, js)):
  match q:
    case S.Question{+asked, +r}:
      +ee = e
      rest_within(asked, r, ks, js, V.Asked.bad(asked, Known(js)), ee, B.known(asked, js, B.goals_good(V.Asked.bad(asked, Known(js)), asked, r, ks, ee)))
