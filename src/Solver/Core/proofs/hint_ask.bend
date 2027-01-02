import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./solver_bodies.bend as Bo
import ./solver_found.bend as F
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_plain.bend as Pl
import ../../../Shared/proofs/split.bend as By

# What a question asks, and the hints that need no run
# ====================================================
#
# A question with a tag that the solver has no way for gets the tag back. A question with a name that the book does not
# have gets the name back. The names of a question that is left are of the question, and the book has each one.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# A tag with no way yet
# ---------------------

def Hard(q: D.Question, a: V.Ask) -> Type:
  match a:
    case V.Ask.open{at, tag}:
      Sigma<Sl.Tag.Hard(at, tag), _ => {D.tag(q, at) == tag : Contract.Tag}>
    case _:
      Unit

def hard_goal(at: D.Position, tag: Contract.Tag, -q: D.Question, +rest: V.Ask, h: Hard(q, rest)) -> Hard(q, V.Ask.goal(at, tag, rest)):
  match at tag:
    case D.Position{+k, D.Claim.Proven{}} Contract.Obey{}:
      match rest:
        case V.Ask.goals{_}:
          Unit{}
        case V.Ask.bad{_}:
          Unit{}
        case V.Ask.open{_, _}:
          h
    case D.Position{_, D.Claim.Proven{}} Contract.Break{}:
      h
    case D.Position{_, D.Claim.Proven{}} Contract.Ignore{}:
      h
    case D.Position{_, D.Claim.True{}} Contract.Obey{}:
      h
    case D.Position{_, D.Claim.True{}} Contract.Break{}:
      h
    case D.Position{_, D.Claim.True{}} Contract.Ignore{}:
      h

def hard_asked(asked: List<&2, D.Asked>, +q: D.Question) -> Hard(q, V.Asked.ask(asked, q)):
  match asked:
    case Nil{}:
      Unit{}
    case Con{D.Asked{+p, +t}, +rest}:
      By.bool(V.Tag.is_hard(p, t), looks => Hard(q, V.Hard.again(looks, p, q, V.Ask.goal(p, t, V.Asked.ask(rest, q)))), By.bool.of(V.Tag.is_hard(p, D.tag(q, p)), b => Hard(q, V.Ask.if(b, p, D.tag(q, p), V.Ask.goal(p, t, V.Asked.ask(rest, q)))), eb => Tuple{{\{D.Position: _ => \{D.Claim.Proven: \{Contract.Break: h2 => Unit{}; \{Contract.Obey: h2 => K.ff(Empty, h2); \{Contract.Ignore: h2 => K.ff(Empty, h2); \{}}}}; \{D.Claim.True: \{Contract.Break: h2 => Unit{}; \{Contract.Obey: h2 => Unit{}; \{Contract.Ignore: h2 => K.ff(Empty, h2); \{}}}}; \{}}}; \{}} : @at2: D.Position -> @tag2: Contract.Tag -> @h2: Is(V.Tag.is_hard(at2, tag2)) -> Sl.Tag.Hard(at2, tag2)}(p, D.tag(q, p), eb), {==}}, eb => hard_goal(p, t, q, V.Asked.ask(rest, q), hard_asked(rest, q))), hard_goal(p, t, q, V.Asked.ask(rest, q), hard_asked(rest, q)))

# A name that the question does not have
# --------------------------------------

def Short(k: Name(), n: Nat) -> Data:
  Is(Nat.is_le(List.length(&2, Word(8n), k), n))

def long_other(k: Name(), n: Nat, h: Short(k, n)) -> {Sd.Name.is_eq(k, V.Name.of(1n+n)) == False{} : Bool}:
  match k n:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      K.ff({Sd.Name.is_eq(k, V.Name.of(1n)) == False{} : Bool}, h)
    case Con{+c, +rest} 1n+m:
      By.bool(Sd.Byte.is_eq(c, Sd.Byte.from_u32(120)), a => {Bool.and(a, Sd.Name.is_eq(rest, V.Name.of(1n+m))) == False{} : Bool}, long_other(rest, m, h), {==})

def longer_own(k: Name(), n: Nat) -> Short(k, V.Name.longer(k, n)):
  match k n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{_, rest} 0n:
      longer_own(rest, 0n)
    case Con{_, rest} 1n+m:
      longer_own(rest, m)

def longer_rest(k: Name(), n: Nat, +m: Nat, h: Is(Nat.is_le(m, n))) -> Is(Nat.is_le(m, V.Name.longer(k, n))):
  match k n m:
    case Nil{} n m:
      h
    case Con{_, _} 0n 0n:
      {==}
    case Con{_, _} 0n 1n+m:
      K.ff(Is(Nat.is_le(1n+m, V.Name.longer(k, 0n))), h)
    case Con{_, _} 1n+n 0n:
      {==}
    case Con{_, rest} 1n+n 1n+m:
      longer_rest(rest, n, m, h)

def tag_rest(asked: List<&2, D.Asked>, +n: Nat, +r: Contract.Tag, +h: Is(Nat.is_le(V.Asked.longest(asked), n))) -> {D.Asked.tag(asked, D.Position{V.Name.of(1n+n), D.Claim.True{}}, r) == r : Contract.Tag}:
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, +c}, +t}, +rest}:
      +m = V.Asked.longest(rest)
      +l = V.Name.longer(k, m)
      By.bool(D.Position.is_eq(D.Position{k, c}, D.Position{V.Name.of(1n+n), D.Claim.True{}}), b => @e: {b == False{} : Bool} -> {D.Asked.tag.if(b, t, D.Asked.tag(rest, D.Position{V.Name.of(1n+n), D.Claim.True{}}, r)) == r : Contract.Tag}, e => K.ft({t == r : Contract.Tag}, e), e => tag_rest(rest, n, r, K.le.trans(m, l, n, longer_rest(k, m, m, K.le.refl(m)), h)))((%Equal.sym(Bool, Sd.Name.is_eq(k, V.Name.of(1n+n)), False{}, long_other(k, n, K.le.trans(List.length(&2, Word(8n), k), l, n, longer_own(k, m), h))) : {Bool.and(_, D.Claim.is_eq(c, D.Claim.True{})) == False{} : Bool}; {==}))

def hard(q: D.Question, +names: Nm.Trie<Bool>) -> Hard(q, V.Question.ask(q, names)):
  match q:
    case D.Question{+asked, rest}:
      {\{Some: _ => rest2 => Unit{}; \{None: \{Contract.Ignore: hard_asked(asked, D.Question{asked, Contract.Ignore{}}); \{Contract.Obey: Tuple{Unit{}, tag_rest(asked, V.Asked.longest(asked), Contract.Obey{}, K.le.refl(V.Asked.longest(asked)))}; \{Contract.Break: Tuple{Unit{}, tag_rest(asked, V.Asked.longest(asked), Contract.Break{}, K.le.refl(V.Asked.longest(asked)))}; \{}}}}; \{}}} : @m2: Maybe<&2, V.Misnamed> -> @rest3: Contract.Tag -> Hard(D.Question{asked, rest3}, V.Ask.rest(m2, asked, rest3))}(V.Asked.bad(asked, names), rest)

# A name that the book does not have
# ----------------------------------

type Missing<-asked: List<&2, D.Asked>, -book: H.Defs(), -m: V.Misnamed> is Data:
  Missing{k: Name(), em: {V.Misnamed{False{}, k} == m : V.Misnamed}, hq: Is(Th.Names.has(Sl.Asked.names(asked), k)), hb: {Th.Names.has(Sl.Defs.names(book), k) == False{} : Bool}}

def missing_next(-p: D.Asked, +k: Name(), +rest: List<&2, D.Asked>, -book: H.Defs(), -m: V.Misnamed, en: {Sl.Asked.names(Con{p, rest}) == Con{k, Sl.Asked.names(rest)} : Names()}, x: Missing<rest, book, m>) -> Missing<Con{p, rest}, book, m>:
  match x:
    case Missing{+j, em, hq, hb}:
      Missing{j, em, (%Equal.sym(Names(), Sl.Asked.names(Con{p, rest}), Con{k, Sl.Asked.names(rest)}, en) : Is(Th.Names.has(_, j)); F.or_r(Sd.Name.is_eq(k, j), Th.Names.has(Sl.Asked.names(rest), j), hq)), hb}

def missing_if(x: Maybe<&2, Bool>, +book: H.Defs(), +k: Name(), +c: D.Claim, +t: Contract.Tag, +rest: List<&2, D.Asked>, +m: V.Misnamed, ex: {Nm.Trie.get(Bool, k, H.Known(book)) == x : Maybe<&2, Bool>},
  e: {V.Name.missing(x, k, V.Asked.bad(rest, H.Known(book))) == Some{m} : Maybe<&2, V.Misnamed>}, go: {V.Asked.bad(rest, H.Known(book)) == Some{m} : Maybe<&2, V.Misnamed>} -> Missing<rest, book, m>) -> Missing<Con{D.Asked{D.Position{k, c}, t}, rest}, book, m>:
  match x:
    case Some{_}:
      missing_next(D.Asked{D.Position{k, c}, t}, k, rest, book, m, {==}, go(e))
    case None{}:
      Missing{k, Equal.cong(Maybe<&2, V.Misnamed>, V.Misnamed, y => {\{Some: m2 => m2; \{None: m; \{}}} : @m3: Maybe<&2, V.Misnamed> -> V.Misnamed}(y), Some{V.Misnamed{False{}, k}}, Some{m}, e), F.or_l(Sd.Name.is_eq(k, k), Th.Names.has(Sl.Asked.names(rest), k), Np.name.refl(k)),
        H.none_there(book, k, (%H.counted(book, k) : {_ == x : Maybe<&2, Bool>}; ex))}

def missing(asked: List<&2, D.Asked>, +book: H.Defs(), +m: V.Misnamed, e: {V.Asked.bad(asked, H.Known(book)) == Some{m} : Maybe<&2, V.Misnamed>}) -> Missing<asked, book, m>:
  match asked:
    case Nil{}:
      K.ff(Missing<Nil{}, book, m>, Equal.cong(Maybe<&2, V.Misnamed>, Bool, y => Maybe.is_some(&2, V.Misnamed, y), None{}, Some{m}, e))
    case Con{D.Asked{D.Position{+k, +c}, +t}, +rest}:
      missing_if(Nm.Trie.get(Bool, k, H.Known(book)), book, k, c, t, rest, m, {==}, e, g => missing(rest, book, m, g))

# the hint of a question that asks for no defs is true
def Bad.True(i: D.Instance, q: D.Question, a: V.Ask) -> Type:
  match a:
    case V.Ask.bad{m}:
      @left: U32 -> Sl.Hint.True(i, left, V.Misnamed.hint(m, None{}), q)
    case _:
      Unit

def bad_hint(-asked: List<&2, D.Asked>, -r: Contract.Tag, -book: H.Defs(), -open: Names(), -m: V.Misnamed, x: Missing<asked, book, m>) -> @left: U32 -> Sl.Hint.True(D.Instance{book, open}, left, V.Misnamed.hint(m, None{}), D.Question{asked, r}):
  match x:
    case Missing{_, em, +hq, +hb}:
      left => (%em : Sl.Hint.True(D.Instance{book, open}, left, V.Misnamed.hint(_, None{}), D.Question{asked, r}); Tuple{hq, hb})

def again_plain(looks: Bool, -i: D.Instance, -q: D.Question, -at: D.Position, +p: D.Question, -rest: V.Ask, h: Bad.True(i, q, rest), +at2: D.Position, e: {at2 == at : D.Position}) -> Bad.True(i, q, V.Hard.again(looks, at, p, rest)):
  match looks:
    case True{}:
      %e : Bad.True(i, q, V.Hard.again(looks, _, p, rest))
      By.bool(V.Tag.is_hard(at2, D.tag(p, at2)), b => Bad.True(i, q, V.Ask.if(b, at2, D.tag(p, at2), rest)), Unit{}, h)
    case False{}:
      h

def goal_plain(at: D.Position, tag: Contract.Tag, -i: D.Instance, -q: D.Question, +rest: V.Ask, h: Bad.True(i, q, rest)) -> Bad.True(i, q, V.Ask.goal(at, tag, rest)):
  match at tag:
    case D.Position{k, D.Claim.Proven{}} Contract.Obey{}:
      match rest:
        case V.Ask.goals{_}:
          Unit{}
        case V.Ask.bad{_}:
          h
        case V.Ask.open{_, _}:
          h
    case D.Position{_, D.Claim.Proven{}} Contract.Break{}:
      h
    case D.Position{_, D.Claim.Proven{}} Contract.Ignore{}:
      h
    case D.Position{_, D.Claim.True{}} Contract.Obey{}:
      h
    case D.Position{_, D.Claim.True{}} Contract.Break{}:
      h
    case D.Position{_, D.Claim.True{}} Contract.Ignore{}:
      h

def asked_plain(asked: List<&2, D.Asked>, -i: D.Instance, -q: D.Question, +p: D.Question) -> Bad.True(i, q, V.Asked.ask(asked, p)):
  match asked:
    case Nil{}:
      Unit{}
    case Con{D.Asked{+at, +t}, +rest}:
      again_plain(V.Tag.is_hard(at, t), i, q, at, p, V.Ask.goal(at, t, V.Asked.ask(rest, p)), goal_plain(at, t, i, q, V.Asked.ask(rest, p), asked_plain(rest, i, q, p)), at, {==})

def bad_rest(m: Maybe<&2, V.Misnamed>, rest: Contract.Tag, +asked: List<&2, D.Asked>, +book: H.Defs(), -open: Names(), em: {V.Asked.bad(asked, H.Known(book)) == m : Maybe<&2, V.Misnamed>}) -> Bad.True(D.Instance{book, open}, D.Question{asked, rest}, V.Ask.rest(m, asked, rest)):
  match m rest:
    case Some{+m} rest:
      bad_hint(asked, rest, book, open, m, missing(asked, book, m, em))
    case None{} Contract.Ignore{}:
      asked_plain(asked, D.Instance{book, open}, D.Question{asked, rest}, D.Question{asked, rest})
    case None{} Contract.Obey{}:
      Unit{}
    case None{} Contract.Break{}:
      Unit{}

def bad(q: D.Question, +book: H.Defs(), -open: Names()) -> Bad.True(D.Instance{book, open}, q, V.Question.ask(q, H.Known(book))):
  match q:
    case D.Question{+asked, rest}:
      bad_rest(V.Asked.bad(asked, H.Known(book)), rest, asked, book, open, {==})

# The names of a question
# -----------------------

# The names of a question
# -----------------------

def In(ks: Names(), js: Names()) -> Data:
  O.In(ks, js)

def asked_in(asked: List<&2, D.Asked>, +q: D.Question, +ks: Names(), e: {V.Asked.ask(asked, q) == V.Ask.goals{ks} : V.Ask}) -> In(ks, Sl.Asked.names(asked)):
  match asked:
    case Nil{}:
      %Equal.cong(V.Ask, Names(), a => F.Ask.ks(a), V.Ask.goals{Nil{}}, V.Ask.goals{ks}, e) : In(_, Nil{})
      {==}
    case Con{D.Asked{+p, +t}, +rest}:
      +ask = V.Asked.ask(rest, q)
      {\{D.Position: +k => +c => \{F.Goal: +more2 => er2 => es => (%Equal.sym(Names(), ks, F.Names.put(F.Tag.is_goal(D.Position{k, c}, t), k, more2), es) : In(_, Con{k, Sl.Asked.names(rest)}); {\{True: K.and.i(Th.Names.has(Con{k, Sl.Asked.names(rest)}, k), Th.Names.within(more2, Con{k, Sl.Asked.names(rest)}), F.or_l(Sd.Name.is_eq(k, k), Th.Names.has(Sl.Asked.names(rest), k), Np.name.refl(k)), O.in_more(more2, Sl.Asked.names(rest), k, asked_in(rest, q, more2, er2))); \{False: O.in_more(more2, Sl.Asked.names(rest), k, asked_in(rest, q, more2, er2)); \{}}} : @b2: Bool -> In(F.Names.put(b2, k, more2), Con{k, Sl.Asked.names(rest)})}(F.Tag.is_goal(D.Position{k, c}, t))); \{}}; \{}} : @at2: D.Position -> @x2: F.Goal<at2, t, ask, ks> -> In(ks, Sl.Asked.names(Con{D.Asked{at2, t}, rest}))}(p, F.goal(p, t, ask, ks, {\{F.Strip: e2 => _ => e2; \{}} : @x3: F.Strip<V.Tag.is_hard(p, t), p, q, V.Ask.goal(p, t, ask), ks> -> {V.Ask.goal(p, t, ask) == V.Ask.goals{ks} : V.Ask}}(F.strip(V.Tag.is_hard(p, t), p, q, V.Ask.goal(p, t, ask), ks, e))))

# the names of the goals are names of the question
def names_in(q: D.Question, +names: Nm.Trie<Bool>, +ks: Names(), e: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}) -> In(ks, Sl.Question.names(q)):
  match q:
    case D.Question{+asked, r}:
      {\{Some: +m2 => r2 => e2 => F.not_goals(In(ks, Sl.Asked.names(asked)), V.Ask.bad{m2}, ks, e2, {==}); \{None: \{Contract.Ignore: e2 => asked_in(asked, D.Question{asked, Contract.Ignore{}}, ks, e2); \{Contract.Obey: e2 => F.not_goals(In(ks, Sl.Asked.names(asked)), V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e2, {==}); \{Contract.Break: e2 => F.not_goals(In(ks, Sl.Asked.names(asked)), V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e2, {==}); \{}}}}; \{}}} : @m3: Maybe<&2, V.Misnamed> -> @r3: Contract.Tag -> @e2: {V.Ask.rest(m3, asked, r3) == V.Ask.goals{ks} : V.Ask} -> In(ks, Sl.Asked.names(asked))}(V.Asked.bad(asked, names), r, e)

def known_in(asked: List<&2, D.Asked>, +js: Names(), +h: {Sl.Asked.Known(asked, js) == True{} : Bool}) -> In(Sl.Asked.names(asked), js):
  match asked:
    case Nil{}:
      {==}
    case Con{D.Asked{D.Position{+k, _}, _}, +rest}:
      K.and.i(Th.Names.has(js, k), Th.Names.within(Sl.Asked.names(rest), js), K.and.l(Th.Names.has(js, k), Sl.Asked.Known(rest, js), h), known_in(rest, js, K.and.r(Th.Names.has(js, k), Sl.Asked.Known(rest, js), h)))

# the book has each name of the goals
def book_in(+q: D.Question, +i: D.Instance, +ks: Names(), +e: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}) -> In(ks, Sl.Defs.names(Sl.Instance.book(i))):
  Pl.in_two(ks, Sl.Question.names(q), Sl.Defs.names(Sl.Instance.book(i)), names_in(q, Sp.Names.marked(i), ks, e), {\{D.Question: +asked => _ => h2 => known_in(asked, Sl.Defs.names(Sl.Instance.book(i)), h2); \{}} : @q2: D.Question -> @h2: Sl.Question.Known(i, q2) -> In(Sl.Question.names(q2), Sl.Defs.names(Sl.Instance.book(i)))}(q, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, e)))
