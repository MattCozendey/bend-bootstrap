import Base
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./solver_bodies.bend as Bo
import ./solver_found.bend as F
import ./solver_hints.bend as H
import ./solver_out.bend as O
import ./solver_plain.bend as Pl
import ./ctx.bend as Ctx

# What a question asks, and the hints that need no run
# ====================================================
#
# A question with a tag that the solver has no way for gets the tag back. A question with a name that the book does not
# have gets the name back. The names of a question that is left are of the question, and the book has each one.

# A tag with no way yet
# ---------------------

def Hard(q: D.Question, a: V.Ask) -> Type:
  match a:
    case V.Ask.open{at, tag}: Sigma<Sl.Tag.Hard(at, tag), _ => {D.tag(q, at) == tag : Contract.Tag}>
    case _: Unit

def hard_tag(at: D.Position, tag: Contract.Tag, h: Ctx.Is(V.Tag.is_hard(at, tag))) -> Sl.Tag.Hard(at, tag):
  match at tag:
    case D.Position{k, D.Claim.Proven{}} Contract.Break{}: Unit{}
    case D.Position{k, D.Claim.Proven{}} Contract.Obey{}: K.ff(Empty, h)
    case D.Position{k, D.Claim.Proven{}} Contract.Ignore{}: K.ff(Empty, h)
    case D.Position{k, D.Claim.True{}} Contract.Break{}: Unit{}
    case D.Position{k, D.Claim.True{}} Contract.Obey{}: Unit{}
    case D.Position{k, D.Claim.True{}} Contract.Ignore{}: K.ff(Empty, h)

def hard_if(b: Bool, +at: D.Position, +tag: Contract.Tag, -q: D.Question, -rest: V.Ask, eb: {V.Tag.is_hard(at, tag) == b : Bool}, et: {D.tag(q, at) == tag : Contract.Tag}, h: Hard(q, rest)) -> Hard(q, V.Ask.if(b, at, tag, rest)):
  match b:
    case True{}: Tuple{hard_tag(at, tag, eb), et}
    case False{}: h

def hard_again(looks: Bool, +at: D.Position, +q: D.Question, -rest: V.Ask, h: Hard(q, rest)) -> Hard(q, V.Hard.again(looks, at, q, rest)):
  match looks:
    case True{}: hard_if(V.Tag.is_hard(at, D.tag(q, at)), at, D.tag(q, at), q, rest, {==}, {==}, h)
    case False{}: h

def hard_put(+k: Ctx.Name(), -q: D.Question, rest: V.Ask, h: Hard(q, rest)) -> Hard(q, V.Ask.goal(D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, rest)):
  match rest:
    case V.Ask.goals{ks}: Unit{}
    case V.Ask.bad{m}: Unit{}
    case V.Ask.open{at, tag}: h

def hard_goal(at: D.Position, tag: Contract.Tag, -q: D.Question, +rest: V.Ask, h: Hard(q, rest)) -> Hard(q, V.Ask.goal(at, tag, rest)):
  match at tag:
    case D.Position{+k, D.Claim.Proven{}} Contract.Obey{}: hard_put(k, q, rest, h)
    case D.Position{k, D.Claim.Proven{}} Contract.Break{}: h
    case D.Position{k, D.Claim.Proven{}} Contract.Ignore{}: h
    case D.Position{k, D.Claim.True{}} Contract.Obey{}: h
    case D.Position{k, D.Claim.True{}} Contract.Break{}: h
    case D.Position{k, D.Claim.True{}} Contract.Ignore{}: h

def hard_asked(asked: List<&2, D.Asked>, +q: D.Question) -> Hard(q, V.Asked.ask(asked, q)):
  match asked:
    case Nil{}: Unit{}
    case Con{D.Asked{+p, +t}, +rest}: hard_again(V.Tag.is_hard(p, t), p, q, V.Ask.goal(p, t, V.Asked.ask(rest, q)), hard_goal(p, t, q, V.Asked.ask(rest, q), hard_asked(rest, q)))

# A name that the question does not have
# --------------------------------------

def Short(k: Ctx.Name(), n: Nat) -> Data:
  Ctx.Is(Nat.is_le(List.length(&2, Word(8n), k), n))

def and_no(a: Bool, -b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}: h
    case False{}: {==}

def and_left(-a: Bool, -b: Bool, h: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {Bool.and(_, b) == False{} : Bool}
  {==}

def of_len(n: Nat) -> {List.length(&2, Word(8n), V.Name.of(n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n++m: Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(8n), V.Name.of(m)), m, of_len(m))

def le_succ_no(n: Nat, h: {Nat.is_le(1n+n, n) == True{} : Bool}) -> {True{} == False{} : Bool}:
  match n:
    case 0n: Equal.sym(Bool, False{}, True{}, h)
    case 1n+m: le_succ_no(m, h)

def long_go(b: Bool, +k: Ctx.Name(), +n: Nat, h: Short(k, n), eb: {Sd.Name.is_eq(k, V.Name.of(1n+n)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +h1 = {(%Np.name.eq(k, V.Name.of(1n+n), eb) : Short(_, n); h) : {Nat.is_le(List.length(&2, Word(8n), V.Name.of(1n+n)), n) == True{} : Bool}}
      le_succ_no(n, (%of_len(1n+n) : {Nat.is_le(_, n) == True{} : Bool}; h1))

def long_other(+k: Ctx.Name(), +n: Nat, h: Short(k, n)) -> {Sd.Name.is_eq(k, V.Name.of(1n+n)) == False{} : Bool}:
  long_go(Sd.Name.is_eq(k, V.Name.of(1n+n)), k, n, h, {==})

def longer_own(k: Ctx.Name(), n: Nat) -> Short(k, V.Name.longer(k, n)):
  match k n:
    case Nil{} 0n: {==}
    case Nil{} 1n+_: {==}
    case Con{_, rest} 0n: longer_own(rest, 0n)
    case Con{_, rest} 1n+m: longer_own(rest, m)

def longer_rest(k: Ctx.Name(), n: Nat, +m: Nat, h: Ctx.Is(Nat.is_le(m, n))) -> Ctx.Is(Nat.is_le(m, V.Name.longer(k, n))):
  match k n m:
    case Nil{} n m: h
    case Con{_, rest} 0n 0n: {==}
    case Con{c, rest} 0n 1n+m: K.ff(Ctx.Is(Nat.is_le(1n+m, V.Name.longer(Con{c, rest}, 0n))), h)
    case Con{_, rest} 1n+n 0n: {==}
    case Con{_, rest} 1n+n 1n+m: longer_rest(rest, n, m, h)

def not_at(b: Bool, -t: Contract.Tag, -more: Contract.Tag, -r: Contract.Tag, e: {b == False{} : Bool}, h: {more == r : Contract.Tag}) -> {D.Asked.tag.if(b, t, more) == r : Contract.Tag}:
  match b:
    case True{}: K.ft({t == r : Contract.Tag}, e)
    case False{}: h

def tag_rest(asked: List<&2, D.Asked>, +n: Nat, +r: Contract.Tag, +h: Ctx.Is(Nat.is_le(V.Asked.longest(asked), n))) -> {D.Asked.tag(asked, D.Position{V.Name.of(1n+n), D.Claim.True{}}, r) == r : Contract.Tag}:
  match asked:
    case Nil{}: {==}
    case Con{D.Asked{D.Position{+k, +c}, +t}, +rest}:
      +m = V.Asked.longest(rest)
      +l = V.Name.longer(k, m)
      not_at(D.Position.is_eq(D.Position{k, c}, D.Position{V.Name.of(1n+n), D.Claim.True{}}), t, D.Asked.tag(rest, D.Position{V.Name.of(1n+n), D.Claim.True{}}, r), r, and_left(Sd.Name.is_eq(k, V.Name.of(1n+n)), D.Claim.is_eq(c, D.Claim.True{}), long_other(k, n, K.le.trans(List.length(&2, Word(8n), k), l, n, longer_own(k, m), h))), tag_rest(rest, n, r, K.le.trans(m, l, n, longer_rest(k, m, m, K.le.refl(m)), h)))

def hard_rest(m: Maybe<&2, V.Misnamed>, +asked: List<&2, D.Asked>, rest: Contract.Tag) -> Hard(D.Question{asked, rest}, V.Ask.rest(m, asked, rest)):
  match m rest:
    case Some{_} rest: Unit{}
    case None{} Contract.Ignore{}: hard_asked(asked, D.Question{asked, Contract.Ignore{}})
    case None{} Contract.Obey{}: Tuple{Unit{}, tag_rest(asked, V.Asked.longest(asked), Contract.Obey{}, K.le.refl(V.Asked.longest(asked)))}
    case None{} Contract.Break{}: Tuple{Unit{}, tag_rest(asked, V.Asked.longest(asked), Contract.Break{}, K.le.refl(V.Asked.longest(asked)))}

def hard(q: D.Question, +names: Nm.Trie<Bool>) -> Hard(q, V.Question.ask(q, names)):
  match q:
    case D.Question{+asked, rest}: hard_rest(V.Asked.bad(asked, names), asked, rest)

# A name that the book does not have
# ----------------------------------

type Missing<-asked: List<&2, D.Asked>, -book: H.Defs(), -m: V.Misnamed> is Data:
  Missing{k: Ctx.Name(), em: {V.Misnamed{False{}, k} == m : V.Misnamed}, hq: Ctx.Is(Th.Names.has(Sl.Asked.names(asked), k)), hb: {Th.Names.has(Sl.Defs.names(book), k) == False{} : Bool}}

def some_of(m: Maybe<&2, V.Misnamed>, d: V.Misnamed) -> V.Misnamed:
  match m:
    case Some{m}: m
    case None{}: d

def missing_next(-p: D.Asked, +k: Ctx.Name(), +rest: List<&2, D.Asked>, -book: H.Defs(), -m: V.Misnamed, en: {Sl.Asked.names(Con{p, rest}) == Con{k, Sl.Asked.names(rest)} : Ctx.Names()}, x: Missing<rest, book, m>) -> Missing<Con{p, rest}, book, m>:
  match x:
    case Missing{+j, em, hq, hb}: Missing{j, em, (%Equal.sym(Ctx.Names(), Sl.Asked.names(Con{p, rest}), Con{k, Sl.Asked.names(rest)}, en) : Ctx.Is(Th.Names.has(_, j)); F.or_r(Sd.Name.is_eq(k, j), Th.Names.has(Sl.Asked.names(rest), j), hq)), hb}

def missing_if(x: Maybe<&2, Bool>, +book: H.Defs(), +k: Ctx.Name(), +c: D.Claim, +t: Contract.Tag, +rest: List<&2, D.Asked>, +m: V.Misnamed, ex: {Nm.Trie.get(Bool, k, H.Known(book)) == x : Maybe<&2, Bool>}, e: {V.Name.missing(x, k, V.Asked.bad(rest, H.Known(book))) == Some{m} : Maybe<&2, V.Misnamed>}, go: {V.Asked.bad(rest, H.Known(book)) == Some{m} : Maybe<&2, V.Misnamed>} -> Missing<rest, book, m>) -> Missing<Con{D.Asked{D.Position{k, c}, t}, rest}, book, m>:
  match x:
    case Some{_}: missing_next(D.Asked{D.Position{k, c}, t}, k, rest, book, m, {==}, go(e))
    case None{}:
      Missing{k, Equal.cong(Maybe<&2, V.Misnamed>, V.Misnamed, y => some_of(y, m), Some{V.Misnamed{False{}, k}}, Some{m}, e), F.or_l(Sd.Name.is_eq(k, k), Th.Names.has(Sl.Asked.names(rest), k), Np.name.refl(k)),
        H.none_there(book, k, (%H.counted(book, k) : {_ == None{} : Maybe<&2, Bool>}; ex))}

def missing(asked: List<&2, D.Asked>, +book: H.Defs(), +m: V.Misnamed, e: {V.Asked.bad(asked, H.Known(book)) == Some{m} : Maybe<&2, V.Misnamed>}) -> Missing<asked, book, m>:
  match asked:
    case Nil{}: K.ff(Missing<Nil{}, book, m>, Equal.cong(Maybe<&2, V.Misnamed>, Bool, y => Maybe.is_some(&2, V.Misnamed, y), None{}, Some{m}, e))
    case Con{D.Asked{D.Position{+k, +c}, +t}, +rest}: missing_if(Nm.Trie.get(Bool, k, H.Known(book)), book, k, c, t, rest, m, {==}, e, g => missing(rest, book, m, g))

# the hint of a question that asks for no defs is true
def Bad.True(i: D.Instance, q: D.Question, a: V.Ask) -> Type:
  match a:
    case V.Ask.bad{m}: @left: U32 -> Sl.Hint.True(i, left, V.Misnamed.hint(m, None{}), q)
    case _: Unit

def bad_hint(-asked: List<&2, D.Asked>, -r: Contract.Tag, -book: H.Defs(), -open: Ctx.Names(), -m: V.Misnamed, x: Missing<asked, book, m>) -> @left: U32 -> Sl.Hint.True(D.Instance{book, open}, left, V.Misnamed.hint(m, None{}), D.Question{asked, r}):
  match x:
    case Missing{+k, em, +hq, +hb}:
      left => (%em : Sl.Hint.True(D.Instance{book, open}, left, V.Misnamed.hint(_, None{}), D.Question{asked, r}); Tuple{hq, hb})

def if_plain(b: Bool, -i: D.Instance, -q: D.Question, -at: D.Position, -tag: Contract.Tag, -rest: V.Ask, h: Bad.True(i, q, rest)) -> Bad.True(i, q, V.Ask.if(b, at, tag, rest)):
  match b:
    case True{}: Unit{}
    case False{}: h

def again_plain(looks: Bool, -i: D.Instance, -q: D.Question, -at: D.Position, +p: D.Question, -rest: V.Ask, h: Bad.True(i, q, rest), +at2: D.Position, e: {at2 == at : D.Position}) -> Bad.True(i, q, V.Hard.again(looks, at, p, rest)):
  match looks:
    case True{}: %e : Bad.True(i, q, V.Hard.again(True{}, _, p, rest)); if_plain(V.Tag.is_hard(at2, D.tag(p, at2)), i, q, at2, D.tag(p, at2), rest, h)
    case False{}: h

def put_plain(-k: Ctx.Name(), -i: D.Instance, -q: D.Question, rest: V.Ask, h: Bad.True(i, q, rest)) -> Bad.True(i, q, V.Ask.goal(D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, rest)):
  match rest:
    case V.Ask.goals{ks}: Unit{}
    case V.Ask.bad{m}: h
    case V.Ask.open{at, tag}: h

def goal_plain(at: D.Position, tag: Contract.Tag, -i: D.Instance, -q: D.Question, +rest: V.Ask, h: Bad.True(i, q, rest)) -> Bad.True(i, q, V.Ask.goal(at, tag, rest)):
  match at tag:
    case D.Position{k, D.Claim.Proven{}} Contract.Obey{}: put_plain(k, i, q, rest, h)
    case D.Position{k, D.Claim.Proven{}} Contract.Break{}: h
    case D.Position{k, D.Claim.Proven{}} Contract.Ignore{}: h
    case D.Position{k, D.Claim.True{}} Contract.Obey{}: h
    case D.Position{k, D.Claim.True{}} Contract.Break{}: h
    case D.Position{k, D.Claim.True{}} Contract.Ignore{}: h

def asked_plain(asked: List<&2, D.Asked>, -i: D.Instance, -q: D.Question, +p: D.Question) -> Bad.True(i, q, V.Asked.ask(asked, p)):
  match asked:
    case Nil{}: Unit{}
    case Con{D.Asked{+at, +t}, +rest}: again_plain(V.Tag.is_hard(at, t), i, q, at, p, V.Ask.goal(at, t, V.Asked.ask(rest, p)), goal_plain(at, t, i, q, V.Asked.ask(rest, p), asked_plain(rest, i, q, p)), at, {==})

def bad_rest(m: Maybe<&2, V.Misnamed>, rest: Contract.Tag, +asked: List<&2, D.Asked>, +book: H.Defs(), -open: Ctx.Names(), em: {V.Asked.bad(asked, H.Known(book)) == m : Maybe<&2, V.Misnamed>}) -> Bad.True(D.Instance{book, open}, D.Question{asked, rest}, V.Ask.rest(m, asked, rest)):
  match m rest:
    case Some{+m} rest: bad_hint(asked, rest, book, open, m, missing(asked, book, m, em))
    case None{} Contract.Ignore{}: asked_plain(asked, D.Instance{book, open}, D.Question{asked, Contract.Ignore{}}, D.Question{asked, Contract.Ignore{}})
    case None{} Contract.Obey{}: Unit{}
    case None{} Contract.Break{}: Unit{}

def bad(q: D.Question, +book: H.Defs(), -open: Ctx.Names()) -> Bad.True(D.Instance{book, open}, q, V.Question.ask(q, H.Known(book))):
  match q:
    case D.Question{+asked, rest}: bad_rest(V.Asked.bad(asked, H.Known(book)), rest, asked, book, open, {==})

# The names of a question
# -----------------------

# The names of a question
# -----------------------

def In(ks: Ctx.Names(), js: Ctx.Names()) -> Data:
  O.In(ks, js)

def in_two(ks: Ctx.Names(), +k: Ctx.Name(), +js: Ctx.Names(), +h: In(ks, js)) -> In(Con{k, ks}, Con{k, js}):
  K.and.i(Th.Names.has(Con{k, js}, k), Th.Names.within(ks, Con{k, js}), F.or_l(Sd.Name.is_eq(k, k), Th.Names.has(js, k), Np.name.refl(k)), O.in_more(ks, js, k, h))

def in_put(b: Bool, +k: Ctx.Name(), +more: Ctx.Names(), +js: Ctx.Names(), h: In(more, js)) -> In(F.Names.put(b, k, more), Con{k, js}):
  match b:
    case True{}: in_two(more, k, js, h)
    case False{}: O.in_more(more, js, k, h)

def in_goal(at: D.Position, +t: Contract.Tag, +rest: List<&2, D.Asked>, -ask: V.Ask, -ks: Ctx.Names(), x: F.Goal<at, t, ask, ks>, go: @more: Ctx.Names() -> {ask == V.Ask.goals{more} : V.Ask} -> In(more, Sl.Asked.names(rest))) -> In(ks, Sl.Asked.names(Con{D.Asked{at, t}, rest})):
  match at x:
    case D.Position{+k, +c} F.Goal{+more, er, es}: %Equal.sym(Ctx.Names(), ks, F.Names.put(F.Tag.is_goal(D.Position{k, c}, t), k, more), es) : In(_, Con{k, Sl.Asked.names(rest)}); in_put(F.Tag.is_goal(D.Position{k, c}, t), k, more, Sl.Asked.names(rest), go(more, er))

def strip_e(-looks: Bool, -p: D.Position, -q: D.Question, -rest: V.Ask, -ks: Ctx.Names(), x: F.Strip<looks, p, q, rest, ks>) -> {rest == V.Ask.goals{ks} : V.Ask}:
  match x:
    case F.Strip{e, _}: e

def goals_ks(-ks: Ctx.Names(), -js: Ctx.Names(), e: {V.Ask.goals{js} == V.Ask.goals{ks} : V.Ask}) -> {js == ks : Ctx.Names()}:
  Equal.cong(V.Ask, Ctx.Names(), a => F.Ask.ks(a), V.Ask.goals{js}, V.Ask.goals{ks}, e)

def asked_in(asked: List<&2, D.Asked>, +q: D.Question, +ks: Ctx.Names(), e: {V.Asked.ask(asked, q) == V.Ask.goals{ks} : V.Ask}) -> In(ks, Sl.Asked.names(asked)):
  match asked:
    case Nil{}: %goals_ks(ks, Nil{}, e) : In(_, Nil{}); {==}
    case Con{D.Asked{+p, +t}, +rest}:
      +ask = V.Asked.ask(rest, q)
      in_goal(p, t, rest, ask, ks, F.goal(p, t, ask, ks, strip_e(V.Tag.is_hard(p, t), p, q, V.Ask.goal(p, t, ask), ks, F.strip(V.Tag.is_hard(p, t), p, q, V.Ask.goal(p, t, ask), ks, e))), +more => er => asked_in(rest, q, more, er))

def rest_in(m: Maybe<&2, V.Misnamed>, +asked: List<&2, D.Asked>, r: Contract.Tag, +ks: Ctx.Names(), e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}) -> In(ks, Sl.Asked.names(asked)):
  match m r:
    case Some{+m} r: F.not_goals(In(ks, Sl.Asked.names(asked)), V.Ask.bad{m}, ks, e, {==})
    case None{} Contract.Ignore{}: asked_in(asked, D.Question{asked, Contract.Ignore{}}, ks, e)
    case None{} Contract.Obey{}: F.not_goals(In(ks, Sl.Asked.names(asked)), V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e, {==})
    case None{} Contract.Break{}: F.not_goals(In(ks, Sl.Asked.names(asked)), V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e, {==})

# the names of the goals are names of the question
def names_in(q: D.Question, +names: Nm.Trie<Bool>, +ks: Ctx.Names(), e: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}) -> In(ks, Sl.Question.names(q)):
  match q:
    case D.Question{+asked, r}: rest_in(V.Asked.bad(asked, names), asked, r, ks, e)

def known_in(asked: List<&2, D.Asked>, +js: Ctx.Names(), +h: {Sl.Asked.Known(asked, js) == True{} : Bool}) -> In(Sl.Asked.names(asked), js):
  match asked:
    case Nil{}: {==}
    case Con{D.Asked{D.Position{+k, _}, _}, +rest}: K.and.i(Th.Names.has(js, k), Th.Names.within(Sl.Asked.names(rest), js), K.and.l(Th.Names.has(js, k), Sl.Asked.Known(rest, js), h), known_in(rest, js, K.and.r(Th.Names.has(js, k), Sl.Asked.Known(rest, js), h)))

def question_in(q: D.Question, +i: D.Instance, h: Sl.Question.Known(i, q)) -> In(Sl.Question.names(q), Sl.Defs.names(Sl.Instance.book(i))):
  match q:
    case D.Question{+asked, _}: known_in(asked, Sl.Defs.names(Sl.Instance.book(i)), h)

# the book has each name of the goals
def book_in(+q: D.Question, +i: D.Instance, +ks: Ctx.Names(), +e: {V.Question.ask(q, Sp.Names.marked(i)) == V.Ask.goals{ks} : V.Ask}) -> In(ks, Sl.Defs.names(Sl.Instance.book(i))):
  Pl.in_two(ks, Sl.Question.names(q), Sl.Defs.names(Sl.Instance.book(i)), names_in(q, Sp.Names.marked(i), ks, e), question_in(q, i, Bo.question_known(q, i, Sp.Names.marked(i), ks, {==}, e)))
