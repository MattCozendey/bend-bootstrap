import Base
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as S
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ./edit_refs.bend as R
import ./solver_check.bend as Ck
import ./solver_named.bend as Bo
import ../../../Shared/proofs/bools.bend as Bos

# What a question within some names asks
# ======================================

def Asked() -> Data:
  List<&2, S.Asked>

# the names that it asks for. A position with the tag Ignore asks nothing
def Names(asked: Asked()) -> R.Names():
  match asked:
    case Nil{}:
      Nil{}
    case Con{S.Asked{S.Position{_, _}, Contract.Ignore{}}, rest}:
      Names(rest)
    case Con{S.Asked{S.Position{k, _}, _}, rest}:
      Con{k, Names(rest)}

def asks(asked: Asked(), +ks: R.Names(), +q: S.Question, +h: Bos.True(Sl.Asked.within(asked, ks))) -> {V.Asked.ask(asked, q) == V.Ask.goals{Names(asked)} : V.Ask}:
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Obey{}}, +rest}:
      %Equal.sym(V.Ask, V.Asked.ask(rest, q), V.Ask.goals{Names(rest)}, asks(rest, ks, q, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(rest, ks), h))) :
        {V.Ask.goal(S.Position{k, S.Claim.Proven{}}, Contract.Obey{}, _) == V.Ask.goals{Con{k, Names(rest)}} : V.Ask}
      {==}
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Break{}}, +rest}:
      K.ff({V.Asked.ask(Con{S.Asked{S.Position{k, S.Claim.Proven{}}, Contract.Break{}}, rest}, q) == V.Ask.goals{Con{k, Names(rest)}} : V.Ask}, h)
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Ignore{}}, +rest}:
      asks(rest, ks, q, h)
    case Con{S.Asked{S.Position{+k, S.Claim.True{}}, Contract.Ignore{}}, +rest}:
      asks(rest, ks, q, h)
    case Con{S.Asked{S.Position{+k, S.Claim.True{}}, Contract.Obey{}}, +rest}:
      K.ff({V.Asked.ask(Con{S.Asked{S.Position{k, S.Claim.True{}}, Contract.Obey{}}, rest}, q) == V.Ask.goals{Con{k, Names(rest)}} : V.Ask}, h)
    case Con{S.Asked{S.Position{+k, S.Claim.True{}}, Contract.Break{}}, +rest}:
      K.ff({V.Asked.ask(Con{S.Asked{S.Position{k, S.Claim.True{}}, Contract.Break{}}, rest}, q) == V.Ask.goals{Con{k, Names(rest)}} : V.Ask}, h)

def asked_in(asked: Asked(), +ks: R.Names(), +h: Bos.True(Sl.Asked.within(asked, ks))) -> Bos.True(Th.Names.within(Names(asked), ks)):
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Obey{}}, +rest}:
      K.and.i(Th.Names.has(ks, k), Th.Names.within(Names(rest), ks), K.and.l(Th.Names.has(ks, k), Sl.Asked.within(rest, ks), h), asked_in(rest, ks, K.and.r(Th.Names.has(ks, k), Sl.Asked.within(rest, ks), h)))
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Break{}}, +rest}:
      K.ff(Bos.True(Th.Names.within(Con{k, Names(rest)}, ks)), h)
    case Con{S.Asked{S.Position{+k, S.Claim.Proven{}}, Contract.Ignore{}}, +rest}:
      asked_in(rest, ks, h)
    case Con{S.Asked{S.Position{+k, S.Claim.True{}}, Contract.Ignore{}}, +rest}:
      asked_in(rest, ks, h)
    case Con{S.Asked{S.Position{+k, S.Claim.True{}}, Contract.Obey{}}, +rest}:
      K.ff(Bos.True(Th.Names.within(Con{k, Names(rest)}, ks)), h)
    case Con{S.Asked{S.Position{+k, S.Claim.True{}}, Contract.Break{}}, +rest}:
      K.ff(Bos.True(Th.Names.within(Con{k, Names(rest)}, ks)), h)

# The names that the book has
# ---------------------------

def None_(m: Maybe<&2, V.Misnamed>) -> Data:
  {m == None{} : Maybe<&2, V.Misnamed>}

def found_step(m: Maybe<&2, Bool>, +k: R.Name(), +rest: Maybe<&2, V.Misnamed>, h: Bos.True(Ck.is_marked(m)), r: None_(rest)) -> None_(V.Name.missing(m, k, rest)):
  match m:
    case Some{b}:
      r
    case None{}:
      K.ff(None_(Some{V.Misnamed{False{}, k}}), h)

def none_bad(asked: Asked(), +ns: R.Names(), +h: Bos.True(Th.Names.within(Sl.Asked.names(asked), ns))) -> None_(V.Asked.bad(asked, V.Names.of(ns))):
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, cl}, t}, +rest}:
      found_step(Nm.Trie.get(Bool, k, V.Names.of(ns)), k, V.Asked.bad(rest, V.Names.of(ns)),
        (%Equal.sym(Bool, Y.Marks.has(k, V.Names.of(ns)), Th.Names.has(ns, k), Bo.named(ns, k)) : Bos.True(_); K.and.l(Th.Names.has(ns, k), Th.Names.within(Sl.Asked.names(rest), ns), h)),
        none_bad(rest, ns, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Asked.names(rest), ns), h)))

def not_none(-G: Type, -m: V.Misnamed, h: None_(Some{m})) -> G:
  K.ft(G, Equal.cong(Maybe<&2, V.Misnamed>, Bool, x => Maybe.is_some(&2, V.Misnamed, x), Some{m}, None{}, h))

def named_step(m: Maybe<&2, Bool>, +k: R.Name(), +rest: Maybe<&2, V.Misnamed>, -b: Bool, h: None_(V.Name.missing(m, k, rest)), go: None_(rest) -> Bos.True(b)) -> Bos.True(Bool.and(Ck.is_marked(m), b)):
  match m:
    case Some{x}:
      go(h)
    case None{}:
      not_none(Bos.True(False{}), V.Misnamed{False{}, k}, h)

def bad_named(asked: Asked(), +ns: R.Names(), h: None_(V.Asked.bad(asked, V.Names.of(ns)))) -> Bos.True(Th.Names.within(Sl.Asked.names(asked), ns)):
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, cl}, t}, +rest}:
      %Bo.named(ns, k) : Bos.True(Bool.and(_, Th.Names.within(Sl.Asked.names(rest), ns)))
      named_step(Nm.Trie.get(Bool, k, V.Names.of(ns)), k, V.Asked.bad(rest, V.Names.of(ns)), Th.Names.within(Sl.Asked.names(rest), ns), h, x => bad_named(rest, ns, x))

# The question
# ------------

def Question.names(q: S.Question) -> R.Names():
  match q:
    case S.Question{asked, _}:
      Names(asked)

# names that hold all names in it hold those that it asks for
def listed_step(+k: R.Name(), +js: R.Names(), +ns: R.Names(), +more: Bool, h: Bos.True(Bool.and(Th.Names.has(ns, k), more)), ih: Bos.True(Th.Names.within(js, ns))) -> Bos.True(Th.Names.within(Con{k, js}, ns)):
  K.and.i(Th.Names.has(ns, k), Th.Names.within(js, ns), K.and.l(Th.Names.has(ns, k), more, h), ih)

def listed_names(asked: Asked(), +ns: R.Names(), +h: Bos.True(Th.Names.within(Sl.Asked.names(asked), ns))) -> Bos.True(Th.Names.within(Names(asked), ns)):
  match asked:
    case Nil{}:
      {==}
    case Con{S.Asked{S.Position{+k, cl}, Contract.Ignore{}}, +rest}:
      listed_names(rest, ns, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Asked.names(rest), ns), h))
    case Con{S.Asked{S.Position{+k, cl}, Contract.Obey{}}, +rest}:
      listed_step(k, Names(rest), ns, Th.Names.within(Sl.Asked.names(rest), ns), h, listed_names(rest, ns, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Asked.names(rest), ns), h)))
    case Con{S.Asked{S.Position{+k, cl}, Contract.Break{}}, +rest}:
      listed_step(k, Names(rest), ns, Th.Names.within(Sl.Asked.names(rest), ns), h, listed_names(rest, ns, K.and.r(Th.Names.has(ns, k), Th.Names.within(Sl.Asked.names(rest), ns), h)))

def listed_in(q: S.Question, +ns: R.Names(), h: Bos.True(Th.Names.within(Sl.Question.names(q), ns))) -> Bos.True(Th.Names.within(Question.names(q), ns)):
  match q:
    case S.Question{+asked, _}:
      listed_names(asked, ns, h)

def question_in(q: S.Question, +ks: R.Names(), h: Bos.True(Sl.Question.within(q, ks))) -> Bos.True(Th.Names.within(Question.names(q), ks)):
  match q:
    case S.Question{+asked, Contract.Ignore{}}:
      asked_in(asked, ks, h)
    case S.Question{+asked, Contract.Obey{}}:
      K.ff(Bos.True(Th.Names.within(Names(asked), ks)), h)
    case S.Question{+asked, Contract.Break{}}:
      K.ff(Bos.True(Th.Names.within(Names(asked), ks)), h)

# when the book has all names in it, it asks that these are proven, and nothing else
def question_asks(q: S.Question, +ks: R.Names(), +ns: R.Names(), h: Bos.True(Sl.Question.within(q, ks)), hb: Bos.True(Th.Names.within(Sl.Question.names(q), ns))) -> {V.Question.ask(q, V.Names.of(ns)) == V.Ask.goals{Question.names(q)} : V.Ask}:
  match q:
    case S.Question{+asked, Contract.Ignore{}}:
      %Equal.sym(Maybe<&2, V.Misnamed>, V.Asked.bad(asked, V.Names.of(ns)), None{}, none_bad(asked, ns, hb)) : {V.Ask.rest(_, asked, Contract.Ignore{}) == V.Ask.goals{Names(asked)} : V.Ask}
      asks(asked, ks, S.Question{asked, Contract.Ignore{}}, h)
    case S.Question{+asked, Contract.Obey{}}:
      K.ff({V.Question.ask(S.Question{asked, Contract.Obey{}}, V.Names.of(ns)) == V.Ask.goals{Names(asked)} : V.Ask}, h)
    case S.Question{+asked, Contract.Break{}}:
      K.ff({V.Question.ask(S.Question{asked, Contract.Break{}}, V.Names.of(ns)) == V.Ask.goals{Names(asked)} : V.Ask}, h)
