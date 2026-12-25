import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ../../solver_contract/spec.bend as Contract
import ../impl.bend as S
import ../spec.bend as D
import ../laws.bend as Old
import ./impl.bend as C
import ./laws.bend as L
import ./solver_laws.bend as Sl
import ./write.bend as W
import ./rest.bend as Y

# Solver
# ======
#
# The core under the Solver Contract, for the domain of ../spec.bend: the four operations, and an edit. A world is
# a body for each hole. In it, the core gets all that some questions rest on as a book of their own, and says a letter
# for each def. One run is for all questions of which nothing is told yet, and what it says of a def counts for each
# question that rests on this def. A run costs one unit of fuel for each name of a def, and the core starts when all of
# them are paid. What is paid and what the core said stay in the compiled instance.

# Types
# -----

# some defs of a filled book: their names in the order of the book, and the set of these
type Part is Data:
  Part{ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>}

# the core said the byte b, and not 1, of the def k, which has the index j in its part
type Why is Data:
  Why{j: Nat, k: List<&2, Word(8n)>, b: Word(8n)}

# What a run asks the core about: p, all that the defs of the names asked rest on. step: how often the sizes of the core
# grew, since it gave up with less. choices: the bodies of the holes in p. fit: each of these holes is there once, and
# the number of the defs is a U32
type Job is Data:
  Job{asked: List<&2, List<&2, Word(8n)>>, p: Part, step: Nat, choices: List<&2, Sl.Choice>, fit: Bool}

# A run in which the core did not accept each def. why: the defs that it did not accept. sure: it accepted all others
type Failed is Data:
  Failed{j: Job, why: List<&2, Why>, sure: Bool}

# left: how many units of fuel are not paid, of which there is always one
type Run is Data:
  Run{j: Job, left: Nat}

# All that is known in one world. x: the book with the bodies of the world. parts: each one has all that its defs name,
# and the core accepted these defs
type Tried is Data:
  Tried{world: List<&2, Bk.Term>, x: Y.Index, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>}

# bodies for some holes, which the core did not get yet. step: as in Job
type Try is Data:
  Try{choices: List<&2, Sl.Choice>, step: Nat}

# The search for the bodies of the holes that the names ks rest on (./turns.bend).
# filled: the bodies that stay: the core accepted each one with the open holes as heads, so it is good whatever these
# get. whole: with these bodies, the core accepted so all that ks rest on, but the open holes
# n: how many turns the proposer had since the last body that stayed. left: what is to be tried. hints: what the core
# said of the bodies that it refused. paid: the units that are paid for the next step
type Turn is Data:
  Turn{
    ks: List<&2, List<&2, Word(8n)>>, filled: List<&2, Sl.Choice>, whole: Bool, n: U32, left: List<&2, Try>, hints: List<&2, Sl.Hint>,
    paid: U32}

# names: the names of the defs of the instance, each with whether two defs have it. bad: a hint for each def that names
# one that is not there or is there twice. whole: each hole has a def.
# t: the world of the bodies that the book has for its holes. more: other worlds
type Compiled is Data:
  Compiled{i: S.Instance, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, t: Tried, more: List<&2, Tried>, turns: List<&2, Turn>}

# the answer to one question. told: the bodies, when the limits allow a witness
type Say is Data:
  Say.found{told: Maybe<&2, List<&2, Bk.Term>>}
  Say.unknown{hints: List<&2, Sl.Hint>}

# the answers to the questions from the position from on
type Page is Data:
  Page{from: Nat, says: List<&2, Say>}

# left: the questions from the position next on. again: each question had an answer
type Session is Data:
  Session{c: Compiled, batch: List<&2, S.Question>, left: List<&2, S.Question>, next: Nat, again: Bool}

# Parts of a book
# ---------------

def Marks.of(ks: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{k, rest}:
      Y.Marks.put(k, Marks.of(rest))

# D.Defs.keep, for the names of the set
def Defs.part(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      D.Defs.keep.if(Y.Marks.has(k, s), Bk.Def{k, T, v, o}, Defs.part(rest, s))

# the defs of ds that the part has
def Part.book(p: Part, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match p:
    case Part{_, s}:
      Defs.part(ds, s)

def Part.of(+ks: List<&2, List<&2, Word(8n)>>) -> Part:
  Part{ks, Marks.of(ks)}

def Part.size(p: Part) -> Nat:
  match p:
    case Part{ks, _}:
      List.length(&2, List<&2, Word(8n)>, ks)

def Part.has(p: Part, k: List<&2, Word(8n)>) -> Bool:
  match p:
    case Part{_, s}:
      Y.Marks.has(k, s)

def Part.s(p: Part) -> Nm.Trie<Bool>:
  match p:
    case Part{_, s}:
      s

def Part.seen(m: Maybe<&2, Y.Seen>, rest: Unit -> Part) -> Part:
  match m:
    case Some{Y.Seen{ks, s}}:
      Part{ks, s}
    case None{}:
      rest(Unit{})

# all that the defs of the names rest on
def Names.part(+ks: List<&2, List<&2, Word(8n)>>, +x: Y.Index) -> Part:
  Part.seen(Y.Index.reach(x, ks), u => Part.of(Y.Rest.names(Y.Index.ds(x), Marks.of(ks))))

def Given.body(d: Maybe<Bk.Def>) -> Bk.Term:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      Bk.Term.Efq{}

# the world of the bodies that the book has for its holes
def World.given(open: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> List<&2, Bk.Term>:
  match open:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Given.body(Ev.Book.get(ds, k)), World.given(rest, ds)}

# The questions
# -------------

# a name k that two defs of the book have, or that none has
type Misnamed is Data:
  Misnamed{twice: Bool, k: List<&2, Word(8n)>}

# what a question asks. bad: it names a def that is not there. open: there is no way yet to establish the tag. goals: that each def
# of the names is proven, and nothing else
type Ask is Data:
  Ask.bad{m: Misnamed}
  Ask.open{at: S.Position, tag: Contract.Tag}
  Ask.goals{ks: List<&2, List<&2, Word(8n)>>}

# a tag with no way yet (Sl.Tag.Hard)
def Tag.is_hard(at: S.Position, tag: Contract.Tag) -> Bool:
  match at tag:
    case S.Position{_, S.Claim.Proven{}} Contract.Break{}:
      True{}
    case S.Position{_, S.Claim.True{}} Contract.Obey{}:
      True{}
    case S.Position{_, S.Claim.True{}} Contract.Break{}:
      True{}
    case _ _:
      False{}

# the longer one of the length of k and n, and one more
def Name.longer(k: List<&2, Word(8n)>, n: Nat) -> Nat:
  match k n:
    case Nil{} n:
      n
    case Con{_, rest} 0n:
      1n+Name.longer(rest, 0n)
    case Con{_, rest} 1n+m:
      1n+Name.longer(rest, m)

def Asked.longest(asked: List<&2, S.Asked>) -> Nat:
  match asked:
    case Nil{}:
      0n
    case Con{S.Asked{S.Position{k, _}, _}, rest}:
      Name.longer(k, Asked.longest(rest))

def Name.of(n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Sd.Byte.from_u32(120), Name.of(m)}

# a position that the question does not name: its name is longer than each one of the question
def Asked.other(asked: List<&2, S.Asked>) -> S.Position:
  S.Position{Name.of(1n+Asked.longest(asked)), S.Claim.True{}}

def Ask.if(hard: Bool, at: S.Position, tag: Contract.Tag, rest: Ask) -> Ask:
  match hard:
    case True{}:
      Ask.open{at, tag}
    case False{}:
      rest

def Ask.goal(p: S.Position, tag: Contract.Tag, rest: Ask) -> Ask:
  match p tag rest:
    case S.Position{k, S.Claim.Proven{}} Contract.Obey{} Ask.goals{ks}:
      Ask.goals{Con{k, ks}}
    case _ _ rest:
      rest

# the tag of a position that the question names twice is the first one: so a tag that looks hard is read again
def Hard.again(looks: Bool, +at: S.Position, +q: S.Question, rest: Ask) -> Ask:
  match looks:
    case True{}:
      +tag = D.tag(q, at)
      Ask.if(Tag.is_hard(at, tag), at, tag, rest)
    case False{}:
      rest

def Asked.ask(asked: List<&2, S.Asked>, +q: S.Question) -> Ask:
  match asked:
    case Nil{}:
      Ask.goals{Nil{}}
    case Con{S.Asked{+p, +t}, rest}:
      Hard.again(Tag.is_hard(p, t), p, q, Ask.goal(p, t, Asked.ask(rest, q)))

def Name.missing(m: Maybe<&2, Bool>, k: List<&2, Word(8n)>, rest: Maybe<&2, Misnamed>) -> Maybe<&2, Misnamed>:
  match m:
    case Some{_}:
      rest
    case None{}:
      Some{Misnamed{False{}, k}}

# the first one that the question names and that no def of the book has
def Asked.bad(asked: List<&2, S.Asked>, +names: Nm.Trie<Bool>) -> Maybe<&2, Misnamed>:
  match asked:
    case Nil{}:
      None{}
    case Con{S.Asked{S.Position{+k, _}, _}, rest}:
      Name.missing(Nm.Trie.get(Bool, k, names), k, Asked.bad(rest, names))

def Ask.rest(m: Maybe<&2, Misnamed>, +asked: List<&2, S.Asked>, rest: Contract.Tag) -> Ask:
  match m rest:
    case Some{m} _:
      Ask.bad{m}
    case None{} Contract.Ignore{}:
      Asked.ask(asked, S.Question{asked, Contract.Ignore{}})
    case None{} tag:
      Ask.open{Asked.other(asked), tag}

def Question.ask(q: S.Question, names: Nm.Trie<Bool>) -> Ask:
  match q:
    case S.Question{+asked, rest}:
      Ask.rest(Asked.bad(asked, names), asked, rest)

# What is known of a def
# ----------------------

def Parts.has(ps: List<&2, Part>, +k: List<&2, Word(8n)>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Bool.or(Part.has(p, k), Parts.has(rest, k))

def Parts.all(ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, Part>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Parts.has(ps, k), Parts.all(rest, ps))

def Names.same(a: List<&2, List<&2, Word(8n)>>, b: List<&2, List<&2, Word(8n)>>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{j, a} Con{k, b}:
      Bool.and(Sd.Name.is_eq(j, k), Names.same(a, b))
    case _ _:
      False{}

# What a run tells of a question
# ------------------------------
#
# ks: the names that the question asks for. c: all that they rest on

def Choices.any(cs: List<&2, Sl.Choice>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# one of the names is in the part
def Part.meets(p: Part, ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match p:
    case Part{_, s}:
      Y.Names.meet(ks, s)

# The run is for these names, or it is one of a larger part that serves them too. A hint names all holes of the part, so
# a question that rests on no hole is not served by a part with holes
def Job.serves(j: Job, +ks: List<&2, List<&2, Word(8n)>>, c: Part, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match j:
    case Job{asked, p, _, +choices, fit}:
      Bool.or(Names.same(asked, ks), Bool.and(fit, Bool.and(Y.Names.in(ks, Part.s(p)), Bool.or(Bool.not(Choices.any(choices)), Part.meets(c, open)))))

# the core accepted each def of c but the ones of why
def Whys.meet(why: List<&2, Why>, +s: Nm.Trie<Bool>) -> Bool:
  match why:
    case Nil{}:
      False{}
    case Con{Why{_, k, _}, rest}:
      Bool.or(Y.Marks.has(k, s), Whys.meet(rest, s))

# the core accepted all of c
def Failed.clears(f: Failed, ks: List<&2, List<&2, Word(8n)>>, c: Part) -> Bool:
  match f:
    case Failed{Job{_, p, _, _, _}, why, sure}:
      Bool.and(sure, Bool.and(Y.Names.in(ks, Part.s(p)), Bool.not(Whys.meet(why, Part.s(c)))))

def Fails.clear(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Bool.or(Failed.clears(f, ks, c), Fails.clear(rest, ks, c))

def Failed.j(f: Failed) -> Job:
  match f:
    case Failed{j, _, _}:
      j

# a run told something of the question
def Fails.told(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Bool.or(Job.serves(Failed.j(f), ks, c, open), Fails.told(rest, ks, c, open))

# the core gave up at a def of the set
def Whys.gave_up(why: List<&2, Why>, +s: Nm.Trie<Bool>) -> Bool:
  match why:
    case Nil{}:
      False{}
    case Con{Why{_, k, b}, rest}:
      Bool.or(Bool.and(Y.Marks.has(k, s), Sl.Letter.gives_up(Sd.Byte.to_u32(b))), Whys.gave_up(rest, s))

# the core refused a def of the set
def Whys.refuse(why: List<&2, Why>, +s: Nm.Trie<Bool>) -> Bool:
  match why:
    case Nil{}:
      False{}
    case Con{Why{_, k, b}, rest}:
      Bool.or(Bool.and(Y.Marks.has(k, s), Sl.Letter.refuses(Sd.Byte.to_u32(b))), Whys.refuse(rest, s))

# The core decided on each def of c, or it had the largest sizes. When c has a hole, one refused def is enough: this
# world is no answer then, and what the others say changes with the body of the hole
def Failed.is_last(f: Failed, ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match f:
    case Failed{Job{asked, p, +step, choices, fit}, +why, _}:
      Bool.and(Job.serves(Job{asked, p, step, choices, fit}, ks, c, open), Bool.or(Nat.is_le(2n, step), Bool.or(Bool.not(Whys.gave_up(why, Part.s(c))), Bool.and(Part.meets(c, open), Whys.refuse(why, Part.s(c))))))

# larger sizes of the core can not help
def Fails.are_last(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Bool.or(Failed.is_last(f, ks, c, open), Fails.are_last(rest, ks, c, open))

# Hints
# -----

def Names.within(ks: List<&2, List<&2, Word(8n)>>, +open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Th.Names.has(open, k), Names.within(rest, open))

def Name.twice(m: Maybe<&2, Bool>, k: List<&2, Word(8n)>, rest: Maybe<&2, Misnamed>) -> Maybe<&2, Misnamed>:
  match m:
    case Some{True{}}:
      Some{Misnamed{True{}, k}}
    case _:
      rest

# the first one of the names that two defs have
def Names.twice(ks: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>) -> Maybe<&2, Misnamed>:
  match ks:
    case Nil{}:
      None{}
    case Con{+k, rest}:
      Name.twice(Nm.Trie.get(Bool, k, names), k, Names.twice(rest, names))

def Names.are_once(ks: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>) -> Bool:
  Bool.not(Maybe.is_some(&2, Misnamed, Names.twice(ks, names)))

# when the question asks for holes only: each hole is a goal, and nothing else is left
def Goals.put(ok: Bool, i: S.Instance, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match ok:
    case True{}:
      Con{Sl.Hint.partial{Nil{}, i}, rest}
    case False{}:
      rest

# the def that the hint speaks of
def Hint.name(h: Sl.Hint) -> List<&2, Word(8n)>:
  match h:
    case Sl.Hint.refused{_, k, _}:
      k
    case Sl.Hint.gave_up{_, k, _}:
      k
    case Sl.Hint.missing{Some{k}, _}:
      k
    case Sl.Hint.twice{Some{k}, _}:
      k
    case _:
      Nil{}

# a question that has such a hint never loses it (Sl.Hint.Lasts)
def Hint.lasts(h: Sl.Hint) -> Bool:
  match h:
    case Sl.Hint.refused{_, _, _}:
      True{}
    case Sl.Hint.partial{_, _}:
      True{}
    case Sl.Hint.fix{_, _}:
      True{}
    case Sl.Hint.cut{_}:
      True{}
    case _:
      False{}

def Hint.said(h: Sl.Hint) -> List<&2, Word(8n)>:
  match h:
    case Sl.Hint.refused{_, k, b}:
      Con{b, k}
    case Sl.Hint.gave_up{_, k, b}:
      Con{b, k}
    case h:
      Hint.name(h)

def Lasts.byte(lasts: Bool) -> Word(8n):
  match lasts:
    case True{}:
      Sd.Byte.from_u32(1)
    case False{}:
      Sd.Byte.from_u32(0)

# what the hint says, so that it is listed once
def Hint.key(+h: Sl.Hint) -> List<&2, Word(8n)>:
  Con{Lasts.byte(Hint.lasts(h)), Hint.said(h)}

def Hint.put(seen: Bool, h: Sl.Hint, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match seen:
    case True{}:
      rest
    case False{}:
      Con{h, rest}

# the hints, without the ones that say what is said already
def Hints.once(hs: List<&2, Sl.Hint>, +seen: Nm.Trie<Bool>) -> List<&2, Sl.Hint>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      +k = Hint.key(h)
      Hint.put(Y.Marks.has(k, seen), h, Hints.once(rest, Y.Marks.put(k, seen)))

def Hint.said.if(refuses: Bool, choices: List<&2, Sl.Choice>, k: List<&2, Word(8n)>, b: Word(8n)) -> Sl.Hint:
  match refuses:
    case True{}:
      Sl.Hint.refused{choices, k, b}
    case False{}:
      Sl.Hint.gave_up{choices, k, b}

def Why.put.hint(is_in: Bool, choices: List<&2, Sl.Choice>, k: List<&2, Word(8n)>, +b: Word(8n), rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match is_in:
    case True{}:
      Con{Hint.said.if(Sl.Letter.refuses(Sd.Byte.to_u32(b)), choices, k, b), rest}
    case False{}:
      rest

# what the core said of the defs of the set that it did not accept, the first one first
def Whys.hints(why: List<&2, Why>, +choices: List<&2, Sl.Choice>, +s: Nm.Trie<Bool>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match why:
    case Nil{}:
      rest
    case Con{Why{_, +k, b}, more}:
      Whys.hints(more, choices, s, Why.put.hint(Y.Marks.has(k, s), choices, k, b, rest))

# What the core said holds in each world with the same bodies in the part, when no hole of it is there twice
def Failed.hints.if(ok: Bool, choices: List<&2, Sl.Choice>, why: List<&2, Why>, c: Part) -> List<&2, Sl.Hint>:
  match ok:
    case True{}:
      Whys.hints(why, choices, Part.s(c), Nil{})
    case False{}:
      Nil{}

def Failed.hints(f: Failed, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match f:
    case Failed{Job{+asked, +p, +step, +choices, +fit}, why, _}:
      Failed.hints.if(Bool.and(fit, Job.serves(Job{asked, p, step, choices, fit}, ks, c, open)), choices, why, c)

def Fails.said(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      List.append(&2, Sl.Hint, Failed.hints(f, ks, c, open), Fails.said(rest, ks, c, open))

# what the runs say of why the defs of the names are not all proven
def Fails.hints(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  Hints.once(Fails.said(fs, ks, c, open), Nm.Trie.empty{})

# the hints of the defs of the set
def Hints.within(hs: List<&2, Sl.Hint>, +s: Nm.Trie<Bool>) -> List<&2, Sl.Hint>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      Hint.put(Bool.not(Y.Marks.has(Hint.name(h), s)), h, Hints.within(rest, s))

def Misnamed.hint(m: Misnamed, by: Maybe<&2, List<&2, Word(8n)>>) -> Sl.Hint:
  match m:
    case Misnamed{True{}, k}:
      Sl.Hint.twice{by, k}
    case Misnamed{False{}, k}:
      Sl.Hint.missing{by, k}

def Twice.put(m: Maybe<&2, Misnamed>, hs: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match m:
    case Some{m}:
      Con{Misnamed.hint(m, None{}), hs}
    case None{}:
      hs

# all that is known of why these defs are not all proven
def Names.hints(+ks: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, fs: List<&2, Failed>, +c: Part, open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  Twice.put(Names.twice(ks, names), List.append(&2, Sl.Hint, Fails.hints(fs, ks, c, open), Hints.within(bad, Part.s(c))))

# Fuel
# ----

# the index i is a U32
def Index.fits(+i: Nat) -> Bool:
  Nat.is_eq(i, U32.to_nat(U32.add(0, U32.from_nat(i))))

def Choices.if(is_open: Bool, k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, Sl.Choice>) -> List<&2, Sl.Choice>:
  match is_open:
    case True{}:
      Con{Sl.Choice{k, v}, rest}
    case False{}:
      rest

# the bodies of the holes among the defs
def Choices.of(ds: List<&2, Bk.Def>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Choice>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, v, _}, rest}:
      Choices.if(Th.Names.has(open, k), k, v, Choices.of(rest, open))

def Job.with(asked: List<&2, List<&2, Word(8n)>>, step: Nat, p: Part, +ds: List<&2, Bk.Def>, i: S.Instance) -> Job:
  match i:
    case S.Instance{book, +open}:
      +choices = Choices.of(ds, open)
      Job{asked, p, step, choices, Bool.and(Index.fits(List.length(&2, Bk.Def, ds)), Sl.Choices.fit(choices, open, Sl.Defs.names(book)))}

# the run for just these names
def Job.of(+asked: List<&2, List<&2, Word(8n)>>, step: Nat, i: S.Instance, +x: Y.Index) -> Job:
  +p = Names.part(asked, x)
  Job.with(asked, step, p, Part.book(p, Y.Index.ds(x)), i)

def Job.p(j: Job) -> Part:
  match j:
    case Job{_, p, _, _, _}:
      p

# One unit for each name of a def
def Part.units(p: Part) -> Nat:
  U32.to_nat(U32.from_nat(Part.size(p)))

# large sizes cost by themselves, as so many defs do
def Step.units(step: Nat) -> U32:
  match step:
    case 0n:
      0
    case 1n:
      256
    case 1n+(1n+_):
      2048

def Job.units(j: Job) -> Nat:
  match j:
    case Job{_, p, step, _, _}:
      U32.to_nat(U32.add(Step.units(step), U32.from_nat(Part.size(p))))

def Run.of(+j: Job) -> Run:
  Run{j, Job.units(j)}

def Left.units(left: Nat) -> U32:
  match left:
    case 0n:
      1
    case 1n+l:
      U32.from_nat(1n+l)

# the run serves the names, with the largest sizes when these are wanted
def Run.serves(r: Run, step: Nat, ks: List<&2, List<&2, Word(8n)>>, c: Part, open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match r:
    case Run{Job{asked, p, +b, choices, fit}, _}:
      Bool.and(Nat.is_le(step, b), Job.serves(Job{asked, p, b, choices, fit}, ks, c, open))

def Run.left(r: Run) -> Nat:
  match r:
    case Run{_, left}:
      left

# whether the run is taken, of which there is so much left
def Run.is_less(+r: Run, step: Nat, ks: List<&2, List<&2, Word(8n)>>, c: Part, open: List<&2, List<&2, Word(8n)>>, left: Nat) -> Bool:
  Bool.and(Run.serves(r, step, ks, c, open), Nat.is_le(Run.left(r), left))

def Nat.if(b: Bool, x: Nat, y: Nat) -> Nat:
  match b:
    case True{}:
      x
    case False{}:
      y

# the least that is left of a run for the names. own: of a new one
def Runs.least(runs: List<&2, Run>, +step: Nat, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>, +own: Nat) -> Nat:
  match runs:
    case Nil{}:
      own
    case Con{+r, rest}:
      +left = Runs.least(rest, step, ks, c, open, own)
      Nat.if(Run.is_less(r, step, ks, c, open, left), Run.left(r), left)

# a run, and the ones that wait. new: it did not wait
type Taken is Data:
  Taken{r: Run, runs: List<&2, Run>, new: Bool}

def Taken.r(x: Taken) -> Run:
  match x:
    case Taken{r, _, _}:
      r

def Taken.rest(new: Bool, r: Run, runs: List<&2, Run>) -> List<&2, Run>:
  match new:
    case True{}:
      runs
    case False{}:
      Con{r, runs}

def Taken.if(less: Bool, r: Run, x: Taken) -> Taken:
  match less x:
    case True{} Taken{s, more, new}:
      Taken{r, Taken.rest(new, s, more), False{}}
    case False{} Taken{s, more, new}:
      Taken{s, Con{r, more}, new}

# the run with the least left (Runs.least), or else a new one
def Runs.take(runs: List<&2, Run>, +step: Nat, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>, new: Run) -> Taken:
  match runs:
    case Nil{}:
      Taken{new, Nil{}, True{}}
    case Con{+r, rest}:
      +x = Runs.take(rest, step, ks, c, open, new)
      Taken.if(Run.is_less(r, step, ks, c, open, Run.left(Taken.r(x))), r, x)

def Name.first(ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match ks:
    case Con{k, _}:
      k
    case Nil{}:
      Nil{}

def Fuel.if(told: Bool, hs: List<&2, Sl.Hint>, fuel: Unit -> Sl.Hint) -> List<&2, Sl.Hint>:
  match told:
    case True{}:
      hs
    case False{}:
      Con{fuel(Unit{}), hs}

# Why the defs are not all proven: what is known, and, when no run tells of them, what a run costs
def Tried.hints(t: Tried, +open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part) -> List<&2, Sl.Hint>:
  match t:
    case Tried{_, _, _, +fs, runs}:
      Fuel.if(Fails.told(fs, ks, c, open), Names.hints(ks, names, bad, fs, c, open),
        u => Sl.Hint.fuel{Name.first(ks), Left.units(Runs.least(runs, 0n, ks, c, open, Part.units(c)))})

# Answers
# -------

def Tried.world(t: Tried) -> List<&2, Bk.Term>:
  match t:
    case Tried{world, _, _, _, _}:
      world

def Tried.x(t: Tried) -> Y.Index:
  match t:
    case Tried{_, x, _, _, _}:
      x

def Tried.parts(t: Tried) -> List<&2, Part>:
  match t:
    case Tried{_, _, parts, _, _}:
      parts

def Tried.fails(t: Tried) -> List<&2, Failed>:
  match t:
    case Tried{_, _, _, fails, _}:
      fails

def Told.of(room: Bool, world: List<&2, Bk.Term>) -> Maybe<&2, List<&2, Bk.Term>>:
  match room:
    case True{}:
      Some{world}
    case False{}:
      None{}

def Choice.get(cs: List<&2, Sl.Choice>, +k: List<&2, Word(8n)>, v: Bk.Term) -> Bk.Term:
  match cs:
    case Nil{}:
      v
    case Con{Sl.Choice{j, w}, rest}:
      D.World.body.if(Sd.Name.is_eq(j, k), w, Choice.get(rest, k, v))

# the world with the bodies of the choices, and else its own
def World.with(open: List<&2, List<&2, Word(8n)>>, world: List<&2, Bk.Term>, +cs: List<&2, Sl.Choice>) -> List<&2, Bk.Term>:
  match open world:
    case Con{+k, open} Con{v, world}:
      Con{Choice.get(cs, k, v), World.with(open, world, cs)}
    case _ _:
      Nil{}

def Choices.names(cs: List<&2, Sl.Choice>) -> List<&2, List<&2, Word(8n)>>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sl.Choice{k, _}, rest}:
      Con{k, Choices.names(rest)}

def Names.left.if(out: Bool, k: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match out:
    case True{}:
      rest
    case False{}:
      Con{k, rest}

# the holes that have no choice
def Names.left(open: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match open:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.left.if(Th.Names.has(ks, k), k, Names.left(rest, ks))

# the instance with the bodies of the choices. The holes that are left are its open defs
def Instance.with(i: S.Instance, +world: List<&2, Bk.Term>, +cs: List<&2, Sl.Choice>) -> S.Instance:
  match i:
    case S.Instance{+ds, +open}:
      S.Instance{D.Defs.fill(ds, open, World.with(open, world, cs)), Names.left(open, Choices.names(cs))}

def Turn.put(whole: Bool, filled: List<&2, Sl.Choice>, i: S.Instance, world: List<&2, Bk.Term>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match whole filled:
    case True{} Con{+c, +cs}:
      Con{Sl.Hint.partial{Choices.names(Con{c, cs}), Instance.with(i, world, Con{c, cs})}, rest}
    case True{} Nil{}:
      Con{Sl.Hint.partial{Nil{}, i}, rest}
    case False{} _:
      rest

def Turn.hints.if(is_it: Bool, hints: Unit -> List<&2, Sl.Hint>, more: Unit -> List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match is_it:
    case True{}:
      hints(Unit{})
    case False{}:
      more(Unit{})

# what the search knows of the question: the bodies that stay, with the holes that are left, and what was refused
def Turns.hints(ts: List<&2, Turn>, +ks: List<&2, List<&2, Word(8n)>>, +i: S.Instance, +world: List<&2, Bk.Term>, +rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match ts:
    case Nil{}:
      rest
    case Con{Turn{js, filled, whole, _, _, hints, _}, more}:
      Turn.hints.if(Names.same(js, ks), u => Turn.put(whole, filled, i, world, List.append(&2, Sl.Hint, hints, rest)), v => Turns.hints(more, ks, i, world, rest))

def Say.if(by: Bool, room: Bool, world: List<&2, Bk.Term>, rest: Unit -> Say) -> Say:
  match by:
    case True{}:
      Say.found{Told.of(room, world)}
    case False{}:
      rest(Unit{})

# in the world, the defs of the names are all proven
def Tried.has(t: Tried, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match t:
    case Tried{_, x, ps, fs, _}:
      Bool.or(Parts.all(ks, ps), Fails.clear(fs, ks, Names.part(ks, x)))

# the first of the worlds in which the defs of the names are all proven. room: the limits allow a witness
def Tried.say(ts: List<&2, Tried>, +ks: List<&2, List<&2, Word(8n)>>, +room: Bool, rest: Unit -> Say) -> Say:
  match ts:
    case Nil{}:
      rest(Unit{})
    case Con{+t, more}:
      Say.if(Tried.has(t, ks), room, Tried.world(t), u => Tried.say(more, ks, room, rest))

def Goals.say(+i: S.Instance, +names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, t: Tried, more: List<&2, Tried>, turns: List<&2, Turn>, +room: Bool, +ks: List<&2, List<&2, Word(8n)>>, +c: Part) -> Say:
  match t:
    case Tried{+world, +x, +ps, +fs, +runs}:
      Say.if(Fails.clear(fs, ks, c), room, world, u => Tried.say(more, ks, room, v => Say.unknown{
        Goals.put(Bool.and(whole, Bool.and(Names.are_once(ks, names), Names.within(ks, Sl.Instance.open(i)))), i,
          Turns.hints(turns, ks, i, world, Tried.hints(Tried{world, x, ps, fs, runs}, Sl.Instance.open(i), names, bad, ks, c)))}))

def Ask.say(ask: Ask, +i: S.Instance, +names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, +t: Tried, more: List<&2, Tried>, turns: List<&2, Turn>, +room: Bool) -> Say:
  match ask:
    case Ask.bad{m}:
      Say.unknown{[Misnamed.hint(m, None{})]}
    case Ask.open{at, tag}:
      Say.unknown{[Sl.Hint.open{at, tag}]}
    case Ask.goals{+ks}:
      Say.if(Parts.all(ks, Tried.parts(t)), room, Tried.world(t), u => Goals.say(i, names, bad, whole, t, more, turns, room, ks, Names.part(ks, Tried.x(t))))

def Say.of(c: Compiled, q: S.Question, room: Bool) -> Say:
  match c:
    case Compiled{i, +names, bad, whole, t, more, turns}:
      Ask.say(Question.ask(q, names), i, names, bad, whole, t, more, turns, room)

# the answers to the first m questions
def Says.of(m: Nat, qs: List<&2, S.Question>, +c: Compiled, +room: Bool) -> List<&2, Say>:
  match m qs:
    case 0n _:
      Nil{}
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{q, rest}:
      Con{Say.of(c, q, room), Says.of(p, rest, c, room)}

# what the page says at a position
def Says.at(says: List<&2, Say>, from: Nat, at: Nat) -> Maybe<&2, Say>:
  match from at:
    case 0n at:
      List.get(&2, Say, says, at)
    case 1n+_ 0n:
      None{}
    case 1n+f 1n+a:
      Says.at(says, f, a)

def Page.at(p: Page, at: Nat) -> Maybe<&2, Say>:
  match p:
    case Page{from, says}:
      Says.at(says, from, at)

def Told.list(told: Maybe<&2, List<&2, Bk.Term>>) -> List<&2, List<&2, Bk.Term>>:
  match told:
    case Some{world}:
      [world]
    case None{}:
      Nil{}

def Say.row(y: Say, at: Nat) -> Sl.Row:
  match y:
    case Say.found{told}:
      Sl.Row{at, Contract.Verdict.Found{}, Told.list(told), Nil{}}
    case Say.unknown{hints}:
      Sl.Row{at, Contract.Verdict.Unknown{}, Nil{}, hints}

def Says.rows(says: List<&2, Say>, +from: Nat) -> List<&2, Sl.Row>:
  match says:
    case Nil{}:
      Nil{}
    case Con{y, rest}:
      Con{Say.row(y, from), Says.rows(rest, 1n+from)}

# what a caller reads (Sl.Law.Reads)
def Page.rows(p: Page) -> List<&2, Sl.Row>:
  match p:
    case Page{from, says}:
      Says.rows(says, from)

# What to ask the core
# --------------------

# a question that wants a run: the names that it asks for, all that they rest on, and the least step
type Want is Data:
  Want{ks: List<&2, List<&2, Word(8n)>>, c: Part, step: Nat}

def Want.if(done: Bool, ks: List<&2, List<&2, Word(8n)>>, c: Part, step: Nat, rest: List<&2, Want>) -> List<&2, Want>:
  match done:
    case True{}:
      rest
    case False{}:
      Con{Want{ks, c, step}, rest}

def Failed.step(f: Failed) -> Nat:
  match f:
    case Failed{Job{_, _, step, _, _}, _, _}:
      step

# larger than in each run that told something of the question
def Fails.step(fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, +open: List<&2, List<&2, Word(8n)>>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{+f, rest}:
      Nat.max(Nat.if(Job.serves(Failed.j(f), ks, c, open), 1n+Failed.step(f), 0n), Fails.step(rest, ks, c, open))

# no run is wanted. more: one with larger sizes is, when the core gave up
def Fails.are_done(more: Bool, fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +c: Part, open: List<&2, List<&2, Word(8n)>>) -> Bool:
  match more:
    case True{}:
      Fails.are_last(fs, ks, c, open)
    case False{}:
      Fails.told(fs, ks, c, open)

def Want.look(proven: Bool, more: Bool, x: Y.Index, +fs: List<&2, Failed>, +ks: List<&2, List<&2, Word(8n)>>, +open: List<&2, List<&2, Word(8n)>>, rest: List<&2, Want>) -> List<&2, Want>:
  match proven:
    case True{}:
      rest
    case False{}:
      +c = Names.part(ks, x)
      Want.if(Bool.or(Fails.clear(fs, ks, c), Fails.are_done(more, fs, ks, c, open)), ks, c, Fails.step(fs, ks, c, open), rest)

def Want.ask(ask: Ask, more: Bool, x: Y.Index, ps: List<&2, Part>, fs: List<&2, Failed>, open: List<&2, List<&2, Word(8n)>>, rest: List<&2, Want>) -> List<&2, Want>:
  match ask:
    case Ask.goals{+ks}:
      Want.look(Parts.all(ks, ps), more, x, fs, ks, open, rest)
    case _:
      rest

# the questions that want a run
def Wants.of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +more: Bool, +x: Y.Index, +ps: List<&2, Part>, +fs: List<&2, Failed>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Want>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Want.ask(Question.ask(q, names), more, x, ps, fs, open, Wants.of(rest, names, more, x, ps, fs, open))

def Wants.names(ws: List<&2, Want>) -> List<&2, List<&2, Word(8n)>>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{Want{ks, _, _}, rest}:
      List.append(&2, List<&2, Word(8n)>, ks, Wants.names(rest))

def Wants.plain.if(holed: Bool, ks: List<&2, List<&2, Word(8n)>>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match holed:
    case True{}:
      rest
    case False{}:
      List.append(&2, List<&2, Word(8n)>, ks, rest)

# the names of the questions that rest on no hole
def Wants.plain(ws: List<&2, Want>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{Want{ks, c, _}, rest}:
      Wants.plain.if(Part.meets(c, open), ks, Wants.plain(rest, open))

def Job.fit(j: Job, first: List<&2, List<&2, Word(8n)>>, step: Nat, i: S.Instance, x: Y.Index) -> Job:
  match j:
    case Job{asked, p, b, choices, True{}}:
      Job{asked, p, b, choices, True{}}
    case Job{_, _, _, _, False{}}:
      Job.of(first, step, i, x)

# One run for all of the questions, but not for some with holes and some without them. When the holes of it do not fit,
# or it is too large, the first question comes alone
def Job.pick(j: Job, plain: List<&2, List<&2, Word(8n)>>, first: List<&2, List<&2, Word(8n)>>, +step: Nat, +i: S.Instance, +x: Y.Index) -> Job:
  match j plain:
    case Job{asked, p, b, Nil{}, True{}} _:
      Job{asked, p, b, Nil{}, True{}}
    case Job{asked, p, b, cs, fit} Con{k, ks}:
      Job.fit(Job.of(Con{k, ks}, step, i, x), first, step, i, x)
    case j Nil{}:
      Job.fit(j, first, step, i, x)

# What the core says of a part
# ---------------------------

def Byte.is_one(b: Word(8n)) -> Bool:
  Sd.Byte.is_eq(b, Sd.Byte.from_u32(49))

# The sizes of a run: they fit the number of the defs, and grow with each step, up to the largest ones
def Sizes.fit(step: Nat, some: Bool, many: Bool) -> Sl.Sizes:
  match step some many:
    case 0n False{} _:
      Sl.Sizes{18, 16, 14, 16}
    case 0n True{} False{}:
      Sl.Sizes{21, 19, 17, 19}
    case 0n True{} True{}:
      Sl.Sizes{22, 21, 18, 21}
    case 1n False{} _:
      Sl.Sizes{21, 19, 17, 19}
    case 1n True{} _:
      Sl.Sizes{23, 22, 20, 22}
    case 1n+(1n+_) _ _:
      Sl.Sizes{24, 24, 24, 24}

def Sizes.of(step: Nat, ds: List<&2, Bk.Def>) -> Sl.Sizes:
  +n = List.length(&2, Bk.Def, ds)
  Sizes.fit(step, Nat.is_gt(n, 256n), Nat.is_gt(n, 1024n))

def Bytes.drop(n: Nat, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n bs:
    case 0n bs:
      bs
    case 1n+_ Nil{}:
      Nil{}
    case 1n+m Con{_, rest}:
      Bytes.drop(m, rest)

def Count.if(zero: Bool, n: U32) -> U32:
  match zero:
    case True{}:
      1
    case False{}:
      n

# How many letters the core is asked for. It has none for a book of 2^32 defs, so it is asked for one of them, to have
# something to tell
def Defs.count(ds: List<&2, Bk.Def>) -> U32:
  +n = U32.from_nat(List.length(&2, Bk.Def, ds))
  Count.if(U32.is_zero(n), n)

# the letters of the core of the sizes n for all defs of the book: they start at the byte 12 of its reply (Sl.Letter)
def Core.letters(n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Bytes.drop(12n, L.Reply.bytes(
    C.Core.run(L.Command.ask(0, Defs.count(ds)), L.Core.after(Sl.Commands.whole(n, ds), C.Core.first()))))

# why: the defs that the core did not accept, the last one first. sure: it accepted all others
type Heard is Data:
  Heard{why: List<&2, Why>, sure: Bool}

# bad: the letter is not a 1, and the index is one that a command can name
def Why.put(bad: Bool, k: List<&2, Word(8n)>, j: Nat, b: Word(8n), why: List<&2, Why>) -> List<&2, Why>:
  match bad:
    case True{}:
      Con{Why{j, k, b}, why}
    case False{}:
      why

# the defs from the index from on, and their letters
def Heard.of(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +from: Nat, why: List<&2, Why>, sure: Bool) -> Heard:
  match ds bs:
    case Nil{} _:
      Heard{why, sure}
    case Con{_, _} Nil{}:
      Heard{why, False{}}
    case Con{d, rest} Con{+b, more}:
      +fits = Index.fits(from)
      Heard.of(rest, more, 1n+from, Why.put(Bool.and(fits, Bool.not(Byte.is_one(b))), L.Def.name(d), from, b, why), Bool.and(sure, fits))

def Core.heard(n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> Heard:
  Heard.of(ds, Core.letters(n, ds), 0n, Nil{}, True{})

# what the core says of the defs of the part
def Job.heard(j: Job, ds: List<&2, Bk.Def>) -> Heard:
  match j:
    case Job{_, p, step, _, _}:
      +part = Part.book(p, ds)
      Core.heard(Sizes.of(step, part), part)

# Defs that can not be proven
# ---------------------------

def Name.bad(m: Maybe<&2, Bool>, k: List<&2, Word(8n)>, rest: Maybe<&2, Misnamed>) -> Maybe<&2, Misnamed>:
  match m:
    case Some{False{}}:
      rest
    case Some{True{}}:
      Some{Misnamed{True{}, k}}
    case None{}:
      Some{Misnamed{False{}, k}}

# the first misnamed one of the term, or else rest
def Term.bad(t: Bk.Term, +names: Nm.Trie<Bool>, rest: Maybe<&2, Misnamed>) -> Maybe<&2, Misnamed>:
  match t:
    case Bk.Term.Ref{+k}:
      Name.bad(Nm.Trie.get(Bool, k, names), k, rest)
    case Bk.Term.Ann{x, T}:
      Term.bad(x, names, Term.bad(T, names, rest))
    case Bk.Term.Let{_, v, f}:
      Term.bad(v, names, Term.bad(f, names, rest))
    case Bk.Term.Typ{q}:
      Term.bad(q, names, rest)
    case Bk.Term.Min{a, b}:
      Term.bad(a, names, Term.bad(b, names, rest))
    case Bk.Term.All{_, A, B}:
      Term.bad(A, names, Term.bad(B, names, rest))
    case Bk.Term.Lam{_, f}:
      Term.bad(f, names, rest)
    case Bk.Term.App{_, f, x}:
      Term.bad(f, names, Term.bad(x, names, rest))
    case Bk.Term.Sig{_, A, B}:
      Term.bad(A, names, Term.bad(B, names, rest))
    case Bk.Term.Tup{_, a, b}:
      Term.bad(a, names, Term.bad(b, names, rest))
    case Bk.Term.Prj{h}:
      Term.bad(h, names, rest)
    case Bk.Term.Mat{_, h, m}:
      Term.bad(h, names, Term.bad(m, names, rest))
    case Bk.Term.Eql{a, b, T}:
      Term.bad(a, names, Term.bad(b, names, Term.bad(T, names, rest)))
    case Bk.Term.Rwt{e, P, f}:
      Term.bad(e, names, Term.bad(P, names, Term.bad(f, names, rest)))
    case _:
      rest

def Hint.bad(m: Maybe<&2, Misnamed>, by: List<&2, Word(8n)>) -> Maybe<&2, Sl.Hint>:
  match m:
    case None{}:
      None{}
    case Some{m}:
      Some{Misnamed.hint(m, Some{by})}

def Hint.cons(m: Maybe<&2, Sl.Hint>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match m:
    case None{}:
      rest
    case Some{h}:
      Con{h, rest}

# a hint for each def that names a misnamed one
def Hints.bad(ds: List<&2, Bk.Def>, +names: Nm.Trie<Bool>) -> List<&2, Sl.Hint>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, T, v, _}, rest}:
      Hint.cons(Hint.bad(Term.bad(T, names, Term.bad(v, names, None{})), k), Hints.bad(rest, names))

# Work
# ----

# what is done in a world: nothing is wanted, or a run is paid
type Work is Data:
  Work.idle{t: Tried}
  Work.run{t: Tried, r: Run}

def Work.taken(x: Taken, world: List<&2, Bk.Term>, at: Y.Index, parts: List<&2, Part>, fails: List<&2, Failed>) -> Work:
  match x:
    case Taken{r, runs, _}:
      Work.run{Tried{world, at, parts, fails, runs}, r}

# the least of a new run and the ones that wait
def Runs.best(runs: List<&2, Run>, step: Nat, +j: Job, open: List<&2, List<&2, Word(8n)>>) -> Taken:
  match j:
    case Job{+asked, +p, b, choices, fit}:
      Runs.take(runs, step, asked, p, open, Run.of(Job{asked, p, b, choices, fit}))

def Wants.step(ws: List<&2, Want>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{Want{_, _, step}, rest}:
      Nat.max(step, Wants.step(rest))

def Work.job(ws: List<&2, Want>, ks: List<&2, List<&2, Word(8n)>>, +step: Nat, i: S.Instance, world: List<&2, Bk.Term>, +x: Y.Index, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>) -> Work:
  +ws = ws
  +i = i
  +open = Sl.Instance.open(i)
  Work.taken(Runs.best(runs, step, Job.pick(Job.of(Wants.names(ws), step, i, x), Wants.plain(ws, open), ks, step, i, x), open), world, x, parts, fails)

def Work.want(ws: List<&2, Want>, i: S.Instance, world: List<&2, Bk.Term>, x: Y.Index, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>) -> Work:
  match ws:
    case Nil{}:
      Work.idle{Tried{world, x, parts, fails, runs}}
    case Con{Want{+ks, +c, +step}, +rest}:
      Work.job(Con{Want{ks, c, step}, rest}, ks, Nat.max(step, Wants.step(rest)), i, world, x, parts, fails, runs)

def Wants.any(ws: List<&2, Want>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def Work.then(first: Bool, ws: List<&2, Want>, more: Unit -> List<&2, Want>, i: S.Instance, world: List<&2, Bk.Term>, x: Y.Index, parts: List<&2, Part>, fails: List<&2, Failed>, runs: List<&2, Run>) -> Work:
  match first:
    case True{}:
      Work.want(ws, i, world, x, parts, fails, runs)
    case False{}:
      Work.want(more(Unit{}), i, world, x, parts, fails, runs)

# first a run for the questions of which nothing is told. again: each question had an answer, so then comes one with
# larger sizes for the ones where the core gave up
def Work.of(t: Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, again: Bool) -> Work:
  match t:
    case Tried{world, +x, +parts, +fails, runs}:
      +open = Sl.Instance.open(i)
      +ws = Wants.of(qs, names, False{}, x, parts, fails, open)
      Work.then(Bool.or(Wants.any(ws), Bool.not(again)), ws, u => Wants.of(qs, names, True{}, x, parts, fails, open), i, world, x, parts, fails, runs)

def Fails.add(fs: List<&2, Failed>, f: Failed) -> List<&2, Failed>:
  match fs:
    case Nil{}:
      [f]
    case Con{x, rest}:
      Con{x, Fails.add(rest, f)}

def Tried.wait(t: Tried, r: Run) -> Tried:
  match t:
    case Tried{world, x, parts, fails, runs}:
      Tried{world, x, parts, fails, Con{r, runs}}

def Whys.marks(why: List<&2, Why>) -> Nm.Trie<Bool>:
  match why:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Why{_, k, _}, rest}:
      Y.Marks.put(k, Whys.marks(rest))

def Parts.put(ok: Bool, p: Part, parts: List<&2, Part>) -> List<&2, Part>:
  match ok:
    case True{}:
      Con{p, parts}
    case False{}:
      parts

# The defs ks of a part that rest on no def that the core did not accept, when they are more than none. This only saves
# looks: what a run says of a question is read again from the run (Fails.clear)
def Parts.fine(ks: List<&2, List<&2, Word(8n)>>, sure: Bool, +why: List<&2, Why>, +x: Y.Index, parts: List<&2, Part>) -> List<&2, Part>:
  match ks:
    case Nil{}:
      parts
    case Con{+k, +rest}:
      +p = Part.of(Con{k, rest})
      Parts.put(Bool.and(sure, Bool.and(Bool.not(Whys.meet(why, Part.s(p))), Y.Index.is_closed(x, Con{k, rest}, Part.s(p)))), p, parts)

def Part.ks(p: Part) -> List<&2, List<&2, Word(8n)>>:
  match p:
    case Part{ks, _}:
      ks

# The world after what the core said. A new failure is the last one, so that what a question was told stays
def Tried.heard(h: Heard, +j: Job, t: Tried) -> Tried:
  match h t:
    case Heard{Nil{}, True{}} Tried{world, x, parts, fails, runs}:
      Tried{world, x, Con{Job.p(j), parts}, fails, runs}
    case Heard{+why, +sure} Tried{world, +x, parts, fails, runs}:
      Tried{world, x, Parts.fine(Y.Index.free(x, Part.ks(Job.p(j)), Whys.marks(why)), sure, why, x, parts), Fails.add(fails, Failed{j, why, sure}), runs}

def Tried.run(+j: Job, +t: Tried) -> Tried:
  Tried.heard(Job.heard(j, Y.Index.ds(Tried.x(t))), j, t)

# one more unit is paid. The last one starts the core
def Work.pay(r: Run, t: Tried, +i: S.Instance, +names: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> Work:
  match r:
    case Run{j, 1n+(1n+left)}:
      Work.run{t, Run{j, 1n+left}}
    case Run{j, _}:
      Work.of(Tried.run(j, t), i, names, qs, again)

type Worked is Data:
  Worked{n: Nat, t: Tried}

# at most n units, and how many are left. The run that is not paid whole waits
def Work.go(n: Nat, w: Work, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Worked:
  match n w:
    case n Work.idle{t}:
      Worked{n, t}
    case 0n Work.run{t, r}:
      Worked{0n, Tried.wait(t, r)}
    case 1n+m Work.run{t, r}:
      Work.go(m, Work.pay(r, t, i, names, qs, again), i, names, qs, again)

def Work.all(n: Nat, t: Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Worked:
  match n:
    case 0n:
      Worked{0n, t}
    case 1n+m:
      Work.go(1n+m, Work.of(t, i, names, qs, again), i, names, qs, again)

# The operations
# --------------

def Tried.new(+world: List<&2, Bk.Term>, i: S.Instance) -> Tried:
  Tried{world, Y.Index.of(D.Instance.fill(i, world)), Nil{}, Nil{}, Nil{}}

def Instance.tried(i: S.Instance) -> Tried:
  match i:
    case S.Instance{+ds, +open}:
      Tried.new(World.given(open, ds), S.Instance{ds, open})

# the names, each with whether it is there twice
def Names.of(ks: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+k, rest}:
      +s = Names.of(rest)
      Nm.Trie.set(Bool, k, Some{Y.Marks.has(k, s)}, s)

def Names.marked(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Y.Marks.has(k, s), Names.marked(rest, s))

def Compiled.with(+i: S.Instance, +names: Nm.Trie<Bool>) -> Compiled:
  Compiled{i, names, Hints.bad(Old.Instance.book(i), names), Names.marked(Sl.Instance.open(i), names), Instance.tried(i), Nil{}, Nil{}}

# operation 1 of the contract
def Compiled.of(+i: S.Instance) -> Compiled:
  Compiled.with(i, Names.of(Sl.Defs.names(Old.Instance.book(i))))

def Solver.compile(i: S.Instance, fuel: U32) -> Compiled & U32:
  (Compiled.of(i), fuel)

# operation 2 of the contract. The implied verdict changes nothing: each question gets an answer
def Solver.start(c: Compiled, batch: List<&2, S.Question>, implied: Contract.ImpliedVerdict) -> Session:
  +b = batch
  Session{c, b, b, 0n, False{}}

# after the last question the first one comes again
def Session.of(rest: List<&2, S.Question>, c: Compiled, +batch: List<&2, S.Question>, next: Nat, +again: Bool, page: Page, fuel: U32) -> Contract.Solved<Page, Session>:
  match rest:
    case Nil{}:
      Contract.Solved{page, Session{c, batch, batch, 0n, True{}}, fuel, True{}}
    case Con{q, more}:
      Contract.Solved{page, Session{c, batch, Con{q, more}, next, again}, fuel, again}

def Solver.page.of(+c: Compiled, +fuel: U32, +m: Nat, room: Bool, batch: List<&2, S.Question>, +left: List<&2, S.Question>, +next: Nat, again: Bool) -> Contract.Solved<Page, Session>:
  Session.of(
    S.Questions.drop(m, left), c, batch, Nat.add(next, m), again, Page{next, Says.of(m, left, c, room)},
    fuel)

# the compiled instance after the work, and the fuel that is left of it
type Paid is Data:
  Paid{c: Compiled, fuel: U32}

def Paid.of(w: Worked, i: S.Instance, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, more: List<&2, Tried>, turns: List<&2, Turn>, fuel: U32) -> Paid:
  match w:
    case Worked{n, t}:
      Paid{Compiled{i, names, bad, whole, t, more, turns}, U32.min(U32.from_nat(n), fuel)}

# all fuel goes to the world that the book gives
def Compiled.work(c: Compiled, +fuel: U32, qs: List<&2, S.Question>, again: Bool) -> Paid:
  match c:
    case Compiled{+i, +names, bad, whole, t, more, turns}:
      Paid.of(Work.all(U32.to_nat(fuel), t, i, names, qs, again), i, names, bad, whole, more, turns, fuel)

def Solver.page.paid(p: Paid, m: Nat, room: Bool, batch: List<&2, S.Question>, left: List<&2, S.Question>, next: Nat, again: Bool) -> Contract.Solved<Page, Session>:
  match p:
    case Paid{c, fuel}:
      Solver.page.of(c, fuel, m, room, batch, left, next, again)

# operation 3 of the contract: the core is asked as far as the fuel pays, and then come as many answers as the limits
# allow
def Solver.page(s: Session, fuel: U32, limits: Contract.Limits) -> Contract.Solved<Page, Session>:
  match s limits:
    case Session{c, +batch, left, next, +again} Contract.Limits{answers, witnesses, _, _}:
      Solver.page.paid(Compiled.work(c, fuel, batch, again), U32.to_nat(answers), Bool.not(U32.is_zero(witnesses)), batch, left, next, again)

# operation 4 of the contract
def Solver.end(s: Session) -> Compiled & List<&2, S.Question>:
  match s:
    case Session{c, batch, _, _, _}:
      (c, batch)

def Compiled.i(c: Compiled) -> S.Instance:
  match c:
    case Compiled{i, _, _, _, _, _, _}:
      i

# the compiled instance after a change. Nothing of the old one stays yet
def Solver.edit(c: Compiled, change: Sl.Change) -> Compiled:
  Compiled.of(Sl.Instance.change(Compiled.i(c), change))
